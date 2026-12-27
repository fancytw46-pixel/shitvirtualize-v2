import * as luaparse from 'luaparse';
import {
  fengari,
  installFastBit32,
  installFastBuffer,
  installFastLuauLibs,
  installFastPackUnpack,
  installRealFenv,
  installSandboxControls,
} from './patchFengari';

const { lua, lauxlib, lualib, to_luastring } = fengari;

export interface IronBrew1Detection {
  detected: boolean;
  variant: 'classic' | 'pro' | 'unknown';
  hasBuffer: boolean;
  hasLuau: boolean;
}

export interface IronBrew1LiftResult {
  success: boolean;
  code: string;
  constants: string[];
  urls: string[];
  protoCount: number;
  instructionCount: number;
  opcodeCount: number;
  variant: 'classic' | 'pro' | 'unknown';
  error?: string;
}

export function detectIronBrew1(source: string): IronBrew1Detection {
  const head = source.slice(0, 8000);
  const hasBanner = /^\s*--[^\r\n]*\bironbrew\s*1\b/i.test(head) || /\bgenerated\s+using\s+ironbrew1\b/i.test(head);
  const hasTailSig =
    /\(\s*error\s*,\s*next\s*,\s*string\.match\s*,\s*tonumber\s*,\s*string\.gsub\s*,\s*string\.sub\s*,\s*table\.insert\s*,\s*string\.char\s*,\s*string\.byte\s*,\s*coroutine\.yield\s*,\s*coroutine\.wrap\s*,\s*string\.rep\s*,\s*table\.concat\s*,\s*math\.floor\s*,\s*select\b/.test(
      source.slice(-4000)
    );
  const hasPrimeFn = /if\s+\w+<=1\s+then\s+return\s+false\s+end\s*;?\s*if\s+\w+<=3\s+then\s+return\s+true\s+end/.test(
    source.slice(-2000)
  );
  const hasWrapParam =
    /return\s*\(\s*function\s*\(\s*[a-z],\s*[a-z],\s*[a-z],\s*[a-z],\s*[a-z],\s*[a-z]/.test(head);

  const detected = hasBanner || (hasTailSig && (hasPrimeFn || hasWrapParam));
  if (!detected) {
    return { detected: false, variant: 'unknown', hasBuffer: false, hasLuau: false };
  }
  const hasBuffer = /\bbuffer\b/.test(source.slice(-1500));
  const hasLuau = /\bcontinue\b|\(if\s+[^)]+\s+then\s+[^)]+\s+else\s+/.test(source);
  const variant = hasBuffer || hasLuau ? 'pro' : 'classic';
  return { detected: true, variant, hasBuffer, hasLuau };
}

// ---------- Fast Native JS Decoders for IronBrew1 Compression Codecs ----------

function decodeAscii85Bytes(input: string): Uint8Array {
  // Match IronBrew1's Ascii85: strip whitespace, expand 'z' -> '!!!!!', pad tail with 'u'
  const cleaned: number[] = [];
  for (let i = 0; i < input.length; i++) {
    const c = input.charCodeAt(i);
    if (c === 122 /* 'z' */) {
      cleaned.push(33, 33, 33, 33, 33);
    } else if (c >= 33 && c <= 117) {
      cleaned.push(c);
    }
  }
  const out: number[] = [];
  for (let i = 0; i < cleaned.length; i += 5) {
    const rem = Math.min(5, cleaned.length - i);
    if (rem === 0) break;
    const d0 = cleaned[i] - 33;
    const d1 = (i + 1 < cleaned.length ? cleaned[i + 1] : 117) - 33;
    const d2 = (i + 2 < cleaned.length ? cleaned[i + 2] : 117) - 33;
    const d3 = (i + 3 < cleaned.length ? cleaned[i + 3] : 117) - 33;
    const d4 = (i + 4 < cleaned.length ? cleaned[i + 4] : 117) - 33;
    const v = (((d0 * 85 + d1) * 85 + d2) * 85 + d3) * 85 + d4;
    const emit = rem < 5 ? rem - 1 : 4;
    if (emit >= 1) out.push((v >>> 24) & 0xff);
    if (emit >= 2) out.push((v >>> 16) & 0xff);
    if (emit >= 3) out.push((v >>> 8) & 0xff);
    if (emit >= 4) out.push(v & 0xff);
  }
  return Uint8Array.from(out);
}

function inverseBwt(data: Uint8Array, primaryIdx: number): Uint8Array {
  const n = data.length;
  if (n === 0) return data;
  const counts = new Int32Array(256);
  for (let i = 0; i < n; i++) counts[data[i]]++;
  const starts = new Int32Array(256);
  let sum = 0;
  for (let b = 0; b < 256; b++) {
    starts[b] = sum;
    sum += counts[b];
  }
  const next = new Int32Array(n);
  for (let i = 0; i < n; i++) {
    const b = data[i];
    next[starts[b]++] = i;
  }
  const out = new Uint8Array(n);
  let idx = primaryIdx;
  for (let i = 0; i < n; i++) {
    idx = next[idx];
    out[i] = data[idx];
  }
  return out;
}

interface HuffNode {
  0?: HuffNode;
  1?: HuffNode;
  sym?: number;
}

function decodeIb1BwtMtfHuffman(encoded: string): Uint8Array | null {
  try {
    const raw = decodeAscii85Bytes(encoded);
    const dv = new DataView(raw.buffer, raw.byteOffset, raw.byteLength);
    const chunks: Uint8Array[] = [];
    let total = 0;
    let pos = 0;

    while (pos + 8 <= raw.length) {
      const primary = dv.getUint32(pos, true);
      const compLen = dv.getUint32(pos + 4, true);
      pos += 8;
      if (pos + compLen > raw.length) break;
      const block = raw.subarray(pos, pos + compLen);
      pos += compLen;

      // Bit reader (LSB first per byte)
      let bi = 0;
      let curByte = 0;
      let mask = 256;
      const readBit = (): number => {
        if (mask > 128) {
          curByte = bi < block.length ? block[bi++] : 0;
          mask = 1;
        }
        const bit = (curByte & mask) !== 0 ? 1 : 0;
        mask *= 2;
        return bit;
      };
      const readU32 = (): number => {
        let val = 0;
        for (let p = 0; p < 32; p++) {
          if (readBit() === 1) val += 2 ** p;
        }
        return val;
      };
      const readGamma = (): number => {
        let zeros = 0;
        while (readBit() === 0) {
          zeros++;
          if (zeros > 31) return 1;
        }
        let val = 1;
        for (let r = 0; r < zeros; r++) val = val * 2 + readBit();
        return val;
      };

      const outLen = readU32();
      if (outLen === 0) {
        continue;
      }
      if (outLen > 16_000_000) return null;

      // Build canonical Huffman tree
      const root: HuffNode = {};
      const numSyms = readGamma() - 1;
      if (numSyms > 0) {
        const syms: [number, number][] = [];
        for (let i = 0; i < numSyms; i++) {
          const sym = readGamma() - 1;
          const len = readGamma();
          syms.push([sym, len]);
        }
        syms.sort((a, b) => (a[1] !== b[1] ? a[1] - b[1] : a[0] - b[0]));
        let code = 0;
        let prevLen = syms[0][1];
        for (const [sym, len] of syms) {
          if (len > prevLen) {
            code <<= len - prevLen;
            prevLen = len;
          }
          let node = root;
          for (let bit = len - 1; bit >= 0; bit--) {
            const b = (code >>> bit) & 1;
            if (!node[b as 0 | 1]) node[b as 0 | 1] = {};
            node = node[b as 0 | 1]!;
          }
          node.sym = sym;
          code++;
        }
      }

      const decodeSym = (): number | null => {
        let node: HuffNode | undefined = root;
        while (node) {
          const b = readBit();
          node = node[b as 0 | 1];
          if (!node) return null;
          if (node.sym !== undefined) return node.sym;
        }
        return null;
      };

      // Decode RLE Huffman bytes
      const mtfIn = new Uint8Array(outLen);
      let written = 0;
      while (written < outLen) {
        const s = decodeSym();
        if (s === null) break;
        if (s === 256) {
          const val = decodeSym();
          if (val === null) break;
          const count = readGamma();
          for (let k = 0; k < count && written < outLen; k++) {
            mtfIn[written++] = val;
          }
        } else {
          mtfIn[written++] = s;
        }
      }

      // Single-context Move-To-Front decode
      const table = new Uint8Array(256);
      for (let i = 0; i < 256; i++) table[i] = i;
      const bwtIn = new Uint8Array(written);
      for (let i = 0; i < written; i++) {
        const idx = mtfIn[i];
        const ch = table[idx];
        bwtIn[i] = ch;
        if (idx > 0) {
          table.copyWithin(1, 0, idx);
          table[0] = ch;
        }
      }

      // Inverse BWT (primary is 0-based)
      const plain = inverseBwt(bwtIn, primary);
      chunks.push(plain);
      total += plain.length;
      if (total > 16_000_000) return null;
    }

    if (total === 0) return null;
    const merged = new Uint8Array(total);
    let off = 0;
    for (const c of chunks) {
      merged.set(c, off);
      off += c.length;
    }
    return merged;
  } catch {
    return null;
  }
}

function decodeIb1LzHuffman(encoded: string): Uint8Array | null {
  try {
    const raw = decodeAscii85Bytes(encoded);
    const dv = new DataView(raw.buffer, raw.byteOffset, raw.byteLength);
    const chunks: Uint8Array[] = [];
    let total = 0;
    let pos = 0;
    let prevK0: number | null = null;
    let prevK1: number | null = null;
    let prevK2: number | null = null;
    let prevK3: number | null = null;

    while (pos + 8 <= raw.length) {
      const primary = dv.getUint32(pos, true);
      const compLen = dv.getUint32(pos + 4, true);
      pos += 8;
      if (pos + compLen > raw.length) break;
      const block = raw.subarray(pos, pos + compLen);
      pos += compLen;

      // LSB-first bit buffer reader (matching IronBrew1 v2Lz)
      let bi = 0;
      let bitBuf = 0;
      let bitCnt = 0;
      const fill = (need: number) => {
        while (bitCnt < need && bi < block.length) {
          bitBuf |= block[bi++] << bitCnt;
          bitCnt += 8;
        }
      };
      const readBit = (): number => {
        if (bitCnt === 0) fill(1);
        const b = bitBuf & 1;
        bitBuf >>>= 1;
        bitCnt -= 1;
        return b;
      };
      const readBits = (n: number): number => {
        if (n <= 0) return 0;
        fill(n);
        const mask = n >= 32 ? 0xffffffff : (1 << n) - 1;
        const v = bitBuf & mask;
        bitBuf >>>= n;
        bitCnt -= n;
        return v;
      };
      const readGamma = (): number => {
        let zeros = 0;
        while (readBit() === 0) {
          zeros++;
          if (zeros > 31) break;
        }
        if (zeros === 0) return 1;
        let v = 1;
        for (let i = 0; i < zeros; i++) v = v * 2 + readBit();
        return v;
      };
      const readRice = (k: number): number => {
        let q = 0;
        while (readBit() === 0) {
          q++;
          if (q > 1_000_000) break;
        }
        if (k === 0) return q;
        return q * (1 << k) + readBits(k);
      };
      const readTree = (isByte: boolean): HuffNode => {
        const root: HuffNode = {};
        const count = readGamma() - 1;
        if (count <= 0) return root;
        const byLen: number[][] = [];
        let maxLen = 0;
        let prevSym = -1;
        let prevLen = 0;
        for (let i = 0; i < count; i++) {
          let sym: number;
          if (isByte) {
            if (i === 0) sym = readBits(8);
            else sym = prevSym + readGamma();
          } else {
            const g = readGamma();
            if (i === 0) sym = g - 1;
            else sym = prevSym + g;
          }
          let len: number;
          if (i === 0) len = readGamma();
          else len = readBit() === 1 ? prevLen : readGamma();
          if (len > maxLen) maxLen = len;
          if (!byLen[len]) byLen[len] = [];
          byLen[len].push(sym);
          prevSym = sym;
          prevLen = len;
        }
        let code = 0;
        let curLen = 0;
        for (let len = 1; len <= maxLen; len++) {
          const list = byLen[len];
          if (!list) continue;
          list.sort((a, b) => a - b);
          if (len > curLen) {
            code <<= len - curLen;
            curLen = len;
          }
          for (const sym of list) {
            let node = root;
            for (let b = len - 1; b >= 0; b--) {
              const bit = (code >>> b) & 1;
              if (!node[bit as 0 | 1]) node[bit as 0 | 1] = {};
              node = node[bit as 0 | 1]!;
            }
            node.sym = sym;
            code++;
          }
        }
        return root;
      };
      const decodeSym = (root: HuffNode): number | null => {
        let node: HuffNode | undefined = root;
        while (node) {
          node = node[readBit() as 0 | 1];
          if (!node) return null;
          if (node.sym !== undefined) return node.sym;
        }
        return null;
      };

      const tLit0 = readTree(false);
      const tLitZ = readTree(false);
      const tLitR = readTree(false);
      const tVal0 = readTree(true);
      const tValZ = readTree(true);

      const mode = readBits(2);
      let k0 = 0, k1 = 0, k2 = 0, k3 = 0;
      const deltaMap = [-1, 0, 1, 2];
      if (mode === 0) {
        k0 = prevK0 ?? 0;
        k1 = prevK1 ?? 0;
        k2 = prevK2 ?? 0;
        k3 = prevK3 ?? 0;
      } else if (mode === 1) {
        k0 = (prevK0 ?? 0) + deltaMap[readBits(2)];
        k1 = (prevK1 ?? 0) + deltaMap[readBits(2)];
        k2 = (prevK2 ?? 0) + deltaMap[readBits(2)];
        k3 = (prevK3 ?? 0) + deltaMap[readBits(2)];
        prevK0 = k0; prevK1 = k1; prevK2 = k2; prevK3 = k3;
      } else {
        k0 = readBits(4);
        k1 = readBits(4);
        k2 = readBits(4);
        k3 = readBits(4);
        prevK0 = k0; prevK1 = k1; prevK2 = k2; prevK3 = k3;
      }

      const mtfIn: number[] = [];
      let prevZero = false;
      let prevRun = false;
      while (mtfIn.length < 16_000_000) {
        const tree = prevRun ? tLitR : prevZero ? tLitZ : tLit0;
        const s = decodeSym(tree);
        if (s === null || s === 260) break;
        if (s === 256) {
          const val = decodeSym(prevZero ? tValZ : tVal0);
          if (val === null) break;
          const cnt = readRice(readBit() === 0 ? k2 : k3) + 1;
          for (let i = 0; i < cnt; i++) mtfIn.push(val);
          prevZero = val === 0;
          prevRun = true;
        } else if (s === 257) {
          const cnt = readRice(readBit() === 0 ? k0 : k1) + 1;
          for (let i = 0; i < cnt; i++) mtfIn.push(0);
          prevZero = true;
          prevRun = true;
        } else if (s === 258) {
          const cnt = 2 + readBits(5);
          for (let i = 0; i < cnt; i++) mtfIn.push(0);
          prevZero = true;
          prevRun = true;
        } else if (s === 259) {
          const val = decodeSym(prevZero ? tValZ : tVal0);
          if (val === null) break;
          const cnt = 2 + readBits(3);
          for (let i = 0; i < cnt; i++) mtfIn.push(val);
          prevZero = val === 0;
          prevRun = true;
        } else {
          mtfIn.push(s);
          prevZero = s === 0;
          prevRun = false;
        }
      }

      // Context-adaptive Move-To-Front (256 MTF lists indexed by previous byte)
      const lists: Uint8Array[] = new Array(256);
      for (let i = 0; i < 256; i++) {
        const a = new Uint8Array(256);
        for (let j = 0; j < 256; j++) a[j] = j;
        lists[i] = a;
      }
      const bwtIn = new Uint8Array(mtfIn.length);
      let ctx = 0;
      for (let i = 0; i < mtfIn.length; i++) {
        const list = lists[ctx];
        const idx = mtfIn[i];
        const ch = list[idx];
        bwtIn[i] = ch;
        if (idx > 0) {
          list.copyWithin(1, 0, idx);
          list[0] = ch;
        }
        ctx = ch;
      }

      const plain = inverseBwt(bwtIn, primary);
      chunks.push(plain);
      total += plain.length;
      if (total > 16_000_000) return null;
    }

    if (total === 0) return null;
    const merged = new Uint8Array(total);
    let off = 0;
    for (const c of chunks) {
      merged.set(c, off);
      off += c.length;
    }
    return merged;
  } catch {
    return null;
  }
}

function tryAccelerateIb1Payload(source: string): { code: string; predecoded: Uint8Array | null } {
  const isBwtMtf =
    source.includes('256') &&
    source.includes('128') &&
    /for\s+[a-z]+=0,255\s+do\s+[a-z]+\[[a-z]+\+1\]=/.test(source);
  const isV2Lz =
    /local\s+[a-z]+=-1\s+local\s+[a-z]+=256\s+local\s+[a-z]+=257\s+local\s+[a-z]+=258/.test(source);

  if (!isBwtMtf && !isV2Lz) {
    return { code: source, predecoded: null };
  }

  // Match `varName = decoderFn([==[...]==])` or `local varName = decoderFn([==[...]==])`
  const callRe = /(\b(?:local\s+)?[A-Za-z_]\w*\s*=\s*)([A-Za-z_]\w*)\(\s*\[(=*)\[([\s\S]+?)\]\3\]\s*\)/g;
  let m: RegExpExecArray | null;
  while ((m = callRe.exec(source)) !== null) {
    const payload = m[4];
    if (payload.length < 40) continue;
    const decoded = isBwtMtf
      ? decodeIb1BwtMtfHuffman(payload)
      : decodeIb1LzHuffman(payload);
    if (decoded && decoded.length > 0) {
      const patched =
        source.slice(0, m.index) +
        m[1] +
        ' __IB1_PREDECODED ' +
        source.slice(m.index + m[0].length);
      return { code: patched, predecoded: decoded };
    }
  }
  return { code: source, predecoded: null };
}

// ---------- AST Key & Opcode Classifier ----------

type IB1OpKind =
  | 'MOVE'
  | 'MOVE_BATCH'
  | 'LOADK'
  | 'LOADK_BATCH'
  | 'LOADNIL'
  | 'LOADNIL_BATCH'
  | 'LOADLIT'
  | 'LOADBOOL'
  | 'GETGLOBAL'
  | 'SETGLOBAL'
  | 'GETUPVAL'
  | 'SETUPVAL'
  | 'GETTABLE'
  | 'GETTABLE_K'
  | 'GETTABLE_I'
  | 'SETTABLE'
  | 'SETTABLE_RC' // R[A][R[B]] = C
  | 'SETTABLE_RK' // R[A][R[B]] = K[C]
  | 'SETTABLE_KR' // R[A][K[B]] = R[C]
  | 'SETTABLE_KK' // R[A][K[B]] = K[C]
  | 'SETTABLE_KC' // R[A][K[B]] = C
  | 'SETTABLE_IR' // R[A][B] = R[C]
  | 'SETTABLE_IK' // R[A][B] = K[C]
  | 'SETTABLE_IC' // R[A][B] = C
  | 'NEWTABLE'
  | 'SELF'
  | 'SELF_K'
  | 'ADD' | 'ADD_RK' | 'ADD_KR' | 'ADD_KK'
  | 'SUB' | 'SUB_RK' | 'SUB_KR' | 'SUB_KK'
  | 'MUL' | 'MUL_RK' | 'MUL_KR' | 'MUL_KK'
  | 'DIV' | 'DIV_RK' | 'DIV_KR' | 'DIV_KK'
  | 'IDIV' | 'IDIV_RK' | 'IDIV_KR' | 'IDIV_KK'
  | 'MOD' | 'MOD_RK' | 'MOD_KR' | 'MOD_KK'
  | 'POW' | 'POW_RK' | 'POW_KR' | 'POW_KK'
  | 'UNM' | 'NOT' | 'LEN'
  | 'CONCAT' | 'CONCAT_RANGE'
  | 'EQ' | 'NEQ' | 'LT' | 'LE' | 'GT' | 'GE'
  | 'JMP'
  | 'JUMPIF'
  | 'JUMPIFNOT'
  | 'CALL_0_0'      // R[A]()
  | 'CALL_1_0'      // R[A](R[A+1])
  | 'CALL_1_1'      // R[A] = R[A](R[A+1])
  | 'CALL_0_1'      // R[A] = R[A]()
  | 'CALL_0_VAR'    // R[A] = R[A](unpack(R, A+1, TOP))
  | 'CALL_FIXED'    // R[A](unpack(R, A+1, A+B-1)) -> C results / or R[A..A+C-2]
  | 'CALL_TOP_RET'  // j = {R[A](unpack(R, A+1, A+B-1))}; TOP = A + #j - 1
  | 'CALL_VAR_ARGS_0' // R[A](unpack(R, A+1, TOP))
  | 'CALL_VAR_ARGS_FIXED' // unpack results into A..A+C-2
  | 'CALL_VAR_BOTH' // R[A](unpack(R, A+1, TOP)) -> TOP
  | 'CALL_N_0'      // R[A](R[A+1]..R[A+B-1])
  | 'CALL_N_1'      // R[A] = R[A](R[A+1]..R[A+B-1])
  | 'CALL_GENERIC'  // full Lua 5.1 style
  | 'TAILCALL'
  | 'RETURN0'
  | 'RETURN1'
  | 'RETURN_MULTI'
  | 'RETURN_TOP'
  | 'FORPREP'
  | 'FORLOOP_POS'
  | 'FORLOOP_GEN'
  | 'TFORCALL'
  | 'SETLIST'
  | 'SETLIST_TOP'
  | 'CLOSURE'
  | 'CLOSURE_NO_UP'
  | 'CLOSE'
  | 'VARARG'
  | 'VARARG_TOP'
  | 'GETINST'
  | 'UNKNOWN';

interface OpInfo {
  kind: IB1OpKind;
  litValue?: unknown;
  raw?: string;
}

interface WrapMeta {
  wrapStart: number;
  wrapEnd: number;
  cParam: string;
  instrKey: number;
  numParamsKey: number;
  isVarargKey: number;
  protosKey: number;
  constsKey: number;
  upvalsKey: number | null;
  maxStackKey: number | null;
  opKey: number;
  aKey: number;
  bKey: number;
  cKey: number;
  opKeyRef: number | string;
  aKeyRef: number | string;
  bKeyRef: number | string;
  cKeyRef: number | string;
  fieldKeyLocals: Map<string, number>;
  retStmtPos: number;
  opMap: Map<number, OpInfo>;
}

function getNumericIndex(expr: any, constMap?: Map<string, number>): number | null {
  if (!expr) return null;
  if (expr.type === 'NumericLiteral') return expr.value;
  if (expr.type === 'Identifier' && constMap?.has(expr.name)) {
    return constMap.get(expr.name)!;
  }
  if (expr.type === 'UnaryExpression') {
    const a = getNumericIndex(expr.argument, constMap);
    if (a === null) return null;
    if (expr.operator === '-') return -a;
    if (expr.operator === '+') return a;
    return null;
  }
  if (expr.type === 'BinaryExpression') {
    const l = getNumericIndex(expr.left, constMap);
    const r = getNumericIndex(expr.right, constMap);
    if (l === null || r === null) return null;
    if (expr.operator === '+') return l + r;
    if (expr.operator === '-') return l - r;
    if (expr.operator === '*') return l * r;
    if (expr.operator === '/' && r !== 0) return l / r;
    if (expr.operator === '//' && r !== 0) return Math.floor(l / r);
    return null;
  }
  return null;
}

function invertCmpOp(op: string): string | null {
  if (op === '>') return '<=';
  if (op === '<') return '>=';
  if (op === '>=') return '<';
  if (op === '<=') return '>';
  if (op === '==') return '~=';
  if (op === '~=') return '==';
  return null;
}

function flipCmpOp(op: string): string | null {
  if (op === '>') return '<';
  if (op === '<') return '>';
  if (op === '>=') return '<=';
  if (op === '<=') return '>=';
  if (op === '==') return '==';
  if (op === '~=') return '~=';
  return null;
}

function extractOpCondition(
  cond: any,
  opVar: string
): { operator: string; value: number } | null {
  if (!cond) return null;
  if (cond.type === 'UnaryExpression' && cond.operator === 'not') {
    const inner = extractOpCondition(cond.argument, opVar);
    if (!inner) return null;
    const inv = invertCmpOp(inner.operator);
    return inv ? { operator: inv, value: inner.value } : null;
  }
  if (cond.type === 'BinaryExpression') {
    const rVal = getNumericIndex(cond.right);
    if (cond.left?.type === 'Identifier' && cond.left.name === opVar && rVal !== null) {
      return { operator: cond.operator, value: rVal };
    }
    const lVal = getNumericIndex(cond.left);
    if (cond.right?.type === 'Identifier' && cond.right.name === opVar && lVal !== null) {
      const flipped = flipCmpOp(cond.operator);
      return flipped ? { operator: flipped, value: lVal } : null;
    }
  }
  return null;
}

function isSimpleId(n: any, name: string): boolean {
  return Boolean(n && n.type === 'Identifier' && n.name === name);
}

function flattenOpSwitch(
  stmt: any,
  opVar: string,
  allowed: Set<number>,
  out: Map<number, any[]>
) {
  if (!stmt || allowed.size === 0) return;
  if (stmt.type === 'DoStatement') {
    for (const s of stmt.body) flattenOpSwitch(s, opVar, allowed, out);
    return;
  }
  if (stmt.type === 'IfStatement') {
    let remaining = new Set<number>(allowed);
    for (const cl of stmt.clauses) {
      if (remaining.size === 0) break;
      if (cl.type === 'ElseClause') {
        const body = cl.body;
        if (body.length === 1 && (body[0].type === 'IfStatement' || body[0].type === 'DoStatement')) {
          flattenOpSwitch(body[0], opVar, remaining, out);
        } else {
          for (const op of remaining) if (!out.has(op)) out.set(op, body);
        }
        return;
      }
      const opCond = extractOpCondition(cl.condition, opVar);
      if (opCond) {
        const val = opCond.value;
        const operator = opCond.operator;
        const tSet = new Set<number>();
        const fSet = new Set<number>();
        for (const x of remaining) {
          let hit = false;
          if (operator === '>=') hit = x >= val;
          else if (operator === '>') hit = x > val;
          else if (operator === '<=') hit = x <= val;
          else if (operator === '<') hit = x < val;
          else if (operator === '==') hit = x === val;
          else if (operator === '~=') hit = x !== val;
          if (hit) tSet.add(x);
          else fSet.add(x);
        }
        if (tSet.size > 0) {
          const body = cl.body;
          if (body.length === 1 && (body[0].type === 'IfStatement' || body[0].type === 'DoStatement')) {
            flattenOpSwitch(body[0], opVar, tSet, out);
          } else if (tSet.size === 1) {
            for (const op of tSet) if (!out.has(op)) out.set(op, body);
          } else {
            const firstNested = body.find((s: any) => s.type === 'IfStatement');
            if (body.length === 1 && firstNested) {
              flattenOpSwitch(firstNested, opVar, tSet, out);
            } else {
              for (const op of tSet) if (!out.has(op)) out.set(op, body);
            }
          }
        }
        remaining = fSet;
      } else {
        for (const op of remaining) if (!out.has(op)) out.set(op, [stmt]);
        return;
      }
    }
    return;
  }
  for (const op of allowed) {
    if (!out.has(op)) out.set(op, [stmt]);
  }
}

function normalizeExpr(
  node: any,
  src: string,
  env: {
    reg: string;
    consts: string;
    envVar: string;
    upvals: string;
    protos: string;
    inst: string;
    pc: string;
    top: string;
    instrs: string;
    opKeyRef: number | string;
    aKeyRef: number | string;
    bKeyRef: number | string;
    cKeyRef: number | string;
  }
): string {
  if (!node) return '';
  switch (node.type) {
    case 'Identifier': {
      const n = node.name;
      if (n === env.reg) return 'R';
      if (n === env.consts) return 'K';
      if (n === env.envVar) return 'ENV';
      if (n === env.upvals) return 'U';
      if (n === env.protos) return 'P';
      if (n === env.inst) return 'I';
      if (n === env.pc) return 'PC';
      if (n === env.top) return 'TOP';
      if (n === env.instrs) return 'IS';
      return n;
    }
    case 'IndexExpression': {
      const base = normalizeExpr(node.base, src, env);
      if (base === 'I') {
        const idxNum = getNumericIndex(node.index);
        const idxRef: number | string | null =
          idxNum !== null ? idxNum : node.index?.type === 'Identifier' ? node.index.name : null;
        if (idxRef !== null) {
          if (idxRef === env.aKeyRef) return 'A';
          if (idxRef === env.bKeyRef) return 'B';
          if (idxRef === env.cKeyRef) return 'C';
          if (idxRef === env.opKeyRef) return 'OP';
        }
      }
      return `${base}[${normalizeExpr(node.index, src, env)}]`;
    }
    case 'NumericLiteral':
      return String(node.value);
    case 'BooleanLiteral':
      return String(node.value);
    case 'NilLiteral':
      return 'nil';
    case 'StringLiteral':
      return JSON.stringify(node.value ?? node.raw);
    case 'UnaryExpression':
      return `(${node.operator}${normalizeExpr(node.argument, src, env)})`;
    case 'BinaryExpression':
      return `(${normalizeExpr(node.left, src, env)}${node.operator}${normalizeExpr(node.right, src, env)})`;
    case 'LogicalExpression':
      return `(${normalizeExpr(node.left, src, env)} ${node.operator} ${normalizeExpr(node.right, src, env)})`;
    case 'CallExpression':
      return `${normalizeExpr(node.base, src, env)}(${node.arguments.map((a: any) => normalizeExpr(a, src, env)).join(',')})`;
    case 'TableConstructorExpression':
      return `{${node.fields.length}}`;
    default:
      return node.range ? src.slice(node.range[0], node.range[1]) : node.type;
  }
}

function classifyOpHandler(
  stmts: any[],
  src: string,
  ctx: {
    reg: string;
    consts: string;
    envVar: string;
    upvals: string;
    protos: string;
    inst: string;
    pc: string;
    top: string;
    instrs: string;
    wrapFnName: string;
    opKeyRef: number | string;
    aKeyRef: number | string;
    bKeyRef: number | string;
    cKeyRef: number | string;
    unpackName: string;
  }
): OpInfo {
  const flat: any[] = [];
  const collect = (arr: any[]) => {
    for (const s of arr) {
      if (s.type === 'DoStatement') collect(s.body);
      else flat.push(s);
    }
  };
  collect(stmts);
  const firstRanged = stmts.find((s) => s?.range);
  const lastRanged = [...stmts].reverse().find((s) => s?.range);
  const raw =
    firstRanged?.range && lastRanged?.range
      ? src.slice(firstRanged.range[0], lastRanged.range[1])
      : '';

  if (flat.length === 0) return { kind: 'UNKNOWN', raw };

  const norm = (n: any) => normalizeExpr(n, src, ctx);

  // Single statement handlers (the vast majority!)
  if (flat.length === 1) {
    const s = flat[0];
    if (s.type === 'ReturnStatement') {
      if (s.arguments.length === 0) return { kind: 'RETURN0', raw };
      if (s.arguments.length === 1) {
        const arg = norm(s.arguments[0]);
        if (arg === 'R[A]') return { kind: 'RETURN1', raw };
        if (/unpack|table\.unpack/.test(arg) || /\(\s*R\s*,\s*A/.test(arg)) return { kind: 'RETURN_MULTI', raw };
      }
      return { kind: 'RETURN1', raw };
    }
    if (s.type === 'CallStatement') {
      const e = s.expression;
      if (e.type === 'CallExpression' && norm(e.base) === 'R[A]') {
        const args = e.arguments.map(norm);
        if (args.length === 0) return { kind: 'CALL_0_0', raw };
        if (args.length === 1 && args[0] === 'R[(A+1)]') return { kind: 'CALL_1_0', raw };
        if (args.length === 1 && args[0].includes('TOP')) return { kind: 'CALL_VAR_ARGS_0', raw };
        return { kind: 'CALL_N_0', raw };
      }
    }
    if (s.type === 'IfStatement' && s.clauses.length === 1 && s.clauses[0].type === 'IfClause') {
      const cl = s.clauses[0];
      const cond = norm(cl.condition);
      const bodyNorm =
        cl.body.length === 1 && cl.body[0].type === 'AssignmentStatement'
          ? `${norm(cl.body[0].variables[0])}=${norm(cl.body[0].init[0])}`
          : '';
      if (bodyNorm === 'PC=B') {
        if (cond === 'R[A]') return { kind: 'JUMPIF', raw };
        if (cond === '(notR[A])' || cond === '(not R[A])') return { kind: 'JUMPIFNOT', raw };
      }
    }
    if (s.type === 'AssignmentStatement' && s.variables.length === 1 && s.init.length === 1) {
      const lhs = norm(s.variables[0]);
      const rhs = norm(s.init[0]);
      if (lhs === 'PC' && rhs === 'B') return { kind: 'JMP', raw };
      if (lhs === 'R[A]') {
        if (rhs === 'R[B]') return { kind: 'MOVE', raw };
        if (rhs === 'K[B]') return { kind: 'LOADK', raw };
        if (rhs === 'nil') return { kind: 'LOADNIL', raw };
        if (rhs === '{0}') return { kind: 'NEWTABLE', raw };
        if (rhs === 'ENV[K[B]]') return { kind: 'GETGLOBAL', raw };
        if (rhs === 'R[B][R[C]]') return { kind: 'GETTABLE', raw };
        if (rhs === 'R[B][K[C]]') return { kind: 'GETTABLE_K', raw };
        if (rhs === 'R[B][C]') return { kind: 'GETTABLE_I', raw };
        if (rhs === '(#R[B])') return { kind: 'LEN', raw };
        if (rhs === '(notR[B])' || rhs === '(not R[B])') return { kind: 'NOT', raw };
        if (rhs === '(-R[B])') return { kind: 'UNM', raw };
        if (rhs === 'IS[(PC+B)]') return { kind: 'GETINST', raw };
        if (rhs === 'R[A]()') return { kind: 'CALL_0_1', raw };
        if (rhs === 'R[A](R[(A+1)])') return { kind: 'CALL_1_1', raw };
        if (
          s.init[0].type === 'CallExpression' &&
          s.init[0].base?.name === ctx.wrapFnName &&
          rhs.includes('P[B]')
        ) {
          return { kind: 'CLOSURE_NO_UP', raw };
        }
        // Binary arithmetic / concat / comparisons
        const binMap: Record<string, IB1OpKind> = {
          '+': 'ADD',
          '-': 'SUB',
          '*': 'MUL',
          '/': 'DIV',
          '//': 'IDIV',
          '%': 'MOD',
          '^': 'POW',
          '..': 'CONCAT',
          '==': 'EQ',
          '~=': 'NEQ',
          '<': 'LT',
          '<=': 'LE',
          '>': 'GT',
          '>=': 'GE',
        };
        if (s.init[0].type === 'BinaryExpression') {
          const op = s.init[0].operator;
          const base = binMap[op];
          if (base) {
            const ls = norm(s.init[0].left);
            const rs = norm(s.init[0].right);
            if (base === 'EQ' || base === 'NEQ' || base === 'LT' || base === 'LE' || base === 'GT' || base === 'GE') {
              return { kind: base, raw };
            }
            if (base === 'CONCAT') return { kind: 'CONCAT', raw };
            if (ls === 'R[B]' && rs === 'R[C]') return { kind: base, raw };
            if (ls === 'R[B]' && rs === 'K[C]') return { kind: `${base}_RK` as IB1OpKind, raw };
            if (ls === 'K[B]' && rs === 'R[C]') return { kind: `${base}_KR` as IB1OpKind, raw };
            if (ls === 'K[B]' && rs === 'K[C]') return { kind: `${base}_KK` as IB1OpKind, raw };
            return { kind: base, raw };
          }
        }
        if (s.init[0].type === 'NumericLiteral') {
          return { kind: 'LOADLIT', litValue: s.init[0].value, raw };
        }
        if (s.init[0].type === 'BooleanLiteral') {
          return { kind: 'LOADLIT', litValue: s.init[0].value, raw };
        }
        if (s.init[0].type === 'StringLiteral') {
          return { kind: 'LOADLIT', litValue: s.init[0].value ?? s.init[0].raw, raw };
        }
      }
      if (lhs === 'ENV[K[B]]' && rhs === 'R[A]') return { kind: 'SETGLOBAL', raw };
      if (lhs === 'R[A][R[B]]') {
        if (rhs === 'R[C]') return { kind: 'SETTABLE', raw };
        if (rhs === 'C') return { kind: 'SETTABLE_RC', raw };
        if (rhs === 'K[C]') return { kind: 'SETTABLE_RK', raw };
      }
      if (lhs === 'R[A][K[B]]') {
        if (rhs === 'R[C]') return { kind: 'SETTABLE_KR', raw };
        if (rhs === 'K[C]') return { kind: 'SETTABLE_KK', raw };
        if (rhs === 'C') return { kind: 'SETTABLE_KC', raw };
      }
      if (lhs === 'R[A][B]') {
        if (rhs === 'R[C]') return { kind: 'SETTABLE_IR', raw };
        if (rhs === 'K[C]') return { kind: 'SETTABLE_IK', raw };
        if (rhs === 'C') return { kind: 'SETTABLE_IC', raw };
      }
    }
  }

  // Multi-statement handlers
  const rawCompact = raw.replace(/\s+/g, ' ');
  const normAll = flat
    .map((s) => {
      if (s.type === 'AssignmentStatement') {
        return `${s.variables.map(norm).join(',')}=${s.init.map(norm).join(',')}`;
      }
      if (s.type === 'LocalStatement') {
        return `local ${s.variables.map(norm).join(',')}=${s.init.map(norm).join(',')}`;
      }
      if (s.type === 'CallStatement') return norm(s.expression);
      if (s.type === 'ReturnStatement') return `return ${s.arguments.map(norm).join(',')}`;
      return s.type;
    })
    .join(';');

  // Super-ops (batch MOVE / LOADK / LOADNIL)
  if (/for\s+\w+\s*=\s*1\s*,/.test(rawCompact)) {
    const forStmt = flat.find((s) => s.type === 'ForNumericStatement');
    if (forStmt && forStmt.body.length === 1 && forStmt.body[0].type === 'AssignmentStatement') {
      const a0 = forStmt.body[0];
      const lhs = norm(a0.variables[0]);
      const rhs = norm(a0.init[0]);
      if (lhs.startsWith('R[A[') && rhs.startsWith('R[B[')) return { kind: 'MOVE_BATCH', raw };
      if (lhs.startsWith('R[A[') && rhs.startsWith('K[B[')) return { kind: 'LOADK_BATCH', raw };
      if (lhs.startsWith('R[A[') && rhs === 'nil') return { kind: 'LOADNIL_BATCH', raw };
      if (/\*\s*(?:50|100|500)\b/.test(rawCompact) || (lhs.includes('+') && rhs.startsWith('R['))) {
        return { kind: 'SETLIST', raw };
      }
    }
    if (rawCompact.includes(`${ctx.wrapFnName}(`) && raw.includes('[')) {
      return { kind: 'CLOSURE', raw };
    }
  }

  // Upvalues
  if (normAll.includes('=U[B]') && /\[1\]\[.*\[2\]\]/.test(rawCompact)) {
    return { kind: 'GETUPVAL', raw };
  }
  if (/local\s+\w+=\w+\[B\]/.test(normAll) && rawCompact.includes('[1][')) {
    if (rawCompact.includes(']=') && /\[[a-z0-9_]+\[2\]\]\s*=/.test(rawCompact)) {
      return { kind: 'SETUPVAL', raw };
    }
    return { kind: 'GETUPVAL', raw };
  }

  // SELF (R[A+1]=R[B]; R[A]=R[B][R[C]] or R[B][K[C]])
  if (normAll.includes('A') && normAll.includes('B') && normAll.includes('C') && raw.includes('+1]') && raw.includes('[')) {
    if (normAll.includes('K[C]')) return { kind: 'SELF_K', raw };
    if (normAll.includes('R[C]')) return { kind: 'SELF', raw };
  }

  // FORPREP (matches both `R[a], PC = {j, m, r}, B` and `PC = B` forms)
  if (
    (/\{[^,}]+,[^,}]+,[^,}]+\}/.test(rawCompact) || /=\{3\}/.test(normAll)) &&
    normAll.includes('PC') &&
    /(?:=|,)\s*B\b/.test(normAll)
  ) {
    return { kind: 'FORPREP', raw };
  }
  // FORLOOP
  if (rawCompact.includes('[3]') && rawCompact.includes('[2]') && rawCompact.includes('[1]')) {
    if (rawCompact.includes('<0') || rawCompact.includes('>0')) return { kind: 'FORLOOP_GEN', raw };
    return { kind: 'FORLOOP_POS', raw };
  }

  // CLOSE
  if (rawCompact.includes('==') && rawCompact.includes('>=') && rawCompact.includes('[2]') && !rawCompact.includes('P[')) {
    return { kind: 'CLOSE', raw };
  }

  // CLOSURE
  if (rawCompact.includes(`${ctx.wrapFnName}(`) && normAll.includes('P[B]')) {
    return { kind: 'CLOSURE', raw };
  }

  // Calls with local a = I[A] — ONLY match when the handler actually performs a call on R[a]
  if (flat[0].type === 'LocalStatement' && norm(flat[0].init[0]) === 'A') {
    const aLocal = flat[0].variables[0]?.name || '';
    const hasRealCall =
      aLocal.length > 0 &&
      new RegExp(`\\b${ctx.reg}\\[${aLocal}\\]\\s*\\(`).test(rawCompact);
    if (hasRealCall) {
      const hasTopAssign = raw.includes(`${ctx.top}=`) || raw.includes(`${ctx.top} =`);
      const hasTopArg = raw.includes(`,${ctx.top})`);
      const hasFixedLen = /A\s*\+\s*B\s*-\s*1|\+\w+\[\d+\]-1/.test(rawCompact);
      const hasUnpack = raw.includes(`${ctx.unpackName}(`);
      const hasAssignSelf = new RegExp(`\\b${ctx.reg}\\[${aLocal}\\]\\s*=\\s*${ctx.reg}\\[${aLocal}\\]\\s*\\(`).test(rawCompact);
      const isZeroArg = new RegExp(`\\b${ctx.reg}\\[${aLocal}\\]\\s*\\(\\s*\\)`).test(rawCompact);
      if (hasTopAssign && hasFixedLen) return { kind: 'CALL_TOP_RET', raw };
      if (hasTopArg && hasTopAssign) return { kind: 'CALL_VAR_BOTH', raw };
      if (hasTopArg && hasAssignSelf) return { kind: 'CALL_0_VAR', raw };
      if (hasTopArg && !hasAssignSelf) return { kind: 'CALL_VAR_ARGS_0', raw };
      if (isZeroArg) return { kind: hasAssignSelf ? 'CALL_0_1' : 'CALL_0_0', raw };
      if (hasAssignSelf && !hasUnpack) return { kind: 'CALL_1_1', raw };
      if (!hasAssignSelf && !hasUnpack) return { kind: 'CALL_1_0', raw };
      if (hasUnpack) return { kind: 'CALL_FIXED', raw };
      return { kind: 'CALL_GENERIC', raw };
    }
  }

  // VARARG
  if (rawCompact.includes('...') && !rawCompact.includes('return')) {
    return { kind: 'VARARG', raw };
  }

  return { kind: 'UNKNOWN', raw };
}

function analyzeWrapAst(src: string): WrapMeta | null {
  const re =
    /(?:\blocal\s+function\s+([A-Za-z_]\w*)|([A-Za-z_]\w*)\s*=\s*function)\s*\(\s*([A-Za-z_]\w*)\s*,\s*([A-Za-z_]\w*)\s*,\s*([A-Za-z_]\w*)\s*,\s*\.\.\.\s*\)/g;
  let m: RegExpExecArray | null;
  let best: RegExpExecArray | null = null;
  while ((m = re.exec(src)) !== null) {
    best = m;
  }
  if (!best) return null;

  const wrapFnName = best[1] || best[2];
  const cParam = best[3];
  const uParam = best[4];
  const envParam = best[5];

  let ast: any;
  try {
    ast = luaparse.parse(src, { luaVersion: '5.3', ranges: true });
  } catch {
    return null;
  }

  let wrapNode: any = null;
  const findWrap = (n: any) => {
    if (!n || typeof n !== 'object' || wrapNode) return;
    if (
      n.type === 'AssignmentStatement' &&
      n.range &&
      Math.abs(n.range[0] - best!.index) <= 4 &&
      (n.init?.[0]?.type === 'FunctionExpression' || n.init?.[0]?.type === 'FunctionDeclaration')
    ) {
      wrapNode = n.init[0];
      return;
    }
    if (
      (n.type === 'FunctionDeclaration' || n.type === 'FunctionExpression') &&
      n.range &&
      n.range[0] >= best!.index &&
      n.range[0] <= best!.index + 20 &&
      n.parameters?.length >= 3
    ) {
      wrapNode = n;
      return;
    }
    for (const k of Object.keys(n)) {
      if (k === 'loc' || k === 'range') continue;
      const v = n[k];
      if (Array.isArray(v)) v.forEach(findWrap);
      else if (v && typeof v === 'object' && v.type) findWrap(v);
    }
  };
  findWrap(ast);
  if (!wrapNode || !wrapNode.body) return null;

  // Read top locals: instrs, numParams, isVararg, protos, consts
  const headerKeys: { varName: string; key: number }[] = [];
  for (const s of wrapNode.body) {
    if (s.type === 'LocalStatement' && s.init?.length === 1) {
      const init = s.init[0];
      if (init.type === 'IndexExpression' && isSimpleId(init.base, cParam)) {
        const key = getNumericIndex(init.index);
        if (key !== null) {
          headerKeys.push({ varName: s.variables[0].name, key });
        }
      }
    }
  }
  if (headerKeys.length < 5) return null;
  const instrsVar = headerKeys[0].varName;
  const instrKey = headerKeys[0].key;
  const numParamsKey = headerKeys[1].key;
  const isVarargKey = headerKeys[2].key;
  const protosVar = headerKeys[3].varName;
  const protosKey = headerKeys[3].key;
  const constsVar = headerKeys[4].varName;
  const constsKey = headerKeys[4].key;

  // Find inner closure function
  const retStmt = wrapNode.body.find((s: any) => s.type === 'ReturnStatement');
  const innerFn = retStmt?.arguments?.[0];
  if (!innerFn || !innerFn.body) return null;

  // Find maxStackKey & reg/pc/top vars
  let maxStackKey: number | null = null;
  let regVar = '';
  let pcVar = '';
  let topVar = '';
  let unpackName = 'unpack';

  for (const s of innerFn.body) {
    if (s.type === 'LocalStatement' && s.variables.length === 1 && s.init.length === 1) {
      const init = s.init[0];
      const vName = s.variables[0].name;
      if (init.type === 'CallExpression' && init.arguments?.length === 1) {
        const arg0 = init.arguments[0];
        if (arg0.type === 'IndexExpression' && isSimpleId(arg0.base, cParam)) {
          maxStackKey = getNumericIndex(arg0.index);
          regVar = vName;
        }
      }
      if (!regVar && init.type === 'TableConstructorExpression' && init.fields.length === 0) {
        // Could be `local l = {}` (stack) or `local bl = {}` (vararg)
        regVar = vName;
      }
      if (init.type === 'NumericLiteral' && init.value === 1 && !pcVar) {
        pcVar = vName;
      } else if (init.type === 'UnaryExpression' && init.operator === '-' && init.argument?.value === 1 && !topVar) {
        topVar = vName;
      }
    }
  }

  // Collect ALL top-level `local x = cParam[NUM]` aliases inside Wrap (used by newer IronBrew1 variants)
  const fieldKeyLocals = new Map<string, number>();
  for (const s of wrapNode.body) {
    if (s.type === 'LocalStatement' && s.init?.length === 1) {
      const init = s.init[0];
      if (init.type === 'IndexExpression' && isSimpleId(init.base, cParam)) {
        const key = getNumericIndex(init.index);
        if (key !== null) {
          fieldKeyLocals.set(s.variables[0].name, key);
        }
      }
    }
  }
  // Also collect `local x = cParam[NUM]` inside innerFn.body (before the VM loop)
  for (const s of innerFn.body) {
    if (s.type === 'LocalStatement' && s.init?.length === 1) {
      const init = s.init[0];
      if (init.type === 'IndexExpression' && isSimpleId(init.base, cParam)) {
        const key = getNumericIndex(init.index);
        if (key !== null) {
          fieldKeyLocals.set(s.variables[0].name, key);
        }
      }
    }
  }
  // Also collect from outer chunk before wrapNode (e.g. `local cj = c[1234]` inside wrapper closure)
  const scanOuterAliases = (n: any) => {
    if (!n || typeof n !== 'object') return;
    if (n.type === 'LocalStatement' && n.init?.length === 1) {
      const init = n.init[0];
      if (
        init.type === 'IndexExpression' &&
        isSimpleId(init.base, cParam) &&
        n.range &&
        n.range[0] < wrapNode.range[0]
      ) {
        const key = getNumericIndex(init.index);
        if (key !== null && !fieldKeyLocals.has(n.variables[0].name)) {
          fieldKeyLocals.set(n.variables[0].name, key);
        }
      }
    }
    if (n.type === 'WhileStatement' || n.type === 'RepeatStatement') return;
    for (const k of Object.keys(n)) {
      if (k === 'loc' || k === 'range') continue;
      const v = n[k];
      if (Array.isArray(v)) v.forEach(scanOuterAliases);
      else if (v && typeof v === 'object' && v.type) scanOuterAliases(v);
    }
  };
  scanOuterAliases(wrapNode);

  // Also detect `local cj = 1234` direct numeric literals inside wrap/inner
  const directKeyLocals = new Map<string, number>();
  for (const s of [...wrapNode.body, ...innerFn.body]) {
    if (s.type === 'LocalStatement' && s.init?.length === 1) {
      const num = getNumericIndex(s.init[0]);
      if (num !== null) directKeyLocals.set(s.variables[0].name, num);
    }
  }

  // Find the VM interpreter loop (while or repeat)
  let loop: any = null;
  for (const s of innerFn.body) {
    if (s.type === 'WhileStatement' || s.type === 'RepeatStatement') {
      if (s.body.length >= 3) {
        loop = s;
        break;
      }
    }
  }
  if (!loop) return null;

  const instAssign = loop.body[0];
  const opAssign = loop.body[1];
  // Skip optional debug/dump CallStatements between opAssign and dispatch IfStatement
  let dispatchStmt: any = null;
  for (let bi = 2; bi < loop.body.length; bi++) {
    if (loop.body[bi]?.type === 'IfStatement') {
      dispatchStmt = loop.body[bi];
      break;
    }
  }
  if (
    !instAssign ||
    instAssign.type !== 'AssignmentStatement' ||
    !opAssign ||
    opAssign.type !== 'AssignmentStatement' ||
    !dispatchStmt
  ) {
    return null;
  }
  const instVar = instAssign.variables[0].name;
  const opVar = opAssign.variables[0].name;
  const opIdxNode = opAssign.init[0]?.index;
  const opKeyNum = getNumericIndex(opIdxNode, directKeyLocals);
  let opKeyRef: number | string | null = opKeyNum;
  let opKey = opKeyNum ?? -1;
  if (opKeyRef === null && opIdxNode?.type === 'Identifier') {
    opKeyRef = opIdxNode.name;
  }
  if (opKeyRef === null) return null;

  // Refine pcVar from `inst = instrs[pc]`
  if (instAssign.init[0]?.type === 'IndexExpression') {
    pcVar = instAssign.init[0].index?.name || pcVar;
  }

  // Detect unpack name from CALL handlers (e.g. `k(l, a+1, j)`)
  const loopSrc = src.slice(loop.range[0], loop.range[1]);
  const unpMatch = /\b([A-Za-z_]\w*)\(\s*\w+\s*,\s*\w+\+1\s*,/.exec(loopSrc);
  if (unpMatch) unpackName = unpMatch[1];

  // Detect aKeyRef, bKeyRef, cKeyRef (numeric literals OR identifier aliases) by counting index keys in loopSrc
  const refCounts = new Map<string, number>();
  const refRe = new RegExp(`\\b${instVar}\\[([A-Za-z0-9_]+)\\]`, 'g');
  let km: RegExpExecArray | null;
  const opRefStr = String(opKeyRef);
  while ((km = refRe.exec(loopSrc)) !== null) {
    const raw = km[1];
    if (raw === opRefStr) continue;
    // Skip local loop/register index expressions that aren't numeric keys or known aliases
    const isNum = /^\d+$/.test(raw);
    const isAlias = !isNum && (fieldKeyLocals.has(raw) || directKeyLocals.has(raw) || raw !== pcVar);
    if (!isNum && !isAlias) continue;
    refCounts.set(raw, (refCounts.get(raw) || 0) + 1);
  }
  const toRef = (s: string | undefined): number | string => {
    if (!s) return -1;
    if (/^\d+$/.test(s)) return Number(s);
    if (directKeyLocals.has(s)) return directKeyLocals.get(s)!;
    return s;
  };
  const topRefs = Array.from(refCounts.entries())
    .sort((a, b) => b[1] - a[1])
    .map(([k]) => k);

  let aKeyRef: number | string = toRef(topRefs[0]);
  let bKeyRef: number | string = toRef(topRefs[1]);
  let cKeyRef: number | string = toRef(topRefs[2]);

  // Determine exact A, B, C keys from `R[I[A]] = ENV[K[I[B]]]` and `R[I[A]] = R[I[B]][R[I[C]]]`
  const getGlobalRe = new RegExp(
    `\\b${regVar}\\[${instVar}\\[([A-Za-z0-9_]+)\\]\\]\\s*=\\s*${envParam}\\[${constsVar}\\[${instVar}\\[([A-Za-z0-9_]+)\\]\\]\\]`
  );
  const ggm = getGlobalRe.exec(loopSrc);
  if (ggm) {
    aKeyRef = toRef(ggm[1]);
    bKeyRef = toRef(ggm[2]);
  }
  const getTblRe = new RegExp(
    `\\b${regVar}\\[${instVar}\\[([A-Za-z0-9_]+)\\]\\]\\s*=\\s*${regVar}\\[${instVar}\\[([A-Za-z0-9_]+)\\]\\]\\[${regVar}\\[${instVar}\\[([A-Za-z0-9_]+)\\]\\]\\]`
  );
  const gtm = getTblRe.exec(loopSrc);
  if (gtm) {
    aKeyRef = toRef(gtm[1]);
    bKeyRef = toRef(gtm[2]);
    cKeyRef = toRef(gtm[3]);
  }

  const aKey = typeof aKeyRef === 'number' ? aKeyRef : -1;
  const bKey = typeof bKeyRef === 'number' ? bKeyRef : -1;
  const cKey = typeof cKeyRef === 'number' ? cKeyRef : -1;

  const allowedOps = new Set<number>();
  for (let i = 0; i <= 120; i++) allowedOps.add(i);
  const rawOps = new Map<number, any[]>();
  flattenOpSwitch(dispatchStmt, opVar, allowedOps, rawOps);

  const opMap = new Map<number, OpInfo>();
  for (const [opId, stmts] of rawOps.entries()) {
    opMap.set(
      opId,
      classifyOpHandler(stmts, src, {
        reg: regVar,
        consts: constsVar,
        envVar: envParam,
        upvals: uParam,
        protos: protosVar,
        inst: instVar,
        pc: pcVar,
        top: topVar,
        instrs: instrsVar,
        wrapFnName,
        opKeyRef,
        aKeyRef,
        bKeyRef,
        cKeyRef,
        unpackName,
      })
    );
  }

  return {
    wrapStart: best.index,
    wrapEnd: best.index + best[0].length,
    cParam,
    instrKey,
    numParamsKey,
    isVarargKey,
    protosKey,
    constsKey,
    upvalsKey: null,
    maxStackKey,
    opKey,
    aKey,
    bKey,
    cKey,
    opKeyRef,
    aKeyRef,
    bKeyRef,
    cKeyRef,
    fieldKeyLocals,
    retStmtPos: retStmt.range ? retStmt.range[0] : best.index + best[0].length,
    opMap,
  };
}

// ---------- Captured Chunk Extraction via Fengari ----------

interface IB1Instr {
  op: number;
  a: number | number[];
  b: number | number[];
  c: number;
}

interface IB1Proto {
  instrs: IB1Instr[];
  consts: unknown[];
  protos: IB1Proto[];
  upvals: { kind: number; idx: number }[];
  numParams: number;
  isVararg: boolean;
  maxStack: number;
}

function readLuaValue(L: any, idx: number): unknown {
  const t = lua.lua_type(L, idx);
  if (t === lua.LUA_TSTRING) {
    const raw = lua.lua_tostring(L, idx);
    if (!raw) return '';
    return Buffer.from(raw).toString('utf8');
  }
  if (t === lua.LUA_TNUMBER) return lua.lua_tonumber(L, idx);
  if (t === lua.LUA_TBOOLEAN) return lua.lua_toboolean(L, idx);
  if (t === lua.LUA_TNIL) return null;
  return null;
}

function readNumOrNumArray(L: any, idx: number): number | number[] {
  const t = lua.lua_type(L, idx);
  if (t === lua.LUA_TNUMBER) return lua.lua_tonumber(L, idx);
  if (t === lua.LUA_TTABLE) {
    const len = lua.lua_rawlen(L, idx);
    const out: number[] = [];
    for (let i = 1; i <= len; i++) {
      lua.lua_rawgeti(L, idx, i);
      out.push(lua.lua_tonumber(L, -1));
      lua.lua_pop(L, 1);
    }
    return out;
  }
  return 0;
}

function readProtoFromLua(L: any, idx: number, meta: WrapMeta, depth = 0): IB1Proto | null {
  if (depth > 20 || lua.lua_type(L, idx) !== lua.LUA_TTABLE) return null;
  const absIdx = lua.lua_absindex(L, idx);

  // On root chunk, resolve any identifier-aliased instruction keys (`opKeyRef`/`aKeyRef`/`bKeyRef`/`cKeyRef`)
  if (depth === 0) {
    const keyOverrides = new Map<string, number>();
    lua.lua_getglobal(L, to_luastring('__IB1_KEYS'));
    if (lua.lua_type(L, -1) === lua.LUA_TTABLE) {
      const kAbs = lua.lua_absindex(L, -1);
      lua.lua_pushnil(L);
      while (lua.lua_next(L, kAbs) !== 0) {
        if (lua.lua_type(L, -2) === lua.LUA_TSTRING && lua.lua_type(L, -1) === lua.LUA_TNUMBER) {
          const name = Buffer.from(lua.lua_tostring(L, -2) || []).toString('utf8');
          keyOverrides.set(name, Number(lua.lua_tonumber(L, -1)));
        }
        lua.lua_pop(L, 1);
      }
    }
    lua.lua_pop(L, 1);

    const resolveKeyRef = (ref: number | string, fallback: number): number => {
      if (typeof ref === 'number' && ref >= 0) return ref;
      if (typeof ref === 'string') {
        if (keyOverrides.has(ref)) return keyOverrides.get(ref)!;
        const chunkField = meta.fieldKeyLocals.get(ref);
        if (chunkField !== undefined) {
          lua.lua_rawgeti(L, absIdx, chunkField);
          const v = lua.lua_type(L, -1) === lua.LUA_TNUMBER ? Number(lua.lua_tonumber(L, -1)) : fallback;
          lua.lua_pop(L, 1);
          return v;
        }
      }
      return fallback;
    };
    meta.opKey = resolveKeyRef(meta.opKeyRef, meta.opKey);
    meta.aKey = resolveKeyRef(meta.aKeyRef, meta.aKey);
    meta.bKey = resolveKeyRef(meta.bKeyRef, meta.bKey);
    meta.cKey = resolveKeyRef(meta.cKeyRef, meta.cKey);
  }

  // Detect upvalsKey on root (the only remaining table key besides instrs, consts, protos)
  if (meta.upvalsKey === null) {
    const known = new Set([meta.instrKey, meta.protosKey, meta.constsKey, meta.numParamsKey, meta.isVarargKey]);
    if (meta.maxStackKey !== null) known.add(meta.maxStackKey);
    lua.lua_pushnil(L);
    while (lua.lua_next(L, absIdx) !== 0) {
      if (lua.lua_type(L, -2) === lua.LUA_TNUMBER && lua.lua_type(L, -1) === lua.LUA_TTABLE) {
        const k = lua.lua_tonumber(L, -2);
        if (!known.has(k)) meta.upvalsKey = k;
      }
      lua.lua_pop(L, 1);
    }
  }

  // numParams & isVararg & maxStack
  lua.lua_rawgeti(L, absIdx, meta.numParamsKey);
  const numParams = Number(lua.lua_tonumber(L, -1) || 0);
  lua.lua_pop(L, 1);

  lua.lua_rawgeti(L, absIdx, meta.isVarargKey);
  const isVararg = Boolean(lua.lua_toboolean(L, -1));
  lua.lua_pop(L, 1);

  let maxStack = 0;
  if (meta.maxStackKey !== null) {
    lua.lua_rawgeti(L, absIdx, meta.maxStackKey);
    maxStack = Number(lua.lua_tonumber(L, -1) || 0);
    lua.lua_pop(L, 1);
  }

  // constants (0-indexed)
  const consts: unknown[] = [];
  lua.lua_rawgeti(L, absIdx, meta.constsKey);
  if (lua.lua_type(L, -1) === lua.LUA_TTABLE) {
    const cAbs = lua.lua_absindex(L, -1);
    lua.lua_pushnil(L);
    while (lua.lua_next(L, cAbs) !== 0) {
      if (lua.lua_type(L, -2) === lua.LUA_TNUMBER) {
        const ci = Math.floor(lua.lua_tonumber(L, -2));
        if (ci >= 0 && ci < 200000) consts[ci] = readLuaValue(L, -1);
      }
      lua.lua_pop(L, 1);
    }
  }
  lua.lua_pop(L, 1);

  // instructions (1-indexed)
  const instrs: IB1Instr[] = [];
  lua.lua_rawgeti(L, absIdx, meta.instrKey);
  if (lua.lua_type(L, -1) === lua.LUA_TTABLE) {
    const iAbs = lua.lua_absindex(L, -1);
    const len = lua.lua_rawlen(L, iAbs);
    for (let i = 1; i <= len; i++) {
      lua.lua_rawgeti(L, iAbs, i);
      if (lua.lua_type(L, -1) === lua.LUA_TTABLE) {
        const insAbs = lua.lua_absindex(L, -1);
        lua.lua_rawgeti(L, insAbs, meta.opKey);
        const op = Number(lua.lua_tonumber(L, -1) || 0);
        lua.lua_pop(L, 1);

        lua.lua_rawgeti(L, insAbs, meta.aKey);
        const a = readNumOrNumArray(L, -1);
        lua.lua_pop(L, 1);

        lua.lua_rawgeti(L, insAbs, meta.bKey);
        const b = readNumOrNumArray(L, -1);
        lua.lua_pop(L, 1);

        lua.lua_rawgeti(L, insAbs, meta.cKey);
        const c = Number(lua.lua_tonumber(L, -1) || 0);
        lua.lua_pop(L, 1);

        instrs.push({ op, a, b, c });
      }
      lua.lua_pop(L, 1);
    }
  }
  lua.lua_pop(L, 1);

  // child protos (0-indexed)
  const protos: IB1Proto[] = [];
  lua.lua_rawgeti(L, absIdx, meta.protosKey);
  if (lua.lua_type(L, -1) === lua.LUA_TTABLE) {
    const pAbs = lua.lua_absindex(L, -1);
    const pKeys: number[] = [];
    lua.lua_pushnil(L);
    while (lua.lua_next(L, pAbs) !== 0) {
      if (lua.lua_type(L, -2) === lua.LUA_TNUMBER) {
        pKeys.push(Math.floor(lua.lua_tonumber(L, -2)));
      }
      lua.lua_pop(L, 1);
    }
    pKeys.sort((a, b) => a - b);
    for (const pk of pKeys) {
      lua.lua_rawgeti(L, pAbs, pk);
      const child = readProtoFromLua(L, -1, meta, depth + 1);
      if (child) protos[pk] = child;
      lua.lua_pop(L, 1);
    }
  }
  lua.lua_pop(L, 1);

  // upvalues (1-indexed table of {kind, idx})
  const upvals: { kind: number; idx: number }[] = [];
  if (meta.upvalsKey !== null) {
    lua.lua_rawgeti(L, absIdx, meta.upvalsKey);
    if (lua.lua_type(L, -1) === lua.LUA_TTABLE) {
      const uAbs = lua.lua_absindex(L, -1);
      const uLen = lua.lua_rawlen(L, uAbs);
      for (let i = 1; i <= uLen; i++) {
        lua.lua_rawgeti(L, uAbs, i);
        if (lua.lua_type(L, -1) === lua.LUA_TTABLE) {
          lua.lua_rawgeti(L, -1, 1);
          const kind = Number(lua.lua_tonumber(L, -1) || 0);
          lua.lua_pop(L, 1);
          lua.lua_rawgeti(L, -1, 2);
          const idxVal = Number(lua.lua_tonumber(L, -1) || 0);
          lua.lua_pop(L, 1);
          upvals.push({ kind, idx: idxVal });
        }
        lua.lua_pop(L, 1);
      }
    }
    lua.lua_pop(L, 1);
  }

  return { instrs, consts, protos, upvals, numParams, isVararg, maxStack };
}

function countProtosAndInstrs(p: IB1Proto): { protos: number; instrs: number } {
  let protos = 1;
  let instrs = p.instrs.length;
  for (const ch of p.protos) {
    if (!ch) continue;
    const sub = countProtosAndInstrs(ch);
    protos += sub.protos;
    instrs += sub.instrs;
  }
  return { protos, instrs };
}

function collectAllConsts(p: IB1Proto, out: Set<string>, urls: Set<string>) {
  for (const c of p.consts) {
    if (typeof c === 'string' && c.length >= 1) {
      out.add(c);
      const ms = c.match(/https?:\/\/[^\s"'`<>)]+/gi);
      if (ms) ms.forEach((u) => urls.add(u));
    }
  }
  for (const ch of p.protos) {
    if (ch) collectAllConsts(ch, out, urls);
  }
}

// ---------- Structured Lua 5.1 Bytecode Decompiler ----------

function formatLuaLiteral(v: unknown): string {
  if (v === null || v === undefined) return 'nil';
  if (typeof v === 'boolean') return v ? 'true' : 'false';
  if (typeof v === 'number') {
    if (Number.isNaN(v)) return '0/0';
    if (!Number.isFinite(v)) return v > 0 ? 'math.huge' : '-math.huge';
    return String(v);
  }
  if (typeof v === 'string') {
    let out = '"';
    for (let i = 0; i < v.length; i++) {
      const ch = v.charCodeAt(i);
      if (ch === 34) out += '\\"';
      else if (ch === 92) out += '\\\\';
      else if (ch === 10) out += '\\n';
      else if (ch === 13) out += '\\r';
      else if (ch === 9) out += '\\t';
      else if (ch < 32 || ch > 126) out += `\\${ch}`;
      else out += v[i];
    }
    return out + '"';
  }
  return 'nil';
}

function isIdent(s: string): boolean {
  return /^[A-Za-z_][A-Za-z0-9_]*$/.test(s) && !LUA_KEYWORDS.has(s);
}

const LUA_KEYWORDS = new Set([
  'and', 'break', 'do', 'else', 'elseif', 'end', 'false', 'for', 'function',
  'if', 'in', 'local', 'nil', 'not', 'or', 'repeat', 'return', 'then',
  'true', 'until', 'while', 'goto',
]);

function indexExpr(base: string, key: unknown, keyExpr: string): string {
  if (typeof key === 'string' && isIdent(key)) {
    return `${base}.${key}`;
  }
  return `${base}[${keyExpr}]`;
}

function liftProto(
  proto: IB1Proto,
  meta: WrapMeta,
  upvalNames: string[],
  depth: number,
  isRoot: boolean,
  collectedUrls: Set<string>,
  collectedStrings: Set<string>
): string[] {
  const instrs = proto.instrs;
  const consts = proto.consts;
  const opMap = meta.opMap;
  const n = instrs.length;

  const regName = (r: number) => {
    if (!isRoot && r < proto.numParams) return `p${r + 1}`;
    return `v${r}`;
  };

  // Pre-scan jump targets and pair FORPREP -> FORLOOP for clean `for` blocks
  const jumpTargets = new Set<number>();
  const backJumps = new Map<number, number>(); // targetPC -> sourcePC
  const forPairs = new Map<number, { endPc: number; loopVarReg: number }>(); // bodyStartPc -> loop info
  const instrRefs = new Set<number>(); // registers holding instruction table references (from GETINST)
  for (let i = 0; i < n; i++) {
    const ins = instrs[i];
    const op = opMap.get(ins.op)?.kind || 'UNKNOWN';
    if (op === 'JMP' || op === 'JUMPIF' || op === 'JUMPIFNOT') {
      const target = Number(ins.b);
      if (target >= 1 && target <= n + 1) {
        jumpTargets.add(target);
        if (target <= i + 1) backJumps.set(target, i + 1);
      }
    } else if (op === 'FORPREP') {
      const loopPc = Number(ins.b) + 1;
      const loopIns = instrs[loopPc - 1];
      if (loopIns && (loopPc > i + 1) && loopPc <= n) {
        const lKind = opMap.get(loopIns.op)?.kind;
        if (lKind === 'FORLOOP_POS' || lKind === 'FORLOOP_GEN') {
          forPairs.set(i + 2, { endPc: loopPc, loopVarReg: loopIns.c });
        }
      }
    }
  }

  // Track simple register expression values (for clean folding: game:GetService("Players"), string.char, etc.)
  const regs = new Map<number, { expr: string; rawVal?: unknown; isMethod?: { obj: string; method: string }; isGlobal?: boolean }>();
  const localsDeclared = new Set<string>();
  const tblInitPos = new Map<number, { lineIdx: number; varName: string; items: { k?: string; v: string; isArray: boolean }[] }>();

  // Detect simple XOR byte-array constant tables when passed to a decoder function
  const byteArrays = new Map<number, number[]>();

  for (let r = 0; r < proto.numParams; r++) {
    const pName = `p${r + 1}`;
    localsDeclared.add(pName);
    regs.set(r, { expr: pName });
  }

  const lines: string[] = [];
  const indentUnit = '    ';
  const blockStack: { kind: 'if' | 'else' | 'while' | 'for' | 'repeat'; endPc: number; baseDepth: number; cond?: string }[] = [];

  const curIndent = () => indentUnit.repeat(depth + blockStack.length);

  const emit = (line: string) => {
    lines.push(curIndent() + line);
  };

  const getReg = (r: number): string => regs.get(r)?.expr ?? regName(r);
  const getConstVal = (ci: number): unknown => consts[ci];
  const getConstExpr = (ci: number): string => formatLuaLiteral(consts[ci]);

  const isSimpleAtomic = (expr: string): boolean =>
    /^(?:[A-Za-z_][\w.]*|"(?:\\.|[^"\\])*"|-?\d+(?:\.\d+)?|true|false|nil)$/.test(expr);

  const wrapIfNeeded = (expr: string): string => (isSimpleAtomic(expr) ? expr : `(${expr})`);

  const assignReg = (r: number, expr: string, metaInfo?: { rawVal?: unknown; isGlobal?: boolean; isMethod?: { obj: string; method: string } }) => {
    const name = regName(r);
    // Keep pure expressions inlineable (single-step chain propagation)
    const isCheap =
      expr === 'nil' ||
      expr === 'true' ||
      expr === 'false' ||
      /^-?\d+(?:\.\d+)?$/.test(expr) ||
      /^"(?:\\.|[^"\\])*"$/.test(expr) ||
      /^[A-Za-z_][A-Za-z0-9_.]*$/.test(expr) ||
      /^[A-Za-z_][A-Za-z0-9_.]*\[[^\]]+\]$/.test(expr);

    if (isCheap && !localsDeclared.has(name) && !jumpTargets.has(0)) {
      regs.set(r, { expr, ...metaInfo });
      return;
    }

    if (!localsDeclared.has(name)) {
      localsDeclared.add(name);
      emit(`local ${name} = ${expr}`);
    } else {
      emit(`${name} = ${expr}`);
    }
    regs.set(r, { expr: name, ...metaInfo });
  };

  // Detect XOR key & helper if root chunk uses IronBrew1's `bit/bit32.bxor` byte-array obfuscation
  let xorKey: number | null = null;
  for (let i = 0; i < Math.min(n, 4); i++) {
    const ins = instrs[i];
    if (opMap.get(ins.op)?.kind === 'LOADK' && typeof consts[Number(ins.b)] === 'number') {
      const kv = Number(consts[Number(ins.b)]);
      if (kv >= 1 && kv <= 255) {
        // Check if consts contain `bxor` and `char`
        const hasBxor = consts.includes('bxor');
        const hasChar = consts.includes('char');
        if (hasBxor && hasChar) {
          xorKey = kv;
          break;
        }
      }
    }
  }

  const tryDecodeXorTable = (nums: number[]): string | null => {
    if (xorKey === null || nums.length < 3) return null;
    if (nums.some((x) => !Number.isInteger(x) || x < 0 || x > 255)) return null;
    let decoded = '';
    for (const b of nums) {
      const ch = b ^ xorKey;
      if (ch < 9 || (ch > 13 && ch < 32) || ch > 126) return null;
      decoded += String.fromCharCode(ch);
    }
    return decoded;
  };

  const pendingClose = (pc1: number) => {
    while (blockStack.length > 0 && pc1 >= blockStack[blockStack.length - 1].endPc) {
      const top = blockStack.pop()!;
      if (top.kind === 'repeat') {
        emit(`until ${top.cond || 'true'}`);
      } else {
        emit('end');
      }
    }
  };

  // Lookahead helper: skip IronBrew1's internal `bit or bit32` / `v1 and v1.bxor` patterns cleanly
  for (let i = 0; i < n; i++) {
    const pc = i + 1;
    pendingClose(pc);

    // Emit while header if this pc is the target of a back-jump
    const backSrc = backJumps.get(pc);
    if (backSrc !== undefined && !blockStack.some((b) => b.endPc === backSrc + 1)) {
      emit('while true do');
      blockStack.push({ kind: 'while', endPc: backSrc + 1, baseDepth: depth + blockStack.length });
    }

    const ins = instrs[i];
    const info = opMap.get(ins.op) || { kind: 'UNKNOWN' as IB1OpKind };
    const A = ins.a;
    const B = ins.b;
    const C = ins.c;
    const aNum = typeof A === 'number' ? A : 0;
    const bNum = typeof B === 'number' ? B : 0;
    const cNum = typeof C === 'number' ? C : 0;

    switch (info.kind) {
      case 'MOVE': {
        const srcInfo = regs.get(bNum);
        const srcExpr = srcInfo?.expr ?? regName(bNum);
        // Copy propagation for clean source
        regs.set(aNum, { expr: srcExpr, rawVal: srcInfo?.rawVal, isGlobal: srcInfo?.isGlobal, isMethod: srcInfo?.isMethod });
        break;
      }
      case 'MOVE_BATCH': {
        if (Array.isArray(A) && Array.isArray(B)) {
          for (let j = 0; j < A.length; j++) {
            const srcInfo = regs.get(B[j]);
            regs.set(A[j], { expr: srcInfo?.expr ?? regName(B[j]), rawVal: srcInfo?.rawVal });
          }
        }
        break;
      }
      case 'LOADK': {
        const val = getConstVal(bNum);
        regs.set(aNum, { expr: formatLuaLiteral(val), rawVal: val });
        break;
      }
      case 'LOADK_BATCH': {
        if (Array.isArray(A) && Array.isArray(B)) {
          for (let j = 0; j < A.length; j++) {
            const val = getConstVal(B[j]);
            regs.set(A[j], { expr: formatLuaLiteral(val), rawVal: val });
          }
        }
        break;
      }
      case 'LOADLIT': {
        regs.set(aNum, { expr: formatLuaLiteral(info.litValue), rawVal: info.litValue });
        break;
      }
      case 'LOADNIL': {
        regs.set(aNum, { expr: 'nil', rawVal: null });
        break;
      }
      case 'LOADNIL_BATCH': {
        if (Array.isArray(A)) {
          for (const r of A) regs.set(r, { expr: 'nil', rawVal: null });
        }
        break;
      }
      case 'GETGLOBAL': {
        const name = String(getConstVal(bNum) ?? '');
        regs.set(aNum, { expr: isIdent(name) ? name : `_G[${formatLuaLiteral(name)}]`, isGlobal: true, rawVal: name });
        break;
      }
      case 'SETGLOBAL': {
        const name = String(getConstVal(bNum) ?? '');
        const lhs = isIdent(name) ? name : `_G[${formatLuaLiteral(name)}]`;
        emit(`${lhs} = ${getReg(aNum)}`);
        break;
      }
      case 'GETUPVAL': {
        const up = upvalNames[bNum] || `up${bNum}`;
        regs.set(aNum, { expr: up });
        break;
      }
      case 'SETUPVAL': {
        const up = upvalNames[bNum] || `up${bNum}`;
        emit(`${up} = ${getReg(aNum)}`);
        break;
      }
      case 'GETTABLE': {
        const base = getReg(bNum);
        const keyInfo = regs.get(cNum);
        const keyExpr = keyInfo?.expr ?? regName(cNum);
        const expr = indexExpr(wrapIfNeeded(base), keyInfo?.rawVal, keyExpr);
        regs.set(aNum, { expr });
        break;
      }
      case 'GETTABLE_K': {
        const base = getReg(bNum);
        const kv = getConstVal(cNum);
        regs.set(aNum, { expr: indexExpr(wrapIfNeeded(base), kv, formatLuaLiteral(kv)) });
        break;
      }
      case 'GETTABLE_I': {
        const base = getReg(bNum);
        regs.set(aNum, { expr: `${wrapIfNeeded(base)}[${C}]` });
        break;
      }
      case 'SETTABLE': {
        const base = getReg(aNum);
        const keyInfo = regs.get(bNum);
        const keyExpr = keyInfo?.expr ?? regName(bNum);
        const valInfo = regs.get(cNum);
        const valExpr = valInfo?.expr ?? regName(cNum);
        const tbl = tblInitPos.get(aNum);
        if (tbl && typeof keyInfo?.rawVal === 'string') {
          tbl.items.push({ k: keyInfo.rawVal, v: valExpr, isArray: false });
        } else {
          emit(`${indexExpr(base, keyInfo?.rawVal, keyExpr)} = ${valExpr}`);
        }
        break;
      }
      case 'SETTABLE_RC': {
        // Filter out VM self-modifying opcode writes (`R[instrRef][opKey] = newOp`)
        if (instrRefs.has(aNum) || regs.get(bNum)?.rawVal === meta.opKey) break;
        const base = getReg(aNum);
        const keyInfo = regs.get(bNum);
        emit(`${indexExpr(base, keyInfo?.rawVal, keyInfo?.expr ?? regName(bNum))} = ${C}`);
        break;
      }
      case 'SETTABLE_RK': {
        if (instrRefs.has(aNum) || regs.get(bNum)?.rawVal === meta.opKey) break;
        const base = getReg(aNum);
        const keyInfo = regs.get(bNum);
        emit(`${indexExpr(base, keyInfo?.rawVal, keyInfo?.expr ?? regName(bNum))} = ${getConstExpr(C)}`);
        break;
      }
      case 'SETTABLE_KR': {
        const base = getReg(aNum);
        const kv = getConstVal(bNum);
        emit(`${indexExpr(base, kv, formatLuaLiteral(kv))} = ${getReg(C)}`);
        break;
      }
      case 'SETTABLE_KK': {
        const base = getReg(aNum);
        const kv = getConstVal(bNum);
        emit(`${indexExpr(base, kv, formatLuaLiteral(kv))} = ${getConstExpr(C)}`);
        break;
      }
      case 'SETTABLE_KC': {
        const base = getReg(aNum);
        const kv = getConstVal(bNum);
        emit(`${indexExpr(base, kv, formatLuaLiteral(kv))} = ${C}`);
        break;
      }
      case 'SETTABLE_IR': {
        if (instrRefs.has(aNum) || bNum === meta.opKey) break;
        emit(`${getReg(aNum)}[${bNum}] = ${getReg(C)}`);
        break;
      }
      case 'SETTABLE_IK': {
        if (instrRefs.has(aNum) || bNum === meta.opKey) break;
        emit(`${getReg(aNum)}[${bNum}] = ${getConstExpr(C)}`);
        break;
      }
      case 'SETTABLE_IC': {
        if (instrRefs.has(aNum) || bNum === meta.opKey) break;
        emit(`${getReg(aNum)}[${bNum}] = ${C}`);
        break;
      }
      case 'NEWTABLE': {
        const name = regName(aNum);
        localsDeclared.add(name);
        const lineIdx = lines.length;
        emit(`local ${name} = {}`);
        regs.set(aNum, { expr: name });
        tblInitPos.set(aNum, { lineIdx, varName: name, items: [] });
        byteArrays.delete(aNum);
        break;
      }
      case 'SETLIST': {
        const base = getReg(aNum);
        const count = bNum;
        const offset = C * 100;
        const nums: number[] = [];
        const items: string[] = [];
        let allNums = true;
        let allLiterals = true;
        for (let k = 1; k <= count; k++) {
          const ri = regs.get(aNum + k);
          const expr = ri?.expr ?? regName(aNum + k);
          items.push(expr);
          if (typeof ri?.rawVal === 'number') nums.push(ri.rawVal);
          else allNums = false;
          if (!/^(?:-?\d+(?:\.\d+)?|"(?:\\.|[^"\\])*"|true|false|nil)$/.test(expr)) {
            allLiterals = false;
          }
        }
        if (allNums && offset === 0) {
          byteArrays.set(aNum, nums);
          const decoded = tryDecodeXorTable(nums);
          if (decoded) {
            collectedStrings.add(decoded);
            const urls = decoded.match(/https?:\/\/[^\s"'`<>)]+/gi);
            if (urls) urls.forEach((u) => collectedUrls.add(u));
          }
        }
        const tbl = tblInitPos.get(aNum);
        if (tbl && offset === 0 && allLiterals) {
          const pad = lines[tbl.lineIdx].match(/^(\s*)/)?.[1] || '';
          lines[tbl.lineIdx] = `${pad}local ${tbl.varName} = { ${items.join(', ')} }`;
        } else {
          for (let k = 0; k < items.length; k++) {
            emit(`${base}[${offset + k + 1}] = ${items[k]}`);
          }
        }
        break;
      }
      case 'SELF': {
        const obj = getReg(bNum);
        const keyInfo = regs.get(cNum);
        const method = typeof keyInfo?.rawVal === 'string' && isIdent(keyInfo.rawVal) ? keyInfo.rawVal : null;
        regs.set(aNum + 1, { expr: obj });
        if (method) {
          regs.set(aNum, { expr: `${obj}:${method}`, isMethod: { obj, method } });
        } else {
          regs.set(aNum, { expr: `${obj}[${keyInfo?.expr ?? regName(cNum)}]` });
        }
        break;
      }
      case 'SELF_K': {
        const obj = getReg(bNum);
        const kv = getConstVal(cNum);
        const method = typeof kv === 'string' && isIdent(kv) ? kv : null;
        regs.set(aNum + 1, { expr: obj });
        if (method) {
          regs.set(aNum, { expr: `${obj}:${method}`, isMethod: { obj, method } });
        } else {
          regs.set(aNum, { expr: `${obj}[${formatLuaLiteral(kv)}]` });
        }
        break;
      }
      case 'ADD': case 'SUB': case 'MUL': case 'DIV': case 'IDIV': case 'MOD': case 'POW': {
        const ops: Record<string, string> = { ADD: '+', SUB: '-', MUL: '*', DIV: '/', IDIV: '//', MOD: '%', POW: '^' };
        assignReg(aNum, `${wrapIfNeeded(getReg(bNum))} ${ops[info.kind]} ${wrapIfNeeded(getReg(C))}`);
        break;
      }
      case 'ADD_RK': case 'SUB_RK': case 'MUL_RK': case 'DIV_RK': case 'IDIV_RK': case 'MOD_RK': case 'POW_RK': {
        const ops: Record<string, string> = { ADD_RK: '+', SUB_RK: '-', MUL_RK: '*', DIV_RK: '/', IDIV_RK: '//', MOD_RK: '%', POW_RK: '^' };
        assignReg(aNum, `${wrapIfNeeded(getReg(bNum))} ${ops[info.kind]} ${getConstExpr(C)}`);
        break;
      }
      case 'ADD_KR': case 'SUB_KR': case 'MUL_KR': case 'DIV_KR': case 'IDIV_KR': case 'MOD_KR': case 'POW_KR': {
        const ops: Record<string, string> = { ADD_KR: '+', SUB_KR: '-', MUL_KR: '*', DIV_KR: '/', IDIV_KR: '//', MOD_KR: '%', POW_KR: '^' };
        assignReg(aNum, `${getConstExpr(bNum)} ${ops[info.kind]} ${wrapIfNeeded(getReg(C))}`);
        break;
      }
      case 'ADD_KK': case 'SUB_KK': case 'MUL_KK': case 'DIV_KK': case 'IDIV_KK': case 'MOD_KK': case 'POW_KK': {
        const ops: Record<string, string> = { ADD_KK: '+', SUB_KK: '-', MUL_KK: '*', DIV_KK: '/', IDIV_KK: '//', MOD_KK: '%', POW_KK: '^' };
        assignReg(aNum, `${getConstExpr(bNum)} ${ops[info.kind]} ${getConstExpr(C)}`);
        break;
      }
      case 'CONCAT': {
        assignReg(aNum, `${getReg(bNum)} .. ${getReg(C)}`);
        break;
      }
      case 'UNM':
        assignReg(aNum, `-${wrapIfNeeded(getReg(bNum))}`);
        break;
      case 'NOT':
        assignReg(aNum, `not ${wrapIfNeeded(getReg(bNum))}`);
        break;
      case 'LEN':
        assignReg(aNum, `#${wrapIfNeeded(getReg(bNum))}`);
        break;
      case 'EQ': case 'NEQ': case 'LT': case 'LE': case 'GT': case 'GE': {
        const ops: Record<string, string> = { EQ: '==', NEQ: '~=', LT: '<', LE: '<=', GT: '>', GE: '>=' };
        const condExpr = `${getReg(bNum)} ${ops[info.kind]} ${getReg(C)}`;
        regs.set(aNum, { expr: condExpr });
        break;
      }
      case 'JUMPIF':
      case 'JUMPIFNOT': {
        const target = bNum;
        if (target > pc) {
          const rawCond = getReg(aNum);
          const cond = info.kind === 'JUMPIF' ? `not (${rawCond})` : rawCond;
          // Emit clean `if cond then ... end` block when not jumping over an identical merge
          emit(`if ${cond} then`);
          blockStack.push({ kind: 'if', endPc: target, baseDepth: depth + blockStack.length });
        } else if (target <= pc) {
          const cond = info.kind === 'JUMPIF' ? getReg(aNum) : `not (${getReg(aNum)})`;
          emit(`if ${cond} then break end`);
        }
        break;
      }
      case 'JMP': {
        const target = bNum;
        const top = blockStack[blockStack.length - 1];
        if (top && top.kind === 'if' && target > top.endPc && pc === top.endPc - 1) {
          // Classic if/else split!
          blockStack.pop();
          emit('else');
          blockStack.push({ kind: 'else', endPc: target, baseDepth: top.baseDepth });
        } else if (top && top.kind === 'while' && target >= top.endPc) {
          emit('break');
        } else if (target > pc && target <= n + 1 && blockStack.length === 0) {
          // Unstructured forward skip — ignore if targeting next instruction
          if (target > pc + 1) emit(`-- jump to L${target}`);
        }
        break;
      }
      case 'CALL_0_0': {
        const fn = regs.get(aNum);
        emit(`${fn?.expr ?? regName(aNum)}()`);
        break;
      }
      case 'CALL_0_1': {
        const fn = regs.get(aNum);
        assignReg(aNum, `${fn?.expr ?? regName(aNum)}()`);
        break;
      }
      case 'CALL_1_0': {
        const fn = regs.get(aNum);
        const arg1 = getReg(aNum + 1);
        if (fn?.isMethod) {
          emit(`${fn.isMethod.obj}:${fn.isMethod.method}()`);
        } else {
          // Check XOR table decoding shortcut for pure byte arrays!
          const decoded = byteArrays.get(aNum + 1) ? tryDecodeXorTable(byteArrays.get(aNum + 1)!) : null;
          if (decoded) {
            emit(`-- decoded: ${formatLuaLiteral(decoded)}`);
          }
          emit(`${fn?.expr ?? regName(aNum)}(${arg1})`);
        }
        break;
      }
      case 'CALL_1_1': {
        const fn = regs.get(aNum);
        const arg1 = getReg(aNum + 1);
        if (fn?.isMethod) {
          assignReg(aNum, `${fn.isMethod.obj}:${fn.isMethod.method}()`);
        } else {
          const decoded = byteArrays.get(aNum + 1) ? tryDecodeXorTable(byteArrays.get(aNum + 1)!) : null;
          if (decoded) {
            regs.set(aNum, { expr: formatLuaLiteral(decoded), rawVal: decoded });
          } else {
            assignReg(aNum, `${fn?.expr ?? regName(aNum)}(${arg1})`);
          }
        }
        break;
      }
      case 'CALL_FIXED':
      case 'CALL_TOP_RET':
      case 'CALL_VAR_ARGS_0':
      case 'CALL_VAR_BOTH':
      case 'CALL_0_VAR':
      case 'CALL_N_0':
      case 'CALL_N_1':
      case 'CALL_GENERIC': {
        const fn = regs.get(aNum);
        const args: string[] = [];
        const isMethod = Boolean(fn?.isMethod);
        const argStart = isMethod ? aNum + 2 : aNum + 1;
        const argEnd =
          info.kind === 'CALL_VAR_ARGS_0' || info.kind === 'CALL_VAR_BOTH' || info.kind === 'CALL_0_VAR'
            ? aNum + 1
            : aNum + bNum - 1;
        for (let k = argStart; k <= argEnd; k++) {
          const argExpr = getReg(k);
          args.push(argExpr);
        }
        const callExpr = fn?.isMethod
          ? `${fn.isMethod.obj}:${fn.isMethod.method}(${args.join(', ')})`
          : `${fn?.expr ?? regName(aNum)}(${args.join(', ')})`;

        // Fold XOR byte-array helper calls right inline!
        if (!isMethod && args.length === 1 && byteArrays.has(aNum + 1)) {
          const decoded = tryDecodeXorTable(byteArrays.get(aNum + 1)!);
          if (decoded && info.kind !== 'CALL_VAR_ARGS_0' && info.kind !== 'CALL_N_0') {
            regs.set(aNum, { expr: formatLuaLiteral(decoded), rawVal: decoded });
            break;
          }
        }

        if (info.kind === 'CALL_N_0' || info.kind === 'CALL_VAR_ARGS_0' || (info.kind === 'CALL_FIXED' && C === 1)) {
          emit(callExpr);
        } else {
          // If next instruction is CALL_VAR_ARGS_0 using this return value, keep clean expression
          assignReg(aNum, callExpr);
        }
        break;
      }
      case 'RETURN0': {
        const lastLine = lines.length > 0 ? lines[lines.length - 1].trim() : '';
        if ((i < n - 1 || !isRoot) && !lastLine.startsWith('return')) emit('return');
        break;
      }
      case 'RETURN1': {
        emit(`return ${getReg(aNum)}`);
        break;
      }
      case 'RETURN_MULTI':
      case 'RETURN_TOP': {
        const retArgs: string[] = [];
        for (let k = aNum; k < aNum + Math.max(1, bNum - 1); k++) retArgs.push(getReg(k));
        emit(`return ${retArgs.join(', ')}`);
        break;
      }
      case 'FORPREP': {
        const init = getReg(aNum);
        const limit = getReg(aNum + 1);
        const step = getReg(aNum + 2);
        const pair = forPairs.get(pc + 1);
        const loopVarReg = pair ? pair.loopVarReg : aNum + 3;
        const loopVar = regName(loopVarReg);
        const stepPart = step === '1' ? '' : `, ${step}`;
        emit(`for ${loopVar} = ${init}, ${limit}${stepPart} do`);
        localsDeclared.add(loopVar);
        regs.set(loopVarReg, { expr: loopVar });
        const endPc = pair ? pair.endPc : bNum + 2;
        blockStack.push({ kind: 'for', endPc, baseDepth: depth + blockStack.length });
        break;
      }
      case 'FORLOOP_POS':
      case 'FORLOOP_GEN': {
        // Loop end handled by blockStack
        break;
      }
      case 'CLOSURE':
      case 'CLOSURE_NO_UP': {
        const child = proto.protos[bNum];
        if (!child) {
          assignReg(aNum, 'function(...) end');
          break;
        }
        const childUpNames = child.upvals.map((u) =>
          u.kind === 0 ? getReg(u.idx) : upvalNames[u.idx] || `up${u.idx}`
        );
        const params: string[] = [];
        for (let p = 0; p < child.numParams; p++) params.push(`p${p + 1}`);
        if (child.isVararg) params.push('...');
        const bodyLines = liftProto(
          child,
          meta,
          childUpNames,
          depth + blockStack.length + 1,
          false,
          collectedUrls,
          collectedStrings
        );
        const fnName = regName(aNum);
        const decl = localsDeclared.has(fnName) ? `${fnName} = function` : `local function ${fnName}`;
        if (!localsDeclared.has(fnName)) {
          localsDeclared.add(fnName);
          emit(`local function ${fnName}(${params.join(', ')})`);
        } else {
          emit(`${decl}(${params.join(', ')})`);
        }
        for (const bl of bodyLines) lines.push(bl);
        emit('end');
        regs.set(aNum, { expr: fnName });
        break;
      }
      case 'CLOSE':
        break;
      case 'GETINST':
        // IronBrew1 internal self-modifying instruction reference
        instrRefs.add(aNum);
        break;
      default:
        break;
    }
  }

  pendingClose(n + 2);
  return lines;
}

function cleanLiftedOutput(code: string): string {
  // Remove empty `while true do ... end` blocks caused by VM self-loop/decoy jumps
  let out = code.replace(/^[ \t]*while true do\r?\n[ \t]*end\r?\n?/gm, '');
  // Remove redundant empty `if ... then ... end` blocks
  out = out.replace(/^[ \t]*if [^\r\n]+ then\r?\n[ \t]*end\r?\n?/gm, '');
  // Remove orphan `-- jump to L...` comments
  out = out.replace(/^[ \t]*-- jump to L\d+\r?\n?/gm, '');
  // Collapse excessive blank lines
  out = out.replace(/\n{3,}/g, '\n\n').trim();
  return out;
}

// ---------- Public Entry Point ----------

export interface IronBrew1LiftOptions {
  preprocess?: (src: string, sandboxFloats?: boolean) => { code: string };
}

function normalizeBinaryLiterals(src: string): string {
  // Fast safe conversion of Luau 0b... binary literals outside strings
  if (!/0[bB][01]/.test(src)) return src;
  return src.replace(/\b0[bB]([01_]+)\b/g, (full, bits) => {
    const clean = bits.replace(/_/g, '');
    if (!/^[01]+$/.test(clean) || clean.length > 52) return full;
    return String(parseInt(clean, 2));
  });
}

export function liftIronBrew1(source: string, options?: IronBrew1LiftOptions): IronBrew1LiftResult {
  const det = detectIronBrew1(source);
  if (!det.detected) {
    return {
      success: false,
      code: '',
      constants: [],
      urls: [],
      protoCount: 0,
      instructionCount: 0,
      opcodeCount: 0,
      variant: 'unknown',
      error: 'Not an IronBrew1 script',
    };
  }

  // Preprocess Luau syntax (binary literals, inline if-else expressions, continue) if present
  let prepSource = source;
  if (options?.preprocess && (det.hasLuau || /\b0[bB][01]+|\bif\b[\s\S]{0,120}\belse\b/.test(source))) {
    try {
      prepSource = options.preprocess(source, true).code;
    } catch {
      prepSource = normalizeBinaryLiterals(source);
    }
  } else {
    prepSource = normalizeBinaryLiterals(source);
  }

  // Accelerate known IronBrew1 decompression codecs in native JS (2ms vs 10s in Fengari)
  const accel = tryAccelerateIb1Payload(prepSource);
  const workingSource = accel.code;
  const accelMeta = analyzeWrapAst(workingSource) || analyzeWrapAst(prepSource);
  if (!accelMeta) {
    return {
      success: false,
      code: '',
      constants: [],
      urls: [],
      protoCount: 0,
      instructionCount: 0,
      opcodeCount: 0,
      variant: det.variant,
      error: 'Could not locate IronBrew1 VM Wrap function AST',
    };
  }
  const meta = accelMeta;

  // Collect any identifier-based key refs to snapshot right before `return function(...)` inside Wrap
  const keyRefsToCapture = [
    accelMeta.opKeyRef,
    accelMeta.aKeyRef,
    accelMeta.bKeyRef,
    accelMeta.cKeyRef,
  ].filter((r): r is string => typeof r === 'string' && /^[A-Za-z_]\w*$/.test(r));
  const uniqueKeyRefs = Array.from(new Set(keyRefsToCapture));

  const keysCapture =
    uniqueKeyRefs.length > 0
      ? `__IB1_KEYS={${uniqueKeyRefs.map((k) => `["${k}"]=${k}`).join(',')}};`
      : '';

  const hookPos =
    uniqueKeyRefs.length > 0 && accelMeta.retStmtPos > accelMeta.wrapEnd
      ? accelMeta.retStmtPos
      : accelMeta.wrapEnd;

  const hookSnippet = ` if not __IB1_DONE then __IB1_DONE=true; __IB1_CHUNK=${accelMeta.cParam}; ${keysCapture} return function() end end; `;
  const patched =
    workingSource.slice(0, hookPos) +
    hookSnippet +
    workingSource.slice(hookPos);

  const L = lauxlib.luaL_newstate();
  lualib.luaL_openlibs(L);
  installFastBit32(L);
  installFastPackUnpack(L);
  installFastBuffer(L);
  installRealFenv(L);
  installSandboxControls(L);
  installFastLuauLibs(L);

  if (accel.predecoded && accel.predecoded.length > 0) {
    lua.lua_pushlstring(L, accel.predecoded, accel.predecoded.length);
    lua.lua_setglobal(L, to_luastring('__IB1_PREDECODED'));
  }

  const prelude = `
    bit32 = __FAST_BIT32
    buffer = __FAST_BUFFER
    string.sub = __FAST_LUAU_LIBS.sub
    string.byte = __FAST_LUAU_LIBS.byte
    string.char = __FAST_LUAU_LIBS.char
    string.unpack = __FAST_PACK.unpack
    string.pack = __FAST_PACK.pack
    string.packsize = __FAST_PACK.packsize
    select = __FAST_LUAU_LIBS.select
    tonumber = __FAST_LUAU_LIBS.tonumber
    unpack = __FAST_LUAU_LIBS.unpack
    if not table.unpack then table.unpack = __FAST_LUAU_LIBS.unpack end
    if not table.pack then table.pack = function(...) return { n = select('#', ...), ... } end end
    if not table.create then table.create = function(n) return {} end end
    if not table.move then table.move = function(a,f,e,t,a2) a2=a2 or a for i=f,e do a2[t+i-f]=a[i] end return a2 end end
    function __iter(t) if type(t) == "table" then return next, t, nil end return function() end end
    local __ib1_stub_mt
    local function __ib1_make_stub()
      return setmetatable({}, __ib1_stub_mt)
    end
    __ib1_stub_mt = {
      __index = function() return __ib1_make_stub() end,
      __call = function() return __ib1_make_stub() end,
      __newindex = function() end,
    }
    if not game then game = __ib1_make_stub() end
    if not workspace then workspace = __ib1_make_stub() end
    if not script then script = __ib1_make_stub() end
    if not task then task = __ib1_make_stub() end
    local __ib1_real_require = require
    require = function(m) if type(m) == "string" then local ok, res = pcall(__ib1_real_require, m) if ok then return res end end return __ib1_make_stub() end
    getfenv = __REAL_GETFENV
    setfenv = __REAL_SETFENV
    __USER_ENV = _G
    __IB1_DONE = false
    __IB1_CHUNK = nil
    __IB1_KEYS = nil
  `;
  if (lauxlib.luaL_dostring(L, to_luastring(prelude)) !== lua.LUA_OK) {
    return {
      success: false,
      code: '',
      constants: [],
      urls: [],
      protoCount: 0,
      instructionCount: 0,
      opcodeCount: meta.opMap.size,
      variant: det.variant,
      error: 'Failed to initialize IronBrew1 capture sandbox',
    };
  }

  const startMs = Date.now();
  const hookFn = (st: any) => {
    if (Date.now() - startMs > 12000) {
      lauxlib.luaL_error(st, to_luastring('IB1_CAPTURE_TIMEOUT'));
    }
  };
  lua.lua_sethook(L, hookFn, lua.LUA_MASKCOUNT, 50000);

  const runStatus = lauxlib.luaL_dostring(L, to_luastring(patched));
  lua.lua_sethook(L, null, 0, 0);

  lua.lua_getglobal(L, to_luastring('__IB1_DONE'));
  const captured = Boolean(lua.lua_toboolean(L, -1));
  lua.lua_pop(L, 1);

  if (!captured) {
    const errMsg =
      runStatus !== lua.LUA_OK
        ? Buffer.from(lua.lua_tostring(L, -1) || []).toString('utf8')
        : 'Wrap function was not invoked';
    return {
      success: false,
      code: '',
      constants: [],
      urls: [],
      protoCount: 0,
      instructionCount: 0,
      opcodeCount: meta.opMap.size,
      variant: det.variant,
      error: errMsg.slice(0, 200),
    };
  }

  lua.lua_getglobal(L, to_luastring('__IB1_CHUNK'));
  const rootProto = readProtoFromLua(L, -1, accelMeta, 0);
  lua.lua_pop(L, 1);

  if (!rootProto || rootProto.instrs.length === 0) {
    return {
      success: false,
      code: '',
      constants: [],
      urls: [],
      protoCount: 0,
      instructionCount: 0,
      opcodeCount: accelMeta.opMap.size,
      variant: det.variant,
      error: 'Captured IronBrew1 chunk contained no instructions',
    };
  }

  const counts = countProtosAndInstrs(rootProto);
  const constSet = new Set<string>();
  const urlSet = new Set<string>();
  collectAllConsts(rootProto, constSet, urlSet);

  const liftedLines = liftProto(rootProto, accelMeta, [], 0, true, urlSet, constSet);
  let liftedCode = cleanLiftedOutput(liftedLines.join('\n'));
  // Run one extra pass to catch outer empty blocks revealed by inner cleanup
  liftedCode = cleanLiftedOutput(liftedCode);

  return {
    success: liftedCode.length > 0,
    code: liftedCode,
    constants: Array.from(constSet),
    urls: Array.from(urlSet),
    protoCount: counts.protos,
    instructionCount: counts.instrs,
    opcodeCount: accelMeta.opMap.size,
    variant: det.variant,
  };
}
