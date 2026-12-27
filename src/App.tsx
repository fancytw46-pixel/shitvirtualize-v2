import { useEffect, useState } from 'react';
import { Download, FolderOpen, Terminal } from 'lucide-react';
import { BotPreview } from './components/BotPreview';
import { FileBrowser } from './components/FileBrowser';
import { LiveBotControl } from './components/LiveBotControl';
import type { BotManifest } from './types';
import { formatBytes } from './types';

export default function App() {
  const [manifest, setManifest] = useState<BotManifest | null>(null);
  const [loading, setLoading] = useState(true);
  const [error, setError] = useState<string | null>(null);

  useEffect(() => {
    let cancelled = false;
    fetch('/api/bot-manifest')
      .then(async (res) => {
        if (!res.ok) throw new Error('Failed to load bot archive manifest.');
        return res.json() as Promise<BotManifest>;
      })
      .then((data) => {
        if (!cancelled) {
          setManifest(data);
          setLoading(false);
        }
      })
      .catch((err) => {
        if (!cancelled) {
          setError(err instanceof Error ? err.message : 'Unable to reach server API.');
          setLoading(false);
        }
      });

    return () => {
      cancelled = true;
    };
  }, []);

  return (
    <div className="min-h-screen bg-[#0F1117] text-[#F1F3F5]">
      <header className="border-b border-[#252A38] bg-[#161923]/80 backdrop-blur sticky top-0 z-10">
        <div className="max-w-7xl mx-auto px-4 sm:px-6 py-4 flex flex-wrap items-center justify-between gap-4">
          <div className="flex items-center gap-3 min-w-0">
            <div className="w-9 h-9 rounded-lg bg-[#5865F2]/15 border border-[#5865F2]/30 flex items-center justify-center shrink-0">
              <Terminal className="w-4 h-4 text-[#8FA2FF]" />
            </div>
            <div className="min-w-0">
              <h1 className="text-base font-semibold text-white tracking-tight truncate">
                ShitVirtualize Bot Launcher
              </h1>
              <p className="text-xs text-[#8A94A8] truncate">
                {manifest
                  ? `${manifest.fileCount} files · ${formatBytes(manifest.totalBytes)} · prefix "."`
                  : 'Discord bot runner, preview, and package explorer'}
              </p>
            </div>
          </div>

          <a
            href="/api/download-bot.zip"
            download={manifest?.archiveName || 'shitvirtualize-discord-bot.zip'}
            className="px-4 py-2 text-xs font-semibold text-white bg-[#5865F2] hover:bg-[#4752C4] rounded-lg transition-colors inline-flex items-center gap-2 whitespace-nowrap shrink-0"
          >
            <Download className="w-3.5 h-3.5" />
            Download Bot ZIP
          </a>
        </div>
      </header>

      <main className="max-w-7xl mx-auto px-4 sm:px-6 py-6 flex flex-col gap-6">
        <section className="grid grid-cols-1 xl:grid-cols-[1.35fr_0.85fr] gap-6 items-stretch">
          <LiveBotControl />
          <BotPreview />
        </section>

        <section className="flex flex-col gap-3">
          <div className="flex items-center justify-between gap-3">
            <div className="flex items-center gap-2">
              <FolderOpen className="w-4 h-4 text-[#8A94A8]" />
              <h2 className="text-sm font-semibold text-white">Bot Archive Files</h2>
            </div>
            {manifest && (
              <span className="text-xs text-[#8A94A8] font-mono tabular-nums">
                {manifest.rootFolder}/ ({manifest.fileCount})
              </span>
            )}
          </div>
          <FileBrowser
            files={manifest?.files || []}
            loading={loading}
            error={error}
          />
        </section>
      </main>
    </div>
  );
}
