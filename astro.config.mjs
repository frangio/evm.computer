import { defineConfig } from 'astro/config'

export default defineConfig({
  site: 'https://evm.computer',
  // Cloudflare serves instruction/01.html at /instruction/01, and would add a slash for a directory.
  // The cards are drawn outside the main thread, so several pages at a time make use of all cores.
  build: { format: 'file', concurrency: 4 },
  // `lean/.lake` holds EthLib and Mathlib, more files than the dev server can watch.
  vite: { server: { watch: { ignored: ['**/lean/**'] } } },
})
