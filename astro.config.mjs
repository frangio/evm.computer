import { defineConfig } from 'astro/config'

export default defineConfig({
  site: 'https://evm.computer',
  // Cloudflare serves instruction/01.html at /instruction/01, and would add a slash for a directory.
  build: { format: 'file' },
  // `lean/.lake` holds EthLib and Mathlib, more files than the dev server can watch.
  vite: { server: { watch: { ignored: ['**/lean/**'] } } },
})
