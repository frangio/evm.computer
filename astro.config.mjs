import { defineConfig } from 'astro/config'

export default defineConfig({
  // `lean/.lake` holds EthLib and Mathlib, more files than the dev server can watch.
  vite: { server: { watch: { ignored: ['**/lean/**'] } } },
})
