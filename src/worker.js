// How many digits a code has in its page's path, as in `pathOf`. Importing `catalog.js` would bring in
// Ajv, which generates code, and Workers do not allow that.
const DIGITS = { instruction: 2, precompile: 3 }

// Cloudflare runs this only for a path with no file. A code with extra or missing leading zeros,
// or in lowercase, redirects to its page, so /precompile/a and /precompile/000A lead to /precompile/00A.
export default {
  fetch(request) {
    const url = new URL(request.url)
    const [, kind, code] = /^\/(instruction|precompile)\/([0-9A-Fa-f]+)$/.exec(url.pathname) ?? []
    const path = kind && `/${kind}/${code.toUpperCase().replace(/^0+/, '').padStart(DIGITS[kind], '0')}`
    if (!path || path === url.pathname) return new Response('Not found', { status: 404 })
    url.pathname = path
    return Response.redirect(url, 302)
  },
}
