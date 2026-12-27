const $ = (selector) => document.querySelector(selector)
const main = $('main')
const details = $('section')

// A page holds only its own entry, which is all that readers without JavaScript, such as most AI
// agents, get. The rest come from the partial that the page preloads, before anything else here runs.
// Until then, or if it does not load, the page works without this script, with links to other pages.
const response = await fetch('/partials/entries')
if (!response.ok) throw new Error(`The entries did not load: ${response.status}`)
const partial = new DOMParser().parseFromString(await response.text(), 'text/html')
// The page's own entry stays where it is, so it keeps the focus and anything typed in it, and the rest
// go before and after it, in their order.
const own = details.querySelector('article')
let after = !own
for (const article of partial.querySelectorAll('article')) {
  if (article.dataset.path === own?.dataset.path) after = true
  else if (after) details.append(article)
  else own.before(article)
}

const nav = $('nav')
const search = $('[type=search]')
const rows = [...nav.querySelectorAll('a')]
// A row such as PUSH1–16 stands for the entries of all its variants.
const entries = [...document.querySelectorAll('article')].map((article) => ({
  article,
  name: article.dataset.name,
  code: article.dataset.code,
  path: article.dataset.path,
  row: rows.find((row) => row.pathname === article.dataset.row),
}))
// The entry that Enter opens from the search field
let target = null
let current = null
let overviewScroll = 0

// Tab reaches one row, and the arrow keys move between them.
let active = rows[0]
for (const row of rows) row.tabIndex = row === active ? 0 : -1
function activate(row) {
  active.tabIndex = -1
  active = row
  active.tabIndex = 0
}
nav.addEventListener('focusin', (event) => {
  activate(event.target)
})

// At most one row is marked as the open one. Only this function sets or clears the mark.
function mark(row) {
  nav.querySelector('[aria-current]')?.removeAttribute('aria-current')
  row?.setAttribute('aria-current', 'true')
}

function open(entry) {
  mark(entry?.row)
  if (entry === current) return
  // As the title of the entry's own page
  document.title = entry ? `${entry.name} - evm.computer` : 'evm.computer'
  const top = entry?.row.getBoundingClientRect().top
  const fromOverview = !current
  if (fromOverview) overviewScroll = scrollY
  else current.article.hidden = true
  current = entry
  filter('')
  if (!entry) return scrollTo(0, overviewScroll)
  entry.article.hidden = false
  scrollTo(0, 0)
  // The row stays at the height where it was clicked, when the list can scroll that far.
  if (fromOverview) nav.scrollTop += entry.row.getBoundingClientRect().top - top
  entry.row.scrollIntoView({ block: 'nearest' })
}

function filter(text) {
  search.value = text
  const q = text.trim().toUpperCase()
  const code = q.replace(/^0X/, '')
  const matches = entries.filter((entry) => entry.name.includes(q) || entry.code.startsWith(code))
  const hits = new Set(matches.map(({ row }) => row))
  for (const row of rows) row.toggleAttribute('data-miss', !hits.has(row))
  // Without matches, Tab skips the list.
  active.tabIndex = hits.size ? 0 : -1
  target?.row.removeAttribute('data-target')
  target = q ? (matches.find((entry) => entry.name === q || entry.code === q) ?? matches[0]) : null
  target?.row.setAttribute('data-target', '')
  const entry = target ?? current
  if (!entry) return
  activate(entry.row)
  // Rows that come back can push the open one out of view.
  entry.row.scrollIntoView({ block: 'nearest' })
}
search.oninput = () => filter(search.value)
const label = search.closest('label')
// Pressing the magnifier or the cross of the open field keeps the focus, so it does not start to close.
label.onmousedown = (event) => {
  if (event.target !== search) event.preventDefault()
}
label.querySelector('button').onclick = () => {
  filter('')
  search.focus({ preventScroll: true })
}
// The keyboard of an iPhone blocks the page once the field has the focus, and comes up only if the
// focus is part of the tap, so it cannot wait for the field to open. Instead, the field starts to
// open when the finger lands.
const opening = (on) => label.toggleAttribute('data-opening', on)
label.ontouchstart = () => opening(true)
label.ontouchcancel = () => opening(false)
// The focus follows right after this and keeps the field open. A long press gives none, so it closes.
label.ontouchend = () => setTimeout(opening, 300, false)

const header = $('header')
const back = main.querySelector('a')
const linked = () => entries.find(({ path }) => path === location.pathname) ?? null
const reducedMotion = matchMedia('(prefers-reduced-motion: reduce)')
const narrow = matchMedia('(width <= 740px)')

// Snapshot only the visible outgoing view inside a fixed scroll container starting below `<header>`.
// Setting `scrollTop = scrollY` lets the browser's native `position: sticky` position `.head`,
// `.digit`, `.back`, and `.title` accurately at any scroll offset without manual coordinate hacks.
function cloneOutgoing() {
  const ghost = main.cloneNode(false)
  if (!current) {
    ghost.append(nav.cloneNode(true))
  } else {
    ghost.append(back.cloneNode(true))
    if (!narrow.matches) ghost.append(nav.cloneNode(true))
    const section = details.cloneNode(false)
    section.append(current.article.cloneNode(true))
    ghost.append(section)
  }
  ghost.setAttribute('aria-hidden', 'true')
  ghost.inert = true
  for (const el of ghost.querySelectorAll('[id]')) el.removeAttribute('id')
  const rect = main.getBoundingClientRect()
  const headerBottom = header.getBoundingClientRect().bottom
  Object.assign(ghost.style, {
    position: 'fixed',
    top: `${headerBottom}px`,
    bottom: '0',
    left: `${rect.left}px`,
    width: `${rect.width}px`,
    margin: '0',
    overflow: 'hidden',
    zIndex: '1',
    pointerEvents: 'none',
  })
  ghost.style.setProperty('--header-height', '0px')
  ghost.style.setProperty('--list-top', '0px')
  ghost.style.setProperty('--title-top', narrow.matches ? 'var(--back-size)' : '0px')
  const pageScroll = scrollY
  const navScroll = nav.scrollTop
  document.body.append(ghost)
  ghost.scrollTop = pageScroll
  const ghostNav = ghost.querySelector('nav')
  if (ghostNav) ghostNav.scrollTop = navScroll
  return ghost
}

let transition = null
async function show(event) {
  transition?.cancel()
  transition = null
  const entry = linked()
  // Only opening from the overview and going back to it are animated, unless the browser already
  // animated it, as Safari does for a swipe.
  const animated = !entry !== !current && !event?.hasUAVisualTransition
  if (!animated || reducedMotion.matches || !main.animate) return open(entry)
  // The overview fades out with the row already marked, so a pressed row keeps its color.
  if (entry) mark(entry.row)
  // Left when opening an entry, right when returning to the overview.
  const dir = entry ? -1 : 1
  const nudge = narrow.matches ? '0.75rem' : '1.25rem'
  const ghost = cloneOutgoing()
  open(entry)
  const leave = ghost.animate(
    [
      { opacity: 1, transform: 'translateX(0)' },
      { opacity: 0, transform: `translateX(calc(${dir} * ${nudge}))` },
    ],
    { duration: 90, easing: 'ease-in', fill: 'forwards' },
  )
  const arrive = main.animate(
    [
      { opacity: 0, transform: `translateX(calc(${-dir} * ${nudge}))` },
      { opacity: 1, transform: 'translateX(0)' },
    ],
    { duration: 120, delay: 25, easing: 'ease-out', fill: 'backwards' },
  )
  const cleanup = () => {
    leave.cancel()
    arrive.cancel()
    ghost.remove()
  }
  const currentTransition = { cancel: cleanup }
  transition = currentTransition
  try {
    await Promise.all([leave.finished, arrive.finished])
  } catch {
    return
  }
  ghost.remove()
  if (transition === currentTransition) transition = null
}
window.onpopstate = show
// What was scrolled or typed before this script ran stays.
const { value } = search
const top = scrollY
open(linked())
scrollTo(0, top)
if (value) filter(value)

function go(path) {
  if (path !== location.pathname) {
    history.pushState(null, '', path)
    return show()
  }
  // A link to the page that is already open still ends a search.
  filter('')
  if (!current) scrollTo(0, 0)
}
// The page has all the entries, so no link has to load another one.
document.onclick = (event) => {
  if (event.ctrlKey || event.metaKey || event.shiftKey) return
  const link = event.target.closest('a')
  if (!link) return
  event.preventDefault()
  go(link.pathname)
}
// The page fades out where it is and `open` sets the new position, so the Back button may not scroll it.
// Reloading or coming back from another site still restores the position.
window.onpageshow = () => {
  history.scrollRestoration = 'manual'
}
window.onpagehide = () => {
  history.scrollRestoration = 'auto'
}

// Links are not tinted under the mouse while something scrolls. Not every browser has `scrollend`.
// With a shorter wait, Safari still has :hover on the row from before the scroll.
let scrolling = null
nav.onscroll = window.onscroll = () => {
  main.setAttribute('data-scrolling', '')
  clearTimeout(scrolling)
  scrolling = setTimeout(() => main.removeAttribute('data-scrolling'), 100)
}

// The row before (-1) or after (1) the active one, among the matches while searching
function neighbor(step) {
  const shown = rows.filter((row) => !row.hasAttribute('data-miss'))
  return shown[shown.indexOf(active) + step]
}

document.onkeydown = (event) => {
  if (event.ctrlKey || event.metaKey || event.altKey || event.target.closest('form')) return
  if (event.key === '/') {
    event.preventDefault()
    // The field is always in view.
    search.focus({ preventScroll: true })
    search.select()
  } else if (event.key === 'Escape') {
    // Ending a search leaves the open entry in place.
    if (search.value || event.target === search) filter('')
    else if (current) go('/')
    search.blur()
  } else if (event.key === 'ArrowUp' || event.key === 'ArrowDown') {
    // With nothing open, the arrow keys scroll the page unless the list has the focus.
    if (!current && event.target !== search && !nav.contains(event.target)) return
    event.preventDefault()
    // With nothing open or searched, they enter the list at its first row.
    const enters = event.target === search && !search.value && !current
    const next = enters ? event.key === 'ArrowDown' && rows[0] : neighbor(event.key === 'ArrowUp' ? -1 : 1)
    if (!next) return
    // While searching, the arrow keys only move through the matches, and Enter opens one.
    const opens = current && !search.value
    if (opens) go(next.pathname)
    if (!opens || event.target !== search) next.focus()
  } else if (event.key === 'Tab' && search.value) {
    // While searching, Tab steps through the matches too, and leaves the list at either end.
    if (!nav.contains(event.target) && (event.target !== search || event.shiftKey)) return
    const next = neighbor(event.shiftKey ? -1 : 1)
    if (!next) return
    event.preventDefault()
    next.focus()
  } else if (event.key === 'Enter' && event.target === search) {
    if (!target) return
    go(target.path)
    search.blur()
  }
}

// The gas calculator runs the WebAssembly that `lean/` compiles from each cost and proves equal to
// it. Each function takes its inputs as 64-bit integers, in the order of the form's fields, with 1
// or 0 for a fact, and returns the execution gas, the refund and the state gas. The last two can be
// negative. It traps when any other value leaves [0, 2⁶³), which the form shows.
const LIMIT = 2n ** 63n
const wasm = document.getElementById('gas-wasm')
if (wasm) {
  const bytes = Uint8Array.from(atob(wasm.textContent.trim()), (c) => c.charCodeAt(0))
  WebAssembly.instantiate(bytes).then(({ instance }) => {
    for (const form of document.querySelectorAll('form')) {
      const run = instance.exports[form.dataset.function]
      const output = form.querySelector('output')
      const update = () => {
        const args = []
        for (const input of form.querySelectorAll('input')) {
          if (input.type === 'checkbox') {
            args.push(input.checked ? 1n : 0n)
            continue
          }
          const text = input.value.trim()
          const value = /^\d+$/.test(text) ? BigInt(text) : null
          input.ariaInvalid = String(value === null || value >= LIMIT)
          if (value === null || value >= LIMIT) {
            output.textContent = value === null ? 'Enter whole numbers' : 'Inputs must be below 2⁶³'
            return
          }
          args.push(value)
        }
        try {
          const [gas, refund, state] = run(...args)
          const parts = [`${gas} gas`]
          if ('refund' in form.dataset) parts.push(`${refund} refund`)
          if ('state' in form.dataset) parts.push(`${state} state gas${form.dataset.state === 'child' ? ' if the child succeeds' : ''}`)
          output.textContent = parts.join(', ').replaceAll('-', '−')
        } catch {
          output.textContent = 'Too large to compute'
        }
      }
      form.oninput = update
      form.onsubmit = (event) => event.preventDefault()
      update()
    }
  })
}
