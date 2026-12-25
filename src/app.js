const $ = (selector) => document.querySelector(selector)
const nav = $('nav')
const search = $('[type=search]')
const rows = [...nav.querySelectorAll('a')]
// A family such as PUSH1–32 has an entry for each variant and one row for all of them.
const entries = [...document.querySelectorAll('article')].map((article) => ({
  article,
  name: article.dataset.name,
  code: article.dataset.code,
  row: rows.find((row) => row.hash === '#' + article.dataset.row),
}))
let matches = entries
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

function open(entry) {
  if (entry === current) return
  const top = entry?.row.getBoundingClientRect().top
  const fromOverview = !current
  if (fromOverview) overviewScroll = scrollY
  else {
    current.article.hidden = true
    current.row.removeAttribute('aria-current')
  }
  current = entry
  filter('')
  if (!entry) return scrollTo(0, overviewScroll)
  entry.article.hidden = false
  entry.row.ariaCurrent = 'true'
  activate(entry.row)
  scrollTo(0, 0)
  // The row stays at the height where it was clicked, when the list can scroll that far.
  if (fromOverview) nav.scrollTop += entry.row.getBoundingClientRect().top - top
  entry.row.scrollIntoView({ block: 'nearest' })
}

function filter(text) {
  search.value = text
  const q = text.trim().toUpperCase()
  const code = q.replace(/^0X/, '')
  matches = entries.filter((entry) => entry.name.includes(q) || entry.code.startsWith(code))
  const hits = new Set(matches.map(({ row }) => row))
  for (const row of rows) row.toggleAttribute('data-miss', !hits.has(row))
  // Rows that come back can push the open one out of view.
  current?.row.scrollIntoView({ block: 'nearest' })
}
search.oninput = () => filter(search.value)
// Pressing the magnifier while the field is open keeps the focus, so the field does not start to close.
search.closest('label').onmousedown = (event) => {
  if (event.target !== search) event.preventDefault()
}

const linked = () => entries.find(({ name }) => '#' + name === location.hash.toUpperCase()) ?? null
const reducedMotion = matchMedia('(prefers-reduced-motion: reduce)')
function show() {
  const entry = linked()
  // Only opening from the overview and closing back to it are animated.
  if (!entry === !current || reducedMotion.matches || !document.startViewTransition) return open(entry)
  // The animation is dropped when the window is resized or another one starts.
  document.startViewTransition(() => open(linked())).ready.catch(() => {})
}
window.onhashchange = show
open(linked())

// The page fades out where it is and `open` sets the new position, so nothing else may scroll it.
// A link to "#" would go to the top first, and the Back button to the old position.
function close() {
  history.pushState(null, '', location.pathname + location.search)
  show()
}
document.onclick = (event) => {
  if (!current || event.ctrlKey || event.metaKey || event.shiftKey) return
  if (event.target.closest('a')?.getAttribute('href') !== '#') return
  event.preventDefault()
  close()
}
// Reloading or coming back from another site still restores the position.
window.onpageshow = () => {
  history.scrollRestoration = 'manual'
}
window.onpagehide = () => {
  history.scrollRestoration = 'auto'
}

// The open entry's own link does not change the hash, but still ends a search.
nav.onclick = (event) => {
  if (event.target.closest('a')?.hash === location.hash) filter('')
}

let pointer = null
let hovered = null
function hover(target) {
  const row = target?.closest('nav a')
  if (row === hovered) return
  hovered?.removeAttribute('data-hovered')
  row?.setAttribute('data-hovered', '')
  hovered = row
}
nav.onpointerover = nav.onpointermove = (event) => {
  if (event.pointerType !== 'mouse') return
  pointer = { x: event.clientX, y: event.clientY }
  hover(event.target)
}
nav.onpointerleave = nav.onpointercancel = () => {
  pointer = null
  hover()
}
// Browsers can defer :hover updates until scrolling stops.
nav.onscroll = window.onscroll = () => {
  if (pointer) hover(document.elementFromPoint(pointer.x, pointer.y))
}

document.onkeydown = (event) => {
  if (event.ctrlKey || event.metaKey || event.altKey || event.target.closest('form')) return
  if (event.key === '/') {
    event.preventDefault()
    // The field is always in view.
    search.focus({ preventScroll: true })
    search.select()
  } else if (event.key === 'Escape') {
    if (search.value) filter('')
    else if (current) close()
    search.blur()
  } else if (event.key === 'ArrowUp' || event.key === 'ArrowDown') {
    // With nothing open, the arrow keys scroll the page unless the list has the focus.
    if (!current && event.target !== search && !nav.contains(event.target)) return
    event.preventDefault()
    const shown = rows.filter((row) => !row.hasAttribute('data-miss'))
    const from = event.target === search && (search.value || !current) ? -1 : shown.indexOf(active)
    const next = shown[from + (event.key === 'ArrowUp' ? -1 : 1)]
    if (!next) return
    // While searching, the arrow keys only move through the matches, and Enter opens one.
    const opens = current && !search.value
    if (opens) location.hash = next.hash
    if (!opens || event.target !== search) next.focus()
  } else if (event.key === 'Enter' && event.target === search) {
    const q = search.value.trim().toUpperCase()
    if (!q || !matches.length) return
    const { name, row } = matches.find((entry) => entry.name === q || entry.code === q) ?? matches[0]
    location.hash = name
    row.focus()
  }
}

// The gas calculator runs the WebAssembly that `lean/` compiles from each gas formula and proves
// equal to it. Each function takes its inputs as 64-bit integers, in the order of the form's
// fields, with 1 or 0 for a fact; it traps when a value leaves [0, 2⁶³), which the form shows.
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
          output.textContent = `${run(...args)} gas`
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
