const $ = (selector) => document.querySelector(selector)
const nav = $('nav')
const search = $('input')
const rows = [...nav.querySelectorAll('a')]
let matches = rows
const initial = nav.querySelector('[aria-current]')
let selected = initial

function theme(dark) {
  document.documentElement.classList.toggle('dark', dark)
  $('#theme').ariaPressed = String(dark)
}
theme(localStorage.theme === 'dark')
$('#theme').onclick = () => {
  const dark = !document.documentElement.classList.contains('dark')
  localStorage.theme = dark ? 'dark' : 'light'
  theme(dark)
}

function select(link) {
  const toggle = link.closest('.family')?.querySelector('button')
  if (toggle) toggle.ariaExpanded = 'true'
  selected.removeAttribute('aria-current')
  selected.tabIndex = -1
  $('article:not([hidden])').hidden = true
  selected = link
  link.ariaCurrent = 'true'
  link.tabIndex = 0
  document.getElementById('details-' + link.hash.slice(1)).hidden = false
  reveal(link)
}

function reveal(row) {
  const top = row.getBoundingClientRect().top - nav.getBoundingClientRect().top
  if (top < 0 || top + 2 * row.offsetHeight > nav.clientHeight) {
    nav.scrollTop += top - (nav.clientHeight - row.offsetHeight) / 2
  }
}

let pointer = null
let hovered = null
let hoveredToggle = null
function trackRow(target) {
  const toggle = target?.closest('.family button')
  if (toggle !== hoveredToggle) {
    hoveredToggle?.classList.remove('hovered')
    toggle?.classList.add('hovered')
    hoveredToggle = toggle
  }
  let row = target?.closest('nav a')
  if (toggle) {
    const group = toggle.nextElementSibling
    row = toggle.ariaExpanded === 'false' && group.contains(selected) ? selected : group.firstElementChild
  }
  if (row === hovered) return
  hovered?.classList.remove('hovered')
  row?.classList.add('hovered')
  hovered = row
}

nav.onpointerenter = nav.onpointermove = (event) => {
  if (event.pointerType !== 'mouse') return
  pointer = { x: event.clientX, y: event.clientY }
  trackRow(event.target)
}
nav.onpointerleave = nav.onpointercancel = () => {
  pointer = null
  trackRow()
}
function refreshHover() {
  // Browsers can defer :hover updates until scrolling stops.
  if (pointer) trackRow(document.elementFromPoint(pointer.x, pointer.y))
}
nav.onscroll = refreshHover

for (const toggle of nav.querySelectorAll('button')) {
  toggle.onclick = () => {
    toggle.ariaExpanded = String(toggle.ariaExpanded !== 'true')
    if (toggle.ariaExpanded === 'true') reveal(toggle)
    refreshHover()
  }
}

for (const link of rows) {
  link.onclick = (event) => {
    if (event.ctrlKey || event.metaKey || event.shiftKey || event.altKey) return
    event.preventDefault()
    if (location.hash !== link.hash) history.pushState(null, '', link.hash)
    select(link)
  }
}

function showRows(q) {
  trackRow()
  nav.classList.toggle('filtering', !!q)
  const code = q.replace(/^0X/, '')
  matches = rows.filter((link) => {
    link.hidden = !link.hash.slice(1).includes(q) && !link.firstElementChild.textContent.startsWith(code)
    return !link.hidden
  })
  $('nav p').hidden = matches.length > 0
}

function filter() {
  const q = search.value.trim().toUpperCase()
  showRows(q)
  if (!matches.length) return
  const link =
    matches.find((link) => link.hash === '#' + q || link.firstElementChild.textContent === q) ??
    (matches.includes(selected) ? selected : matches[0])
  if (link !== selected) history.replaceState(null, '', link.hash)
  select(link)
}
search.oninput = filter
function followHash() {
  search.value = ''
  showRows('')
  select(rows.find((link) => link.hash === location.hash.toUpperCase()) ?? initial)
}
window.onhashchange = followHash
document.onkeydown = (event) => {
  if (event.ctrlKey || event.metaKey || event.altKey) return
  if (event.key === '/') {
    event.preventDefault()
    search.select()
  } else if (event.key === 'Escape') {
    search.value = ''
    search.blur()
    filter()
  } else if (event.key === 'ArrowUp' || event.key === 'ArrowDown') {
    event.preventDefault()
    const next = matches[matches.indexOf(selected) + (event.key === 'ArrowUp' ? -1 : 1)]
    if (next) {
      next.click()
      if (document.activeElement !== search) next.focus({ preventScroll: true })
    }
  } else if (event.key === 'Enter' && event.target === search) {
    if (matches.length) selected.focus({ preventScroll: true })
  }
}
followHash()
