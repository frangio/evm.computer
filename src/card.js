import { readFileSync } from 'node:fs'
import { create } from 'fontkit'
import sharp from 'sharp'
import { rowLabel } from './catalog.js'
import { effectOf, immediatesOf } from './effects.js'
import { gasOf } from './gas.js'
import { kerned } from './wordmark.js'

// The card that social networks show for a link: the heading of the site over an entry's name, stack
// effect and gas. It is drawn as outlines, so that the build needs no browser and no installed fonts.
// The layout is 1200 by 630, and has two pixels per unit to be sharp on a high-density screen.
export const WIDTH = 2400
export const HEIGHT = 1260
const LEFT = 72
const RIGHT = 1200 - LEFT

// The light colors of theme.css, which the SVG renderer cannot read.
const INK = '#24231f'
const MUTED = '#524e00'
const PAPER = '#fdfdfc'
const TINT = '#f4f4e7'
const RULE = '#e7e3de'

// The features and sizes match global.css.
const font = (file, scale, features) => ({ face: create(readFileSync(`public/fonts/${file}.woff2`)), scale, features })
const mono = font('CommitMono-400', 0.97, ['ss05', 'cv06'])
const bold = font('CommitMono-600', 0.97, ['ss05', 'cv06'])
const plain = { ...bold, features: [] }
const sans = font('Inter-400', 0.96, ['cv03', 'cv04'])

// Draws text from x on a baseline, and returns its outlines and where it ends. `spacing` follows each
// letter and `space` also each space, both in pixels.
function draw(text, { x, y, size, font, color = INK, spacing = 0, space = 0 }) {
  const scale = (size * font.scale) / font.face.unitsPerEm
  let svg = ''
  const { glyphs, positions } = font.face.layout(text, font.features)
  for (const [i, glyph] of glyphs.entries()) {
    if (glyph.id === 0) throw new Error(`The font has no glyph for part of "${text}"`)
    const { xAdvance, xOffset, yOffset } = positions[i]
    const transform = `translate(${x + xOffset * scale} ${y - yOffset * scale}) scale(${scale} ${-scale})`
    svg += `<path fill="${color}" transform="${transform}" d="${glyph.path.toSVG()}"/>`
    x += xAdvance * scale + spacing + (glyph.codePoints[0] === 0x20 ? space : 0)
  }
  return { svg, x }
}

function drawWord(word, x, y, size) {
  let svg = ''
  for (const { letter, space } of kerned(word)) {
    const drawn = draw(letter, { x, y, size, font: plain, spacing: space * size })
    svg += drawn.svg
    x = drawn.x
  }
  return { svg, x }
}

function heading() {
  const size = 56
  const y = 105
  const evm = drawWord('evm', LEFT, y, size)
  const start = RIGHT - drawWord('computer', 0, y, size).x
  const x = evm.x + size / 2
  const line = `<rect fill="${INK}" x="${x}" y="${y - 7}" width="${start - size / 2 - x}" height="6"/>`
  return evm.svg + line + drawWord('computer', start, y, size).svg
}

const small = { y: 559, size: 36, font: sans, color: MUTED, spacing: -0.54 }

function name({ code, name }) {
  const style = { y: 487, size: 72, spacing: -3.24, space: -10.8 }
  const byte = draw(code, { ...style, x: LEFT, font: mono, color: MUTED })
  const drawn = draw(` ${name}`, { ...style, x: byte.x, font: bold })
  const immediates = immediatesOf(name).map((immediate) => ` ${immediate}`).join('')
  return byte.svg + drawn.svg + draw(immediates, { ...style, x: drawn.x, font: mono, color: MUTED }).svg
}

function drawEffect(text, x, y, size) {
  const style = { font: mono, space: -0.15 * size }
  // Text and subscripts, in turns.
  return text
    .split(/_(\w+)/)
    .map((part, i) => {
      const drawn = draw(part, i % 2 ? { ...style, x, y: y + 0.14 * size, size: 0.75 * size } : { ...style, x, y, size })
      x = drawn.x
      return drawn.svg
    })
    .join('')
}

const kind = (op) => draw(op.callData ? 'precompile' : 'instruction', { ...small, x: LEFT, y: 399 }).svg

function gas(op) {
  const text = `${gasOf(op)} gas`
  return draw(text, { ...small, x: RIGHT - draw(text, { ...small, x: 0 }).x }).svg
}

// The index without stack effects, in four columns of these many rows. The space between groups takes
// up what the rows leave, so that all columns end on the last line of the other cards. A line marks where
// a group starts, so a column that continues one has none at its top.
const COLUMNS = [24, 23, 24, 22]
function index(groups) {
  const rows = groups.flatMap(({ digit, rows }) => rows.map((row) => ({ digit, ...row })))
  if (rows.length !== COLUMNS.reduce((a, b) => a + b)) throw new Error('The columns of the card do not fit the index')
  const style = { size: 14.25, font: mono }
  const width = 243
  const line = 16.25
  const top = 177
  // From the top of a row to its baseline.
  const rise = 13
  const strip = 18
  let svg = ''
  let start = 0
  for (const [i, count] of COLUMNS.entries()) {
    const left = LEFT + (i * (RIGHT - LEFT - width)) / (COLUMNS.length - 1)
    const parts = Object.values(Object.groupBy(rows.slice(start, start + count), ({ digit }) => `_${digit}`))
    const space = (small.y - top - (count - 1) * line) / (parts.length - 1)
    let y = top
    for (const [j, part] of parts.entries()) {
      const edge = Math.round(y - rise)
      if (j > 0 || rows[start - 1]?.digit !== part[0].digit) svg += `<rect fill="${RULE}" x="${left}" y="${edge - 2}" width="${width}" height="2"/>`
      svg += `<rect fill="${TINT}" x="${left}" y="${edge}" width="${strip}" height="${Math.round(part.length * line)}"/>`
      svg += draw(part[0].digit, { ...style, x: left + 5, y }).svg
      for (const row of part) {
        const { code, name } = rowLabel(row)
        const cost = gasOf(row.items[0])
        svg += draw(code, { ...style, x: left + 27, y, color: MUTED }).svg
        const drawn = draw(name, { ...style, x: left + 50, y })
        const immediates = immediatesOf(row.items[0].name).map((immediate) => ` ${immediate}`).join('')
        svg += drawn.svg + draw(immediates, { ...style, x: drawn.x, y, color: MUTED }).svg
        svg += draw(cost, { ...style, x: left + width - draw(cost, { ...style, x: 0, y }).x, y }).svg
        y += line
      }
      y += space
    }
    start += count
  }
  return svg
}

// The card of an entry, or of the overview with its groups instead, as a PNG.
export function card({ op, groups }) {
  const text = op ? kind(op) + name(op) + drawEffect(effectOf(op.name), LEFT, small.y, 36) + gas(op) : index(groups)
  const svg = `<svg xmlns="http://www.w3.org/2000/svg" width="${WIDTH}" height="${HEIGHT}" viewBox="0 0 1200 630"><rect width="100%" height="100%" fill="${PAPER}"/>${heading()}${text}</svg>`
  // Few colors need no more effort and no dithering, which take four times as long for the same look.
  return sharp(Buffer.from(svg)).png({ palette: true, effort: 1, dither: 0 }).toBuffer()
}
