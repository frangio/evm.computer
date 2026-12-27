import sharp from 'sharp'
import svg from '../favicon.svg?raw'

// Tabs show the icon at 16 pixels, which take 32 on a high density display.
const sizes = [16, 32]

// The underscore's sides are sharp only on whole pixels, so move each to the nearest one at this size.
function snapUnderscore(size) {
  const snap = (x) => (Math.round((x * size) / 16) * 16) / size
  const underscore = /(id="underscore" x=")([\d.]+)(".* width=")([\d.]+)/
  if (!underscore.test(svg)) throw new Error('favicon.svg has no underscore')
  return svg.replace(underscore, (_, start, x, middle, width) => {
    const left = snap(+x)
    return start + left + middle + (snap(+x + +width) - left)
  })
}

const render = (size) =>
  sharp(Buffer.from(snapUnderscore(size).replace('<svg', `<svg width="${size}" height="${size}"`)))
    .png()
    .toBuffer()

// An ICO file is a 6 byte header, a 16 byte entry for each image, and the images.
export async function GET() {
  const images = await Promise.all(sizes.map(render))
  const header = Buffer.alloc(6 + 16 * sizes.length)
  header.writeUInt16LE(1, 2)
  header.writeUInt16LE(sizes.length, 4)
  let offset = header.length
  images.forEach((image, i) => {
    const entry = 6 + 16 * i
    header.writeUInt8(sizes[i], entry)
    header.writeUInt8(sizes[i], entry + 1)
    header.writeUInt16LE(1, entry + 4)
    header.writeUInt16LE(32, entry + 6)
    header.writeUInt32LE(image.length, entry + 8)
    header.writeUInt32LE(offset, entry + 12)
    offset += image.length
  })
  return new Response(Buffer.concat([header, ...images]), { headers: { 'content-type': 'image/x-icon' } })
}
