import sharp from 'sharp'
import svg from '../favicon.svg?raw'

// Tabs show the icon at 16 pixels, which take 32 on a high density display. At 16 the middle of the
// diamond would fall between two pixels and blur its tips, so it moves to the middle of one.
const images = [
  { size: 16, stylesheet: '#diamond { transform: translate(0.5px, 0) }' },
  { size: 32 },
]

// The SVG is 16 units wide, and has a pixel per unit at 72 dpi.
const render = ({ size, stylesheet }) =>
  sharp(Buffer.from(svg), { density: (72 * size) / 16, svg: { stylesheet } })
    .png()
    .toBuffer()

// An ICO file is a 6 byte header, a 16 byte entry for each image, and the images.
export async function GET() {
  const files = await Promise.all(images.map(render))
  const header = Buffer.alloc(6 + 16 * images.length)
  header.writeUInt16LE(1, 2)
  header.writeUInt16LE(images.length, 4)
  let offset = header.length
  files.forEach((file, i) => {
    const entry = 6 + 16 * i
    header.writeUInt8(images[i].size, entry)
    header.writeUInt8(images[i].size, entry + 1)
    header.writeUInt16LE(1, entry + 4)
    header.writeUInt16LE(32, entry + 6)
    header.writeUInt32LE(file.length, entry + 8)
    header.writeUInt32LE(offset, entry + 12)
    offset += file.length
  })
  return new Response(Buffer.concat([header, ...files]), { headers: { 'content-type': 'image/x-icon' } })
}
