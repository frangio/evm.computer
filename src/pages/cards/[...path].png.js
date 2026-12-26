import instructions from '../../../data/instructions.json'
import { card } from '../../card.js'
import { fromInstructions, overviewGroups, pathOf, readCatalog } from '../../catalog.js'

export function getStaticPaths() {
  const { opcodes, precompiles } = readCatalog(fromInstructions(instructions))
  return [
    { params: { path: 'overview' }, props: { groups: overviewGroups(opcodes) } },
    ...[...opcodes, ...precompiles].map((op) => ({ params: { path: pathOf(op).slice(1) }, props: { op } })),
  ]
}

export const GET = async ({ props }) =>
  new Response(await card(props), { headers: { 'content-type': 'image/png' } })
