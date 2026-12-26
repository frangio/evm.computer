import assert from 'node:assert/strict'
import test from 'node:test'
import exported from '../data/instructions.json' with { type: 'json' }
import { fromInstructions, pathOf, readCatalog } from '../src/catalog.js'
import worker from '../src/worker.js'

const get = (path) => worker.fetch(new Request(`https://evm.computer${path}`))

test('redirects a code with any number of leading zeros, in either case, to its page', () => {
  const { opcodes, precompiles } = readCatalog(fromInstructions(exported))
  for (const entry of [...opcodes, ...precompiles]) {
    const path = pathOf(entry)
    const [, kind, code] = path.split('/')
    const digits = code.replace(/^0+(?=.)/, '')
    for (const variant of [digits, `0${code}`, digits.padStart(40, '0'), code.toLowerCase(), digits.toLowerCase()]) {
      if (variant === code) continue
      const response = get(`/${kind}/${variant}?a=b`)
      assert.equal(response.status, 302)
      assert.equal(response.headers.get('location'), `https://evm.computer${path}?a=b`)
    }
  }
})

test('does not redirect a path that is already canonical or is not a code', () => {
  for (const path of ['/instruction/0C', '/precompile/FFF', '/instruction/', '/instruction/00XY', '/other/001']) {
    assert.equal(get(path).status, 404, path)
  }
})
