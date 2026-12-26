// The wordmark is kerned by hand: the space after each letter, in em.
const kerning = {
  evm: [-0.08, -0.01],
  computer: [-0.065, 0.015, 0.025, -0.025, -0.06, -0.075, -0.065],
}
export const kerned = (word) => [...word].map((letter, i) => ({ letter, space: kerning[word][i] ?? 0 }))
