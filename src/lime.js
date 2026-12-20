/** Approximate Harmony Lime from white (0) to black (1000). */
export function lime(shade) {
  const x = shade / 1000
  // Peaks near shade 53 and vanishes at both endpoints.
  const d = x ** 2 * (1 - x) ** 36
  const l = Math.sqrt(1 - x) * (1 + 0.16 * x * (1 - 2 * x)) + 16.691 * d
  const c = Math.min(0.54 * (1 - l) - 4.16 * d, 0.222 * l)
  return `oklch(${l.toFixed(6)} ${c.toFixed(6)} 106.667)`
}
