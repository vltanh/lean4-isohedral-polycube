// Integer voxel coordinates and row-major matrices, as in the solver's JSON format.
export const axes = [0, 1, 2]
export const identity = [
  [1, 0, 0],
  [0, 1, 0],
  [0, 0, 1],
]
export const zero = [0, 0, 0]
export const scale = ([x, y, z], s) => [x * s, y * s, z * s]
export const add = (a, b) => [a[0] + b[0], a[1] + b[1], a[2] + b[2]]
export const sub = (a, b) => [a[0] - b[0], a[1] - b[1], a[2] - b[2]]
export const dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2]
export const apply = (m, p) => m.map((row) => dot(row, p))
export const transpose = (m) => axes.map((i) => m.map((row) => row[i]))
export const sides = identity.flatMap((v) => [v, scale(v, -1)])
export const keys = (cells) => new Set(cells.map(String))
export const center = (cells) => scale(cells.reduce(add, zero), 1 / cells.length)

// Column Hermite normal form. Reduce z first, then y, then x.
export function residue(B, p) {
  const q = [...p]
  for (let i = 2; i >= 0; i--) {
    const n = Math.floor(q[i] / B[i][i])
    for (let j = 0; j <= i; j++) q[j] -= n * B[j][i]
  }
  return q
}

export function bounds(cells) {
  const min = [Infinity, Infinity, Infinity],
    max = scale(min, -1)
  for (const p of cells)
    for (const i of axes) {
      min[i] = Math.min(min[i], p[i])
      max[i] = Math.max(max[i], p[i])
    }
  return { min, max, size: add(sub(max, min), [1, 1, 1]), mid: scale(add(min, max), 0.5) }
}

export const maxCubes = 256
export function problem(cells) {
  if (!Array.isArray(cells) || !cells.length) return 'Add a cube to start a prototile.'
  if (cells.length > maxCubes) return `Use up to ${maxCubes} cubes in the editor.`
  if (
    cells.some(
      (p) => !Array.isArray(p) || p.length !== 3 || p.some((x) => !Number.isInteger(x) || Math.abs(x) > 10000)
    )
  )
    return 'Enter [x, y, z] triples with integer coordinates from −10000 to 10000.'
  const unvisited = keys(cells)
  if (unvisited.size !== cells.length) return 'Remove duplicate cube coordinates.'
  const pending = [cells[0]]
  unvisited.delete(String(cells[0]))
  while (pending.length) {
    const p = pending.pop()
    for (const side of sides) {
      const q = add(p, side)
      if (unvisited.delete(String(q))) pending.push(q)
    }
  }
  return unvisited.size ? 'Join all cubes through shared faces.' : ''
}
