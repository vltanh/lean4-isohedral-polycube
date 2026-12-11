import {
  add,
  sub,
  scale,
  dot,
  center,
  apply,
  transpose,
  bounds,
  axes,
  identity,
  residue,
  zero,
} from './geometry.js'

export function rational(value) {
  const [p, q = 1] = String(value).split('/')
  return Number(p) / Number(q)
}

// Subtracting integer multiples of other period vectors preserves the
// lattice. Short periods keep a finite patch of a skew tiling compact.
function shortBasis(basis) {
  const vectors = transpose(basis)
  let changed
  do {
    changed = false
    for (const v of vectors)
      for (const w of vectors) {
        if (v === w) continue
        const u = sub(v, scale(w, Math.round(dot(v, w) / dot(w, w))))
        if (dot(u, u) < dot(v, v)) {
          v.splice(0, 3, ...u)
          changed = true
        }
      }
  } while (changed)
  return vectors
}

function nearby(delta, periods) {
  let best = delta,
    previous
  do {
    previous = best
    for (const v of periods) {
      const p = sub(best, scale(v, Math.round(dot(best, v) / dot(v, v))))
      if (dot(p, p) < dot(best, best) - 1e-8) best = p
    }
  } while (previous !== best)
  return best
}

// A cube missing an edge center interlocks with the reflected copy that
// occupies the vacancy. Its partner fills the opposite cut by involution.
export function edgeJoint(points, result) {
  if (points.length !== 26 || result?.representatives?.length !== 2) return null
  const { mid, size } = bounds(points)
  if (size.some((n) => n !== 3)) return null
  const rep = result.representatives[1]
  const inversion = identity.map((row) => scale(row, -1))
  if (String(rep.orientation) !== String(inversion)) return null
  const hole = sub(scale(mid, 27), points.reduce(add, zero))
  const axis = hole.findIndex((x, i) => x === mid[i])
  const across = axes.filter((i) => hole[i] !== mid[i])
  if (across.length !== 2) return null

  const B = result.basis.map((row) => row.map(Number))
  const sum = add(scale(result.centroid.map(rational), 2), rep.offset.map(rational)).map(Math.round)
  for (const p of points) {
    const shift = sub(add(p, hole), sum)
    if (residue(B, shift).some((x) => x !== 0)) continue
    const diff = sub(hole, p)
    if (Math.abs(diff[axis]) !== 1 || across.some((i) => diff[i] !== 0)) return null
    // The bounding boxes share only the joint column along this edge.
    const slide = scale(identity[across[0]], hole[across[0]] - mid[across[0]])
    return { shift, axis, across, slide, joint: [p, hole], pivot: center([p, hole]) }
  }
  return null
}

export function patch(points, result, repeat, pair = edgeJoint(points, result)) {
  const origin = result.centroid.map(rational)
  const basis = result.basis.map((row) => row.map(rational))
  const skew = basis.some((row, i) => row.some((x, j) => i !== j && x !== 0))
  const periods = shortBasis(basis)
  const frame = transpose(periods)
  const motif = result.representatives.map((rep, i) => {
    const Q = rep.orientation.map((row) => row.map(rational))
    const delta = rep.offset.map(rational)
    const offset = pair && i === 1 ? add(delta, pair.shift) : skew ? nearby(delta, periods) : delta
    return points.map((p) => add(add(origin, apply(Q, sub(p, origin))), offset).map(Math.round))
  })
  const tiles = []
  for (let z = 0; z < repeat; z++)
    for (let y = 0; y < repeat; y++)
      for (let x = 0; x < repeat; x++) {
        const shift = apply(frame, [x, y, z])
        motif.forEach((cells, i) => {
          const voxels = cells.map((p) => add(p, shift))
          tiles.push({ voxels, center: center(voxels), color: (2 * x + 3 * y + 2 * z + i) % 5, rep: i })
        })
      }
  return tiles
}
