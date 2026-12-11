// Finite grid searches from cpp/polycube.cpp. Only a witness or a geometric
// obstruction decides the question. Exhausting a budget gives no decision.
import {
  identity,
  zero,
  add,
  sub,
  scale,
  dot,
  apply,
  transpose,
  sides,
  keys,
  bounds,
  problem,
  residue,
} from './geometry.js'

const permutations = [
  [0, 1, 2],
  [0, 2, 1],
  [1, 0, 2],
  [1, 2, 0],
  [2, 0, 1],
  [2, 1, 0],
]
const orientations = permutations.flatMap((perm) =>
  Array.from({ length: 8 }, (_, mask) =>
    perm.map((axis, i) => scale(identity[axis], mask & (1 << i) ? -1 : 1))
  )
)
// Prefer the half-turn about z when it packs the box.
orientations.unshift(...orientations.splice(3, 1))
const compare = (a, b) => a[0] - b[0] || a[1] - b[1] || a[2] - b[2]
const product = (p) => p[0] * p[1] * p[2]
const gcd = (a, b) => (b ? gcd(b, a % b) : a)
const matrix = (m) => m.map((row) => row.map(String))

function fractions(nums, den) {
  return nums.map((n) => {
    const d = gcd(Math.abs(n), den)
    return d === den ? String(n / d) : `${n / d}/${den / d}`
  })
}

function witness(tile, basis, reps) {
  const sum = tile.cells.reduce(add, zero)
  const n = tile.cells.length
  return {
    status: 'yes',
    centroid: fractions(add(sum, scale(tile.min, n)), n),
    basis: matrix(basis),
    representatives: reps.map(({ Q, t, images }) => ({
      orientation: matrix(Q),
      offset: fractions(add(sub(apply(Q, sum), sum), scale(t, n)), n),
      lattice_action: matrix(Q),
      tile_action: images.map((representative) => ({ representative, shift: ['0', '0', '0'] })),
    })),
  }
}

function boxTiling(tile) {
  const { cells, size, occupied } = tile
  const count = product(size) / cells.length
  if (!Number.isInteger(count) || count > 48) return
  const basis = identity.map((row, i) => scale(row, size[i]))
  if (count === 1) return witness(tile, basis, [{ Q: identity, t: zero, images: [0] }])

  const transforms = orientations.filter((Q) => apply(Q, size).every((x, i) => Math.abs(x) === size[i]))
  const ops = transforms.map((Q) => {
    const t = Q.map((row, i) => (row.includes(-1) ? size[i] - 1 : 0))
    const image = cells.map((p) => String(add(apply(Q, p), t)))
    const hits = image.filter((p) => occupied.has(p)).length
    return { Q, t, label: hits && hits !== cells.length ? null : image.sort().join('|') }
  })
  const index = new Map(transforms.map((m, i) => [String(m), i]))
  const unit = index.get(String(identity))
  const multiply = transforms.map((A) =>
    transforms.map((B) => index.get(String(A.map((row) => apply(transpose(B), row)))))
  )
  const groups = [[unit]],
    seen = new Set()
  // Closure ensures the relative motion of any pair also fixes the base
  // or sends it to a disjoint image. Full volume then gives coverage.
  for (const parent of groups) {
    nextGenerator: for (const g of ops.keys()) {
      if (!ops[g].label || parent.includes(g)) continue
      const generators = [...parent, g],
        group = new Set([unit])
      for (const a of group)
        for (const b of generators) {
          const c = multiply[a][b]
          if (!ops[c].label) continue nextGenerator
          group.add(c)
        }
      const key = [...group].sort().join()
      if (seen.has(key)) continue
      seen.add(key)
      const reps = []
      for (const i of group) if (!reps.some((j) => ops[j].label === ops[i].label)) reps.push(i)
      if (reps.length === count) {
        const slot = (i) => reps.findIndex((j) => ops[j].label === ops[i].label)
        return witness(
          tile,
          basis,
          reps.map((i) => ({
            ...ops[i],
            images: reps.map((j) => slot(multiply[i][j])),
          }))
        )
      }
      groups.push([...group])
    }
  }
}

function cavity(tile) {
  const { size, cells, occupied } = tile
  if (Math.min(...size) < 3) return
  if (product(size) > 8 * cells.length) {
    for (const p of cells)
      for (const d of sides) {
        const q = add(p, d)
        if (!occupied.has(String(q)) && sides.every((v) => occupied.has(String(add(q, v))))) return 1
      }
    return
  }
  const visited = new Set(occupied)
  for (let x = 1; x < size[0] - 1; x++)
    for (let y = 1; y < size[1] - 1; y++)
      for (let z = 1; z < size[2] - 1; z++) {
        const start = [x, y, z]
        if (visited.has(String(start))) continue
        const queue = [start]
        visited.add(String(start))
        let sealed = true
        for (const p of queue)
          for (const d of sides) {
            const q = add(p, d)
            if (q.some((v, i) => v < 0 || v >= size[i])) sealed = false
            else if (!visited.has(String(q))) {
              visited.add(String(q))
              queue.push(q)
            }
          }
        if (sealed && queue.length % cells.length) return queue.length
      }
}

function tunnel({ size, cells, occupied }) {
  if (Math.min(...size) < 3 || Math.max(...size) < 4) return false
  const filled = (p) => occupied.has(String(p))
  const neighbor = (p, v) => filled(add(p, v)) || filled(sub(p, v))
  if (cells.some((p) => identity.filter((v) => neighbor(p, v)).length < 2)) return false
  for (const p of cells)
    for (const side of sides) {
      const start = add(p, side)
      if (filled(start)) continue
      for (const axis of identity) {
        if (dot(side, axis)) continue
        const walls = sides.filter((v) => !dot(v, axis))
        if (
          [0, 1, 2, 3].every((k) => {
            const q = add(start, scale(axis, k))
            return !filled(q) && walls.every((v) => filled(add(q, v)))
          })
        )
          return true
      }
    }
  return false
}

function lattice(tile, pair) {
  const n = tile.cells.length,
    index = pair ? 2 * n : n
  let budget = 1000000
  for (let a = 1; a <= index; a++)
    if (index % a === 0)
      for (let d = 1; d <= index / a; d++)
        if (index % (a * d) === 0) {
          const f = index / a / d
          for (let b = 0; b < a; b++)
            for (let c = 0; c < a; c++)
              for (let e = 0; e < d; e++) {
                if ((budget -= n) < 0) return
                const B = [
                  [a, b, c],
                  [0, d, e],
                  [0, 0, f],
                ]
                const mark = (p) => (p[2] * d + p[1]) * a + p[0]
                const used = new Set(),
                  residues = []
                for (const p of tile.cells) {
                  const q = residue(B, p)
                  if (used.has(mark(q))) break
                  used.add(mark(q))
                  residues.push(q)
                }
                if (used.size !== n) continue
                if (!pair) return witness(tile, B, [{ Q: identity, t: zero, images: [0] }])
                let i = 0
                while (used.has(i)) ++i
                const missing = [i % a, Math.floor(i / a) % d, Math.floor(i / (a * d))]
                // The reflected tile must cover this missing residue.
                for (const p of residues.sort(compare)) {
                  if ((budget -= n) < 0) return
                  const t = residue(B, add(p, missing))
                  if (residues.every((r) => !used.has(mark(residue(B, sub(t, r))))))
                    return witness(tile, B, [
                      { Q: identity, t: zero, images: [0, 1] },
                      { Q: identity.map((v) => scale(v, -1)), t, images: [1, 0] },
                    ])
                }
              }
        }
}

function forcedConflict({ cells, occupied, size }) {
  if (product(add(size, [2, 2, 2])) > 256) return false
  const placements = new Map()
  for (const Q of orientations) {
    const image = cells.map((p) => apply(Q, p)).sort(compare)
    for (const p of image) {
      const offsets = image.map((q) => sub(q, p))
      placements.set(offsets.join('|'), offsets)
    }
  }
  let budget = 100000
  function conflict() {
    let best, target
    for (let x = -1; x <= size[0]; x++)
      for (let y = -1; y <= size[1]; y++)
        for (let z = -1; z <= size[2]; z++) {
          const p = [x, y, z]
          const hit = (v) => occupied.has(String(add(p, v)))
          // An occupied face neighbor along every axis forces an aligned cube.
          if (occupied.has(String(p)) || !identity.every((v) => hit(v) || hit(scale(v, -1)))) continue
          const choices = []
          for (const offsets of placements.values()) {
            if (--budget < 0) return false
            if (!offsets.some(hit)) choices.push(offsets)
            if (best && choices.length >= best.length) break
          }
          if (!choices.length) return true
          if (!best || choices.length < best.length) {
            best = choices
            target = p
          }
        }
    if (!best) return false
    for (const offsets of best) {
      const copy = offsets.map((v) => String(add(target, v)))
      copy.forEach((p) => occupied.add(p))
      const impossible = conflict()
      copy.forEach((p) => occupied.delete(p))
      if (!impossible) return false
    }
    return true
  }
  return conflict()
}

export function solve(points) {
  const error = problem(points)
  if (error) throw Error(error)
  const { min, size } = bounds(points)
  const cells = points.map((p) => sub(p, min)).sort(compare)
  const tile = { min, size, cells, occupied: keys(cells) }
  const box = boxTiling(tile)
  if (box) return box
  const volume = cavity(tile)
  const no = (reason) => ({ status: 'no', reason })
  if (volume)
    return no(
      volume === 1
        ? 'enclosed unit cavity'
        : `enclosed cavity volume ${volume} leaves remainder ${volume % cells.length} modulo tile volume ${cells.length}`
    )
  if (tunnel(tile)) return no('unit-width tunnel forces a voxel neighbor into its wall')
  const translation = lattice(tile, false)
  if (translation) return translation
  if (forcedConflict(tile)) return no('forced voxel placements conflict')
  return lattice(tile, true) || { status: 'unknown', reason: 'grid search exhausted' }
}
