import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { existsSync, readFileSync, readdirSync } from 'node:fs'
import { test } from 'node:test'
import { fileURLToPath } from 'node:url'
import { add, apply, center, keys, scale, sub, transpose } from '../docs/explorer/geometry.js'
import { edgeJoint, patch, rational } from '../docs/explorer/patch.js'
import { solve } from '../docs/explorer/solver.js'

const file = (path) => fileURLToPath(new URL(path, import.meta.url))
const readJSON = (path) => JSON.parse(readFileSync(file(path), 'utf8'))
const examples = readJSON('../docs/explorer/examples.json')
const executable = file('../cpp/isohedral-polycube')
const obstructions = ['clipped-cube', 'cube-face-dent', 'square-pipe', 'unit-cavity']
const sorted = (points) => points.map(String).sort()
const numeric = (matrix) => matrix.map((row) => row.map(rational))

// Reduction is independent of the solver's column-by-column implementation.
// Two points agree modulo B exactly when adj(B) times their difference
// vanishes modulo det(B).
function checkWitness(points, result) {
  assert.equal(result.status, 'yes')
  const B = numeric(result.basis)
  const [[a, b, c], [, d, e], [, , f]] = B
  const adj = [
    [d * f, -b * f, b * e - c * d],
    [0, a * f, -a * e],
    [0, 0, a * d],
  ]
  const det = a * d * f
  const reps = result.representatives
  assert.equal(det, reps.length * points.length)
  const origin = result.centroid.map(rational)
  assert.deepEqual(
    origin,
    center(points).map((v, i) => Math.round(v * points.length) / points.length)
  )
  function place(rep, p) {
    const q = add(add(origin, apply(numeric(rep.orientation), sub(p, origin))), rep.offset.map(rational))
    assert.ok(q.every((v) => Math.abs(v - Math.round(v)) < 1e-8))
    return q.map(Math.round)
  }
  const copies = reps.map((rep) => points.map((p) => place(rep, p)))
  assert.deepEqual(sorted(copies[0]), sorted(points))
  const residues = copies.flat().map((p) => apply(adj, p).map((v) => ((v % det) + det) % det))
  assert.equal(keys(residues).size, det)
  for (const rep of reps) {
    const Q = numeric(rep.orientation)
    assert.ok(Q.flat().every(Number.isInteger))
    assert.deepEqual(
      Q.map((v) => apply(Q, v)),
      [
        [1, 0, 0],
        [0, 1, 0],
        [0, 0, 1],
      ]
    )
    assert.deepEqual(
      transpose(B).map((v) => apply(Q, v)),
      transpose(numeric(rep.lattice_action)).map((v) => apply(B, v))
    )
    assert.deepEqual(
      rep.tile_action.map((entry) => entry.representative).sort((u, v) => u - v),
      [...reps.keys()]
    )
    rep.tile_action.forEach(({ representative, shift }, i) => {
      const translation = apply(B, shift.map(rational))
      assert.deepEqual(
        sorted(copies[i].map((p) => place(rep, p))),
        sorted(copies[representative].map((p) => add(p, translation)))
      )
    })
  }
  const tiles = patch(points, result, 2)
  assert.equal(tiles.length, 8 * reps.length)
  const voxels = tiles.flatMap((t) => t.voxels)
  assert.equal(keys(voxels).size, voxels.length)
  for (const { rep, voxels } of tiles) {
    const shift = sub(voxels[0], copies[rep][0])
    assert.ok(apply(adj, shift).every((x) => x % det === 0))
    assert.deepEqual(sorted(voxels), sorted(copies[rep].map((p) => add(p, shift))))
  }
}

test('published examples match the C++ inputs', () => {
  const files = readdirSync(file('../cpp/examples/')).filter((f) => f.endsWith('.json'))
  assert.deepEqual(
    Object.keys(examples)
      .map((k) => k + '.json')
      .sort(),
    files.sort()
  )
  for (const name of files) assert.deepEqual(examples[name.slice(0, -5)], readJSON('../cpp/examples/' + name))
})

for (const [name, points] of Object.entries(examples)) {
  test(name, () => {
    const result = solve(points)
    if (obstructions.includes(name)) assert.equal(result.status, 'no')
    else checkWitness(points, result)
    if (existsSync(executable)) {
      const reference = execFileSync(executable, ['-'], { input: JSON.stringify(points), timeout: 15000 })
      assert.deepEqual(result, JSON.parse(reference))
    }
    const moved = points.map((p) => add(scale(p, -1), [-420, 11, 71])).reverse()
    if (result.status === 'yes') checkWitness(moved, solve(moved))
    else assert.equal(solve(moved).status, 'no')
  })
}

test('the edge pair fills both cuts and slides apart without collisions', () => {
  const points = examples['cube-edge-cut']
  const result = solve(points)
  const pair = edgeJoint(points, result)
  assert.deepEqual(pair.pivot, [2, 2, 0.5])
  assert.deepEqual(pair.joint, [
    [2, 2, 0],
    [2, 2, 1],
  ])
  const [base, partner] = patch(points, result, 1)
  assert.deepEqual(sorted(partner.voxels), sorted(points.map((p) => sub([4, 4, 1], p))))
  for (const [i, tile] of [base, partner].entries()) {
    assert.ok(keys(tile.voxels).has(String(pair.joint[i])))
    assert.ok(!keys(tile.voxels).has(String(pair.joint[1 - i])))
  }
  // In every row occupied by both tiles the partner lies strictly to the right.
  assert.deepEqual(pair.slide, [1, 0, 0])
  for (const [x, y, z] of base.voxels)
    for (const [u, v, w] of partner.voxels) if (y === v && z === w) assert.ok(x < u)

  const moved = points.map(([x, y, z]) => [z - 5, 8 - y, 7 + x]).reverse()
  const rotated = solve(moved)
  assert.equal(edgeJoint(moved, rotated).axis, 0)
  checkWitness(moved, rotated)
})

test('custom shapes and a box orbit generated by distinct half-turns', () => {
  for (const points of [
    [[0, 0, 0]],
    [
      [-2, 0, 0],
      [-1, 0, 0],
      [-2, 1, 0],
    ],
    [
      [0, 0, 0],
      [0, 0, 1],
      [0, 0, 2],
      [0, 0, 3],
      [0, 0, 4],
      [0, 1, 2],
      [0, 1, 3],
      [0, 1, 4],
      [0, 2, 4],
      [0, 2, 5],
      [1, 2, 5],
      [1, 3, 5],
    ],
  ])
    checkWitness(points, solve(points))
})

test('an unsuccessful grid search leaves the question open', () => {
  const points = [
    [0, 0, 0],
    [-1, 0, 0],
    [-2, 0, 0],
    [-2, 0, 1],
    [-2, 0, 2],
    [-2, -1, 1],
    [-1, -1, 0],
    [-1, 0, -1],
    [-2, -1, 2],
    [-2, -2, 1],
    [-3, -1, 2],
    [-3, -2, 2],
    [-1, 0, 2],
    [-3, -2, 1],
    [-2, -2, 2],
  ]
  assert.equal(solve(points).status, 'unknown')
})

test('invalid voxel lists cannot reach the search', () => {
  for (const points of [
    [],
    [[0, 0]],
    [[0.1, 0, 0]],
    [
      [0, 0, 0],
      [0, 0, 0],
    ],
    [
      [0, 0, 0],
      [1, 1, 0],
    ],
  ]) {
    assert.throws(() => solve(points))
  }
})
