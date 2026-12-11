import { icon } from './icons.js'
import { add, bounds, center, identity, sides, keys, problem, scale, transpose } from './geometry.js'
import { edgeJoint, patch } from './patch.js'
import { View } from './view.js'

const $ = (id) => document.getElementById(id)
const preset = $('preset'),
  solve = $('solve'),
  steps = $('steps'),
  explode = $('explode')
const stage = document.querySelector('.stage')
const mobile = matchMedia('(max-width: 760px)')
const motion = matchMedia('(prefers-reduced-motion: no-preference)')
const scene = new View($('scene'))
const editor = new View($('piece'), edit)
const undo = [],
  redo = []
let examples,
  points = [],
  currentName,
  result,
  worker,
  playing,
  spinning,
  pair,
  slideFrame,
  unit = false

function label(button, text, name) {
  button.title = text
  button.setAttribute('aria-label', text)
  icon(button.querySelector('i'), name)
}

function pressed(id, state) {
  $(id).setAttribute('aria-pressed', String(state))
}

function status(state, title, reason) {
  document.querySelector('.result').dataset.state = state
  icon($('badge'), ['yes', 'no'].includes(state) ? state : 'info')
  $('status').textContent = title
  $('reason').textContent = reason
  $('details').hidden = !result
}

function describe(r) {
  if (r.status === 'unknown')
    return [
      'Search inconclusive',
      'The grid tests found neither a tiling nor an obstruction. Other placements may still work.',
      'The browser checks a bounded set of integer lattices and box symmetries. It cannot rule out a tiling just because those tests failed.',
    ]
  if (r.status === 'no') {
    if (r.reason.startsWith('enclosed'))
      return [
        'Sealed cavity',
        'A sealed space inside the shape cannot hold a whole number of tiles.',
        'Every copy entering the cavity must fit entirely inside. The volume of the cavity must therefore be a multiple of the tile volume.',
      ]
    if (r.reason.includes('tunnel'))
      return [
        'Narrow tunnel',
        'Any copy filling the narrow tunnel would collide with its walls.',
        'A cube covering the middle of the tunnel must fit inside its square cross section. Every cube of this shape has a neighbor that would stick through a wall.',
      ]
    return [
      'Forced corner conflict',
      'Filling the gaps at the corners forces copies to overlap.',
      'An empty voxel with occupied face neighbors along every axis has a corner that forces an aligned cube. Every way to place copies at the forced corners leads to a conflict.',
    ]
  }
  const reps = r.representatives
  const dims = bounds(points).size
  const box = r.basis.every((row, i) => row.every((x, j) => +x === (i === j ? dims[i] : 0)))
  const common =
    'The copies cover every lattice residue exactly once. Translating by any integer combination of the period vectors fills space without overlaps.'
  if (reps.length === 1)
    return [
      'Translation lattice',
      box
        ? 'The shape fills its box. Sliding copies along each axis fills space.'
        : 'The same piece repeats by translation. Neighboring copies fit without turning.',
      common,
    ]
  const Q = reps[1].orientation.map((row) => row.map(Number))
  if (pair)
    return [
      'Interlocking edges',
      'Each outlined cube slides into the other piece’s cut. Select a layer to see the fit from above.',
      `Point reflection through (${pair.pivot.join(', ')}) exchanges the pieces. Translating the pair by the period vectors fills space.`,
    ]
  if (reps.length === 2 && String(Q) === String(identity.map((row) => row.map((x) => -x))))
    return [
      'Point reflection',
      'A point reflection pairs the shape with a second copy. Translating the pair fills space.',
      'Reflecting through a point exchanges the pieces and reverses each period vector. ' + common,
    ]
  const half =
    reps.length === 2 &&
    Q[0][0] + Q[1][1] + Q[2][2] === -1 &&
    Q.every((row, i) => row.every((x, j) => x === Q[j][i]))
  const size = dims.join(' × ')
  return [
    half ? 'Half-turn symmetry' : 'Box symmetries',
    half
      ? `A half-turn fits two copies into a ${size} box. The box repeats to fill space.`
      : `${reps.length} copies fill a ${size} box. The box repeats to fill space.`,
    'Symmetries of the box send the first tile to every other tile inside it. They preserve the grid of repeating boxes, so they act on the whole tiling.',
  ]
}

function changeTool(remove) {
  editor.remove = remove
  pressed('add', !remove)
  pressed('remove', remove)
  const action = matchMedia('(pointer: coarse)').matches ? 'Tap' : 'Click'
  $('tip').textContent = remove
    ? `${action} a cube to remove it. Drag to rotate.`
    : `${action} a face to add a cube. Drag to rotate.`
}
$('add').onclick = () => changeTool(false)
$('remove').onclick = () => changeTool(true)

function edit(hit) {
  if (!points.length) return replace([[0, 0, 0]])
  if (!hit) return
  if (editor.remove) {
    const next = points.filter((p) => p !== hit.p)
    if (next.length && problem(next)) {
      $('tip').textContent = 'Removing this cube would split the shape.'
      return
    }
    replace(next)
  } else {
    const next = add(hit.p, hit.normal)
    if (keys(points).has(String(next))) return
    const error = problem([...points, next])
    if (error) {
      $('tip').textContent = error
      return
    }
    replace([...points, next])
  }
}

function snapshot() {
  return { points, name: currentName }
}

function replace(next, name = 'custom') {
  undo.push(snapshot())
  if (undo.length > 100) undo.shift()
  redo.length = 0
  load(next, name)
}

function historyStep(from, to) {
  if (!from.length) return
  to.push(snapshot())
  const state = from.pop()
  load(state.points, state.name)
}

function load(next, name) {
  cancelSearch()
  result = null
  points = next
  currentName = preset.value = name
  $('undo').disabled = !undo.length
  $('redo').disabled = !redo.length
  $('clear').disabled = !points.length
  $('remove').disabled = !points.length
  $('start').hidden = !!points.length
  $('count').textContent = points.length + ' cube' + (points.length === 1 ? '' : 's')
  if (name !== 'custom' || !points.length) {
    changeTool(false)
    editor.reset()
    if (name.endsWith('-cut')) editor.yaw += Math.PI
  } else changeTool(editor.remove)
  editor.setTiles(points.length ? [{ voxels: points, center: center(points), color: 0 }] : [])
  showScene()
  solve.disabled = !points.length
  status(
    'preview',
    points.length ? 'Ready to solve' : 'Empty editor',
    points.length
      ? 'Run the solver to look for an isohedral tiling.'
      : 'Add a cube or choose an example to get started.'
  )
}

$('undo').onclick = () => historyStep(undo, redo)
$('redo').onclick = () => historyStep(redo, undo)
$('clear').onclick = () => replace([])
$('empty').onclick = $('start').onclick = () => edit()
$('resetPiece').onclick = () => editor.reset()
preset.onchange = () => {
  const name = preset.value
  replace(examples[name], name)
  if (name !== 'start') run(false)
}

function cancelSearch() {
  worker?.terminate()
  worker = null
  icon(solve.querySelector('i'), 'play')
  solve.querySelector('span').textContent = 'Run solver'
}

function failed() {
  cancelSearch()
  status('error', 'Search unavailable', 'The solver could not run. Reload the page and try again.')
}

function run(animate) {
  cancelSearch()
  result = null
  showScene()
  status('working', 'Searching for a tiling', 'Checking symmetries, lattices and local obstructions.')
  icon(solve.querySelector('i'), 'stop')
  solve.querySelector('span').textContent = 'Stop solver'
  try {
    const job = new Worker(new URL('./worker.js', import.meta.url), { type: 'module' })
    worker = job
    job.onmessage = ({ data }) => {
      if (worker !== job) return
      cancelSearch()
      result = data
      pair = edgeJoint(points, result)
      const [method, message] = describe(result)
      const title = { yes: 'Tiling found', no: 'No tiling possible', unknown: method }
      status(data.status, title[data.status], message)
      unit = !!pair
      $('repeat').value = '2'
      showScene()
      if (animate && mobile.matches) {
        const target = data.status === 'yes' ? stage : document.querySelector('.result')
        target.scrollIntoView({ block: 'start', behavior: motion.matches ? 'smooth' : 'instant' })
      }
      if (animate && motion.matches && data.status === 'yes') play()
    }
    job.onerror = () => {
      if (worker === job) failed()
    }
    job.postMessage(points)
  } catch {
    failed()
  }
}

solve.onclick = () => {
  if (!worker) run(true)
  else {
    cancelSearch()
    status('preview', 'Search stopped', 'Run the solver to try again.')
  }
}

function showJoint(tiles, layer) {
  const {
    axis,
    across: [u, v],
    pivot,
    joint,
    slide,
  } = pair
  const levels = joint.map((p) => p[axis]).sort((a, b) => a - b)
  pressed('whole', layer === null)
  for (const [i, id] of ['lower', 'upper'].entries()) {
    const level = levels[i]
    const map = document.createElement('span')
    map.className = 'slice-map'
    map.setAttribute('aria-hidden', 'true')
    for (const { voxels, rep } of tiles)
      for (const p of voxels) {
        if (p[axis] !== level) continue
        const square = document.createElement('span')
        square.style.gridColumn = 3 + p[u] - pivot[u]
        square.style.gridRow = 3 - p[v] + pivot[v]
        if (rep) square.classList.add('reflected')
        if (p[u] === pivot[u] && p[v] === pivot[v]) square.classList.add('contact')
        map.append(square)
      }
    const label = 'xyz'[axis] + ' = ' + level
    $(id).replaceChildren(map, label)
    $(id).setAttribute(
      'aria-label',
      `Layer ${label}, ${level === joint[0][axis] ? 'teal' : 'orange'} fills the cut`
    )
    $(id).onclick = () => showScene(level)
    pressed(id, layer === level)
  }
  const { mid } = bounds(points)
  const direction = Math.sign((pivot[0] - mid[0]) * (pivot[1] - mid[1])) || 1
  scene.home =
    layer === null
      ? { yaw: direction * 0.76, pitch: 0.4 }
      : { yaw: axis === 0 ? Math.PI / 2 : 0, pitch: axis === 2 ? 1.34 : 0.2 }
  for (const tile of tiles) {
    if (layer !== null) tile.voxels = tile.voxels.filter((p) => p[axis] === layer)
    tile.slide = scale(slide, tile.rep ? 1.15 : -1.15)
    tile.marked = tile.voxels.find((p) => String(p) === String(joint[tile.rep]))
  }
}
$('whole').onclick = () => showScene()

function showScene(layer = null) {
  stop()
  spin(false)
  const success = result?.status === 'yes'
  const paired = !!(success && unit && pair)
  if (success && pair) {
    $('reason').textContent = paired
      ? describe(result)[1]
      : 'Translations repeat the interlocking pieces. Choose Edge pair to inspect their shared edge.'
  }
  stage.classList.toggle('pair', paired)
  $('joint').hidden = !paired
  $('layers').hidden = paired && layer !== null
  $('unit').querySelector('span').textContent = pair ? 'Edge pair' : 'Repeat unit'
  document.querySelector('.explode span').textContent = paired ? 'Slide apart' : 'Explode'
  scene.home = null
  $('mode').hidden = !success
  $('repeat').parentElement.hidden = !success || unit
  $('preview').hidden = success
  $('playback').hidden = !success
  $('back').hidden = success || stage.classList.contains('expanded')
  $('selection').hidden = true
  $('hint').hidden = !success
  $('scene').hidden = !points.length
  $('empty').hidden = !!points.length
  for (const id of ['spin', 'picture', 'zoomIn', 'zoomOut', 'fit', 'expand']) $(id).disabled = !points.length
  pressed('tiling', !unit)
  pressed('unit', unit)
  let tiles = editor.tiles
  if (success) {
    const volume = points.length * result.representatives.length
    for (const option of $('repeat').options) {
      option.disabled = +option.value > 2 && volume * (+option.value) ** 3 > 6000
    }
    tiles = patch(points, result, unit ? 1 : +$('repeat').value, pair)
    if (paired) showJoint(tiles, layer)
  }
  scene.reset()
  scene.setTiles(tiles)
  if (!success) scene.yaw = editor.yaw
  const height = tiles.length ? scene.box.size[2] : 1
  $('cut').max = height
  $('layers').disabled = height === 1
  cutaway(false)
  if (result?.reason === 'enclosed unit cavity') {
    const occupied = keys(points)
    const hole = points
      .map((p) => add(p, [0, 0, 1]))
      .find((p) => !occupied.has(String(p)) && sides.every((d) => occupied.has(String(add(p, d)))))
    if (hole) {
      scene.pitch = 1.07
      cutaway(true, hole[2] - scene.box.min[2] + 1)
    }
  }
  explode.value = paired && layer === null ? 100 : 0
  updateSpacing()
  steps.max = Math.max(tiles.length, 1)
  steps.value = steps.max
  explode.disabled = steps.disabled = $('play').disabled = tiles.length <= 1
  updateTiles()
}

function cutaway(enabled, level) {
  const cut = $('cut')
  $('cutaway').hidden = !enabled
  pressed('layers', enabled)
  cut.value = enabled ? (level ?? cut.max - 1) : cut.max
  scene.cut = enabled ? scene.box.min[2] + Number(cut.value) - 1 : Infinity
  $('level').value = cut.value + ' / ' + cut.max
  fill(cut)
  scene.invalidate()
}
$('layers').onclick = () => {
  if ($('cutaway').hidden) {
    stop()
    steps.value = steps.max
    updateTiles()
    $('selection').click()
  }
  cutaway($('cutaway').hidden)
}
$('cut').oninput = (e) => cutaway(true, e.target.value)

$('tiling').onclick = () => {
  if (unit) {
    unit = false
    showScene()
  }
}
$('unit').onclick = () => {
  if (!unit) {
    unit = true
    showScene()
  }
}
$('repeat').onchange = () => showScene()
$('zoomIn').onclick = () => scene.magnify(1.2)
$('zoomOut').onclick = () => scene.magnify(1 / 1.2)
$('fit').onclick = () => {
  scene.reset()
  spin(false)
  $('selection').hidden = true
}
scene.onSelect = (id) => {
  $('selection').hidden = id === null || !result || result.status !== 'yes'
  if (id !== null) $('selection').querySelector('span').textContent = 'Tile ' + (id + 1)
}
$('selection').onclick = () => {
  scene.selected = null
  scene.onSelect(null)
  scene.invalidate()
}

function fill(input) {
  const percent = (100 * (input.value - input.min)) / (input.max - input.min || 1)
  input.style.setProperty('--fill', percent + '%')
}
function updateTiles() {
  scene.visible = +steps.value
  if (scene.selected !== null && scene.selected >= scene.visible) $('selection').click()
  $('progress').value = steps.value + ' / ' + steps.max
  steps.setAttribute('aria-valuetext', steps.value + ' of ' + steps.max + ' tiles')
  fill(steps)
  scene.invalidate()
}
function stop() {
  clearInterval(playing)
  playing = null
  cancelAnimationFrame(slideFrame)
  slideFrame = null
  label($('play'), 'Play assembly', 'play')
}
function slideTogether() {
  const start = performance.now()
  const distance = +explode.value || 100
  const duration = 1700 * Math.sqrt(distance / 100)
  function frame(now) {
    const t = Math.min(1, Math.max(0, (now - start) / duration))
    explode.value = distance * (1 - t * t * (3 - 2 * t))
    updateSpacing()
    if (t < 1) slideFrame = requestAnimationFrame(frame)
    else stop()
  }
  frame(start)
}
function play() {
  if (steps.disabled) return
  if (playing || slideFrame) return stop()
  cutaway(false)
  label($('play'), 'Pause assembly', 'pause')
  if (!$('joint').hidden) return slideTogether()
  if (steps.value === steps.max) {
    steps.value = 1
    updateTiles()
  }
  playing = setInterval(
    () => {
      steps.value = +steps.value + 1
      updateTiles()
      if (steps.value === steps.max) stop()
    },
    Math.max(60, Math.min(650, 4700 / steps.max))
  )
}
steps.oninput = () => {
  stop()
  cutaway(false)
  updateTiles()
}
function updateSpacing() {
  fill(explode)
  scene.explode = (+explode.value / 100) * ($('joint').hidden ? 1.45 : 1)
  scene.invalidate()
}
explode.oninput = () => {
  if (slideFrame) stop()
  updateSpacing()
}
$('play').onclick = play

function spin(on) {
  cancelAnimationFrame(spinning)
  spinning = null
  pressed('spin', on)
  if (!on) return
  let t = performance.now()
  function frame(now) {
    scene.yaw += Math.min(80, now - t) * 0.00046
    scene.invalidate()
    t = now
    spinning = requestAnimationFrame(frame)
  }
  spinning = requestAnimationFrame(frame)
}
scene.onDrag = () => spin(false)
$('spin').onclick = () => spin(!spinning)
$('expand').onclick = () => {
  const expanded = stage.classList.toggle('expanded')
  document.querySelector('header').inert = expanded
  document.querySelector('.sidebar').inert = expanded
  document.body.style.overflow = expanded ? 'hidden' : ''
  label($('expand'), expanded ? 'Exit expanded view' : 'Expand view', expanded ? 'collapse' : 'expand')
  pressed('expand', expanded)
  $('back').hidden = expanded || result?.status === 'yes'
}
$('back').onclick = () => document.querySelector('.sidebar').scrollIntoView({ block: 'start' })
document.addEventListener('keydown', (e) => {
  if (document.querySelector('dialog[open]')) return
  if (stage.classList.contains('expanded')) {
    if (e.key === 'Escape') $('expand').click()
  } else if ((e.ctrlKey || e.metaKey) && e.key.toLowerCase() === 'z') {
    e.preventDefault()
    $(e.shiftKey ? 'redo' : 'undo').click()
  }
})

function download(blob, name) {
  const link = document.createElement('a')
  link.download = name
  link.href = URL.createObjectURL(blob)
  link.click()
  setTimeout(() => URL.revokeObjectURL(link.href), 1000)
}
$('picture').onclick = () => {
  const image = document.createElement('canvas')
  image.width = scene.canvas.width
  image.height = scene.canvas.height
  const ctx = image.getContext('2d')
  ctx.fillStyle = '#11151c'
  ctx.fillRect(0, 0, image.width, image.height)
  ctx.drawImage(scene.canvas, 0, 0)
  image.toBlob((blob) => download(blob, 'polycube.png'))
}

document.querySelectorAll('[data-close]').forEach((button) => {
  button.onclick = () => button.closest('dialog').close()
})
$('guide').onclick = () => $('help').showModal()
$('coordinates').onclick = () => {
  $('json').value = JSON.stringify(points).replaceAll('],[', '],\n [')
  $('error').textContent = ''
  $('data').showModal()
}
function readCoordinates() {
  let values
  try {
    values = JSON.parse($('json').value)
  } catch {
    $('error').textContent = 'Enter a JSON list such as [[0,0,0],[1,0,0]].'
    return
  }
  const error = problem(values)
  $('error').textContent = error
  if (!error) return values
}
$('apply').onclick = () => {
  const values = readCoordinates()
  if (!values) return
  editor.reset()
  replace(values)
  $('data').close()
}
$('details').onclick = () => {
  if (!result) return
  const [method, , explanation] = describe(result)
  $('method').textContent = method
  $('explanation').textContent = explanation
  $('positive').hidden = result.status !== 'yes'
  if (result.status === 'yes') {
    const vectors = transpose(result.basis)
    $('periods').textContent = vectors.map((v) => '(' + v.join(', ') + ')').join('\n')
    const skew = vectors.some((v) => v.filter((x) => +x !== 0).length > 1)
    $('periodInfo').textContent = skew
      ? 'The view uses short combinations of these periods to keep nearby copies together.'
      : 'Move the repeat unit by any integer combination of these vectors to extend the tiling.'
    if (pair)
      $('periodInfo').textContent =
        `The view shifts copy 2 by the lattice vector (${pair.shift.join(', ')}) from its listed placement to show the interlocking edges.`
    $('placements').replaceChildren(
      ...result.representatives.map((rep, i) => {
        const row = document.createElement('pre')
        row.textContent =
          'Copy ' +
          (i + 1) +
          '   Offset (' +
          rep.offset.join(', ') +
          ')\n' +
          rep.orientation.map((v) => '[ ' + v.map((x) => x.padStart(2)).join('  ') + ' ]').join('\n')
        return row
      })
    )
  }
  $('witness').showModal()
}
function saveJson(value, name) {
  download(new Blob([JSON.stringify(value, null, 2) + '\n'], { type: 'application/json' }), name + '.json')
}
$('saveInput').onclick = () => {
  const values = readCoordinates()
  if (values) saveJson(values, 'prototile')
}
$('saveShape').onclick = () => saveJson(points, 'prototile')
$('saveResult').onclick = () => saveJson(result, 'tiling-result')

async function init() {
  try {
    const response = await fetch(new URL('./examples.json', import.meta.url))
    examples = await response.json()
    examples.start = [[0, 0, 0]]
    load(examples['skew-tetracube'], 'skew-tetracube')
    run(false)
  } catch {
    status('error', 'Examples unavailable', 'Serve the site over HTTP and reload to load the examples.')
  }
}
init()
