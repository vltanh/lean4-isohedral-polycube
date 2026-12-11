import { axes, sides, add, sub, scale, dot, bounds, center } from './geometry.js'

const colors = [
  [52, 207, 186],
  [255, 145, 80],
  [117, 142, 249],
  [197, 137, 249],
  [255, 201, 83],
]
const shade = (color, light, white = 0) =>
  'rgb(' + color.map((v) => Math.round(v * light * (1 - white) + 255 * white)).join(',') + ')'

function polygon(ctx, points) {
  ctx.beginPath()
  for (const p of points) ctx.lineTo(p[0], p[1])
  ctx.closePath()
}

function inside(points, x, y) {
  let odd = false
  for (let i = 0, j = points.length - 1; i < points.length; j = i++) {
    const [a, b] = points[i],
      [c, d] = points[j]
    if (b > y !== d > y && x < ((c - a) * (y - b)) / (d - b) + a) odd = !odd
  }
  return odd
}

// An orthographic camera keeps equal lengths comparable throughout the patch.
function camera(yaw, pitch) {
  const s = Math.sin(yaw),
    c = Math.cos(yaw),
    h = Math.sin(pitch),
    v = Math.cos(pitch)
  const right = [c, s, 0],
    down = [s * h, -c * h, -v],
    front = [s * v, -c * v, h]
  return { right, down, front, project: (p) => [dot(p, right), dot(p, down)] }
}

const defaultYaw = -0.68,
  defaultPitch = 0.52
export class View {
  constructor(canvas, edit) {
    this.canvas = canvas
    this.ctx = canvas.getContext('2d')
    this.edit = edit
    this.tiles = []
    this.hits = []
    this.visible = Infinity
    this.cut = Infinity
    this.explode = 0
    this.reset()
    new ResizeObserver(() => this.invalidate()).observe(canvas)
    this.interact()
  }

  reset() {
    this.yaw = this.home?.yaw ?? defaultYaw
    this.pitch = this.home?.pitch ?? defaultPitch
    this.zoom = 1
    this.selected = null
    this.hover = null
    this.invalidate()
  }

  setTiles(tiles) {
    this.tiles = tiles
    this.selected = null
    this.hover = null
    this.hits = []
    this.cubes = tiles.flatMap((tile, id) => tile.voxels.map((p) => ({ p, id })))
    if (tiles.length) {
      this.box = bounds(this.cubes.map((c) => c.p))
      this.pivot = center(tiles.map((t) => t.center))
      this.ids = new Map(this.cubes.map(({ p, id }) => [String(p), id]))
    }
    this.invalidate()
  }

  invalidate() {
    if (!this.request)
      this.request = requestAnimationFrame(() => {
        this.request = null
        this.draw()
      })
  }

  magnify(factor) {
    this.zoom = Math.max(0.45, Math.min(this.zoom * factor, 5))
    this.hover = null
    this.invalidate()
  }

  interact() {
    const el = this.canvas
    const contacts = new Map()
    let start, traveled, distance
    const span = () => {
      const [a, b] = contacts.values()
      return Math.hypot(a.clientX - b.clientX, a.clientY - b.clientY)
    }
    const hit = (event) => {
      const rect = el.getBoundingClientRect()
      const x = event.clientX - rect.left,
        y = event.clientY - rect.top
      return this.hits.findLast((h) => inside(h.points, x, y))
    }
    el.addEventListener('pointerdown', (e) => {
      if (e.button !== 0) return
      contacts.set(e.pointerId, e)
      el.setPointerCapture(e.pointerId)
      this.hover = null
      this.onDrag?.()
      start = e
      traveled = contacts.size > 1
      if (traveled) distance = span()
      this.invalidate()
    })
    el.addEventListener('pointermove', (e) => {
      const last = contacts.get(e.pointerId)
      if (!last) {
        if (this.edit && !contacts.size && e.pointerType === 'mouse') {
          this.hover = hit(e)
          el.style.cursor = this.hover ? 'pointer' : 'grab'
          this.invalidate()
        }
        return
      }
      contacts.set(e.pointerId, e)
      if (contacts.size > 1) {
        const next = span()
        if (distance && next) this.magnify(next / distance)
        distance = next
        return
      }
      traveled ||= Math.hypot(e.clientX - start.clientX, e.clientY - start.clientY) > 4
      if (traveled) {
        this.rotate(e.clientX - last.clientX, e.clientY - last.clientY)
        el.style.cursor = 'grabbing'
      }
    })
    el.addEventListener('pointerup', (e) => {
      if (!contacts.delete(e.pointerId)) return
      el.style.cursor = ''
      if (traveled) return
      const h = hit(e)
      if (this.edit) this.edit(h)
      else {
        this.selected = h && h.id !== this.selected ? h.id : null
        this.onSelect?.(this.selected)
      }
      this.invalidate()
    })
    el.addEventListener('lostpointercapture', (e) => contacts.delete(e.pointerId))
    el.addEventListener('pointerleave', () => {
      this.hover = null
      this.invalidate()
    })
    el.addEventListener(
      'wheel',
      (e) => {
        e.preventDefault()
        this.magnify(Math.exp(-e.deltaY * 0.0015))
      },
      { passive: false }
    )
    el.addEventListener('keydown', (e) => {
      const deltas = { ArrowLeft: [-20, 0], ArrowRight: [20, 0], ArrowUp: [0, -20], ArrowDown: [0, 20] }
      if (deltas[e.key]) this.rotate(...deltas[e.key])
      else if ('+='.includes(e.key)) this.magnify(1.2)
      else if (e.key === '-') this.magnify(1 / 1.2)
      else if (e.key === 'Home' || e.key === 'Escape') {
        this.reset()
        this.onSelect?.(null)
      } else return
      e.preventDefault()
    })
  }

  rotate(dx, dy) {
    this.yaw -= dx * 0.009
    this.pitch = Math.max(-1.56, Math.min(1.56, this.pitch + dy * 0.009))
    this.invalidate()
  }

  draw() {
    const { canvas, ctx, tiles, box, edit } = this
    const w = canvas.clientWidth,
      h = canvas.clientHeight
    if (!w || !h) return
    const ratio = Math.min(2, window.devicePixelRatio || 1)
    if (canvas.width !== Math.round(w * ratio) || canvas.height !== Math.round(h * ratio)) {
      canvas.width = Math.round(w * ratio)
      canvas.height = Math.round(h * ratio)
    }
    ctx.setTransform(ratio, 0, 0, ratio, 0, 0)
    ctx.clearRect(0, 0, w, h)
    this.hits = []
    const cam = camera(this.yaw, this.pitch)
    if (!tiles.length) {
      if (edit) drawGrid(ctx, w, h, cam, Math.min(w, h) / 4, 0)
      return
    }
    const shifts = tiles.map((t) => scale(t.slide ?? sub(t.center, this.pivot), this.explode))
    const cubes = []
    let left = Infinity,
      top = Infinity,
      right = -Infinity,
      bottom = -Infinity
    for (const { p, id } of this.cubes) {
      const base = sub(p, box.mid)
      const q = add(base, shifts[id])
      const [x, y] = cam.project(q)
      // Frame both ends of a slide so the scale stays fixed while the pieces move.
      const slide = tiles[id].slide
      const [x0, y0] = slide ? cam.project(base) : [x, y]
      const [x1, y1] = slide ? cam.project(add(base, slide)) : [x, y]
      left = Math.min(left, x0, x1)
      right = Math.max(right, x0, x1)
      top = Math.min(top, y0, y1)
      bottom = Math.max(bottom, y0, y1)
      if (id < this.visible && p[2] <= this.cut) cubes.push({ p, id, x, y, depth: dot(cam.front, q) })
    }
    const width = right - left + cam.right.map(Math.abs).reduce((a, b) => a + b)
    const height = bottom - top + cam.down.map(Math.abs).reduce((a, b) => a + b)
    const unit = Math.min((w * (edit ? 0.78 : 0.86)) / width, (h * (edit ? 0.72 : 0.88)) / height) * this.zoom
    const ox = (w - (right + left) * unit) / 2,
      oy = (h - (bottom + top) * unit) / 2
    if (edit) drawGrid(ctx, w, h, cam, unit, box.size[2] / 2)
    else drawShadow(ctx, w / 2, h / 2 + height * unit * 0.43, width * unit)
    const visibleFaces = sides.filter((side) => dot(side, cam.front) > 0.0001)
    const faces = visibleFaces.map((normal) => {
      const [a, b] = axes.filter((i) => normal[i] === 0)
      const light = 0.81 + normal[2] * 0.29 - dot(normal, cam.right) * 0.2
      return { normal, a, b, light }
    })
    // For a grid of unit cubes, depth order of the centers is a painter's
    // order. A hidden face is exposed when its neighboring tile is removed.
    cubes.sort((a, b) => a.depth - b.depth)
    for (const cube of cubes) {
      const { p, id } = cube
      const x = ox + unit * cube.x,
        y = oy + unit * cube.y
      if (x < -unit || x > w + unit || y < -unit || y > h + unit) continue
      const highlight = this.selected === null || this.selected === id
      const color = colors[tiles[id].color]
      const radii = sides.map((side) => {
        const q = add(p, side)
        const other = q[2] <= this.cut && this.ids.get(String(q))
        if (other === id) return 0.5
        return unit < 24 ? 0.493 : 0.482
      })
      for (const { normal, a, b, light } of faces) {
        const neighbor = add(p, normal)
        const other = neighbor[2] <= this.cut ? this.ids.get(String(neighbor)) : undefined
        if (other === id || (this.explode === 0 && other < this.visible)) continue
        const points = [
          [0, 0],
          [1, 0],
          [1, 1],
          [0, 1],
        ].map(([u, v]) => {
          const delta = scale(normal, unit < 24 ? 0.493 : 0.482)
          delta[a] = (u ? 1 : -1) * radii[2 * a + 1 - u]
          delta[b] = (v ? 1 : -1) * radii[2 * b + 1 - v]
          const [dx, dy] = cam.project(delta)
          return [x + unit * dx, y + unit * dy]
        })
        const hovering = this.hover?.p === p && this.hover.normal === normal
        const paint = hovering && this.remove ? [255, 92, 96] : color
        drawFace(ctx, points, paint, light * (highlight ? 1 : 0.33), unit, hovering)
        if (p === tiles[id].marked) {
          const cx = (points[0][0] + points[2][0]) / 2
          const cy = (points[0][1] + points[2][1]) / 2
          polygon(
            ctx,
            points.map(([u, v]) => [cx + (u - cx) * 0.84, cy + (v - cy) * 0.84])
          )
          ctx.strokeStyle = '#112433'
          ctx.lineWidth = Math.max(2, unit * 0.047)
          ctx.stroke()
        }
        this.hits.push({ points, p, normal, id })
      }
    }
    if (!edit) drawAxes(cam)
  }
}

function drawFace(ctx, points, color, light, unit, hovering) {
  const centerX = (points[0][0] + points[2][0]) / 2
  const centerY = (points[0][1] + points[2][1]) / 2
  const bright = hovering ? 0.38 : light > 1 ? 0.16 : 0
  polygon(ctx, points)
  ctx.lineJoin = 'round'
  ctx.lineWidth = Math.max(0.75, unit * 0.017)
  ctx.strokeStyle = shade(color, light * 0.41)
  ctx.stroke()
  if (unit < 24) {
    ctx.fillStyle = shade(color, light, bright)
    ctx.fill()
    return
  }
  const gradient = ctx.createLinearGradient(
    centerX - unit * 0.18,
    centerY - unit / 2,
    centerX + unit * 0.18,
    centerY + unit / 2
  )
  gradient.addColorStop(0, shade(color, light * 1.06, bright + 0.07))
  gradient.addColorStop(1, shade(color, light * 0.92, bright))
  ctx.fillStyle = gradient
  ctx.fill()
  // Light on the upper bevel and shade along the lower bevel.
  const inset = points.map(([x, y]) => [x + (centerX - x) * 0.056, y + (centerY - y) * 0.056])
  for (let i = 0; i < 4; i++) {
    const j = (i + 1) % 4
    const dx = (points[i][0] + points[j][0]) / 2 - centerX
    const dy = (points[i][1] + points[j][1]) / 2 - centerY
    const l = (-dy - dx * 0.38) / Math.hypot(dx, dy)
    polygon(ctx, [points[i], points[j], inset[j], inset[i]])
    ctx.fillStyle = l > 0 ? `rgba(255,255,255,${l * 0.34})` : `rgba(7,11,29,${-l * 0.27})`
    ctx.fill()
  }
}

function drawGrid(ctx, w, h, cam, unit, depth) {
  ctx.save()
  ctx.translate(w / 2, h / 2)
  const fade = ctx.createRadialGradient(0, 0, 0, 0, 0, w * 0.61)
  fade.addColorStop(0, '#62748795')
  fade.addColorStop(1, '#62748700')
  ctx.strokeStyle = fade
  ctx.lineWidth = 1
  ctx.beginPath()
  for (let i = -9; i <= 9; i++)
    for (const swap of [false, true]) {
      for (const k of [-10, 10]) {
        const p = swap ? [k, i, -depth] : [i, k, -depth]
        const [x, y] = cam.project(scale(p, unit))
        if (k < 0) ctx.moveTo(x, y)
        else ctx.lineTo(x, y)
      }
    }
  ctx.stroke()
  ctx.restore()
}

function drawShadow(ctx, x, y, width) {
  ctx.save()
  ctx.translate(x, y)
  ctx.scale(width * 0.6, width * 0.14)
  const shade = ctx.createRadialGradient(0, 0, 0, 0, 0, 1)
  shade.addColorStop(0, '#030711b0')
  shade.addColorStop(1, '#03071100')
  ctx.fillStyle = shade
  ctx.fillRect(-1, -1, 2, 2)
  ctx.restore()
}

function drawAxes(cam) {
  for (const i of axes) {
    const el = document.getElementById('axis' + i)
    const x = cam.right[i] * 28,
      y = cam.down[i] * 28
    el.querySelector('line').setAttribute('x2', x)
    el.querySelector('line').setAttribute('y2', y)
    el.querySelector('g').setAttribute('transform', `translate(${x} ${y})`)
  }
}
