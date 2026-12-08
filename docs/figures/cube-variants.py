"""Draw cube variants and tilings for the corner and edge cuts."""

from itertools import product
import json
from pathlib import Path
from runpy import run_path

import cairo

HERE = Path(__file__).resolve().parent
EXAMPLES = HERE.parent.parent / "cpp/examples"
renderer = run_path(str(HERE / "polycube-tiling.py"))
BLUE, ORANGE = renderer["BLUE"], renderer["ORANGE"]
color, path, text = renderer["color"], renderer["path"], renderer["text"]
projection, draw_voxels = renderer["projection"], renderer["draw_voxels"]
FULL = set(product(range(3), repeat=3))
INK = "#172D44"
MUTED = "#486078"


def canvas(width, height):
    surface = cairo.ImageSurface(cairo.FORMAT_RGB24, 2 * width, 2 * height)
    ctx = cairo.Context(surface)
    ctx.scale(2, 2)
    ctx.set_line_join(cairo.LINE_JOIN_ROUND)
    ctx.set_line_cap(cairo.LINE_CAP_ROUND)
    color(ctx, "#F8FAFC")
    ctx.paint()
    return surface, ctx


def read_tile(name, shift=0):
    return {tuple(i + shift for i in point)
            for point in json.loads((EXAMPLES / (name + ".json")).read_text())}


def line(ctx, points, shade="#D9E3ED", width=1.25, alpha=1):
    path(ctx, points)
    color(ctx, shade, alpha)
    ctx.set_line_width(width)
    ctx.stroke()


def square(ctx, x, y, size, shade):
    ctx.rectangle(x, y, size, size)
    color(ctx, shade)
    ctx.fill_preserve()
    color(ctx, "#2A4258", 0.34)
    ctx.set_line_width(1)
    ctx.stroke()


def variants():
    cases = (
        ("Corner", "Tiles by translation", "cube-corner-cut", {(2, 2, 2)}, 0),
        ("Edge centre", "Tiles in pairs", "cube-edge-cut", {(2, 2, 1)}, 0),
        ("Face centre", "Cannot tile", "cube-face-dent", {(1, 1, 2)}, 0),
        ("Interior", "Cannot tile", "unit-cavity", {(1, 1, 1)}, 0),
        ("Corner and edge centre", "Tiles by translation", "cube-corner-edge-cut",
         {(2, 2, 2), (2, 2, 1)}, 0),
        ("All corners", "Cannot tile", "clipped-cube", set(product((0, 2), repeat=3)), 1),
    )
    surface, ctx = canvas(1344, 636)
    text(ctx, "Voxels removed from a 3 × 3 × 3 cube", 672, 41, 29, INK, bold=True)
    text(ctx, "Layers run from bottom to top. Pale squares mark removed voxels.", 672, 69, 18, MUTED)
    for x in (448, 896):
        line(ctx, ((x, 88), (x, 604)))
    line(ctx, ((30, 337), (1314, 337)))
    for i, (title, result, name, missing, shift) in enumerate(cases):
        left, top = (i % 3) * 448, 58 + (i // 3) * 278
        tile = read_tile(name, shift)
        assert tile == FULL - missing
        cells = dict.fromkeys(tile, BLUE)
        draw_voxels(ctx, cells, projection(cells, (left + 100, top + 113), 37))
        for x, y, z in sorted(FULL):
            row = top + 91 + (2 - y) * 19
            col = left + 215 + z * 66 + x * 19
            shade = "#FFEED8" if (x, y, z) in missing else BLUE[2]
            square(ctx, col, row, 19, shade)
        text(ctx, title, left + 224, top + 224, 23, INK, bold=True)
        text(ctx, result, left + 224, top + 251, 19, MUTED)
    surface.write_to_png(str(HERE / "cube-variants.png"))


def residue(point):
    x, y, z = point
    return (x + 3 * y + 9 * z) % 26


def edge_residue(point):
    x, y, z = point
    return (2 * x + 18 * y - 3 * z) % 52


def reflected_edge(tile):
    return {(4 - x, 4 - y, 1 - z) for x, y, z in tile}


def corner_tiling():
    tile = read_tile("cube-corner-cut")
    cut = (2, 2, 2)
    representatives = {residue(point): point for point in tile}
    assert set(representatives) == set(range(26)) and residue(cut) == 0
    surface, ctx = canvas(1136, 486)
    line(ctx, ((561, 34), (561, 395)))
    neighbor = {(x + 2, y + 2, z + 2) for x, y, z in tile}
    assert cut in neighbor and tile.isdisjoint(neighbor)
    # View the contact from the side so the two copies separate on the page.
    pair = {(x, -y - 1, z): shade for part, shade in ((tile, BLUE), (neighbor, ORANGE))
            for x, y, z in part}
    draw_voxels(ctx, pair, projection(pair, (275, 204), 49))
    text(ctx, "A neighbor fills the cut corner", 275, 432, 23, INK, bold=True)
    text(ctx, "The amber copy is shifted by (2, 2, 2)", 275, 462, 18, MUTED)

    # Each voxel belongs to the lattice translate given by its unique residue representative.
    def owner(x, y):
        u, v, w = representatives[residue((x, y, 2))]
        return x - u, y - v, 2 - w

    size, left, top = 48, 681, 42
    colors = {cut: ORANGE[2], (0, 0, 0): BLUE[2]}
    extra = ("#DBE8EF", "#D5E8DD", "#E3DCEF", "#E9E7D7", "#D2E3EE")
    for x, y in product(range(-1, 6), repeat=2):
        origin = owner(x, y)
        shade = colors.get(origin, extra[(3 * origin[0] + 7 * origin[1] + origin[2]) % len(extra)])
        px, py = left + (x + 1) * size, top + (5 - y) * size
        square(ctx, px, py, size, shade)
        if owner(x - 1, y) != origin:
            line(ctx, ((px, py), (px, py + size)), INK, 1.9, .70)
        if owner(x, y + 1) != origin:
            line(ctx, ((px, py), (px + size, py)), INK, 1.9, .70)
    ctx.rectangle(left + 3 * size + 4, top + 3 * size + 4, size - 8, size - 8)
    color(ctx, "#A6522A")
    ctx.set_line_width(2.6)
    ctx.stroke()
    text(ctx, "A slice through the tiling", 849, 432, 23, INK, bold=True)
    text(ctx, "The outlined voxel is the cut corner", 849, 462, 18, MUTED)
    surface.write_to_png(str(HERE / "corner-cut-tiling.png"))


def edge_tiling():
    tile = read_tile("cube-edge-cut")
    other = reflected_edge(tile)
    contact = {(2, 2, 0), (2, 2, 1)}
    assert tile & contact == {(2, 2, 0)}
    assert other & contact == {(2, 2, 1)}
    assert tile.isdisjoint(other)

    def bounds(points):
        return [range(min(axis), max(axis) + 1) for axis in zip(*points)]

    assert {edge_residue(point) for point in tile | other} == set(range(52))
    assert set(product(*bounds(tile))) & set(product(*bounds(other))) == contact

    layers = sorted({z for _, _, z in tile | other}, reverse=True)
    assert layers == [2, 1, 0, -1]
    surface, ctx = canvas(1010, 800)
    line(ctx, ((455, 34), (455, 755)))

    # Space out the actual voxel layers while keeping their horizontal positions.
    bottom = layers[-1]
    layer_spacing = 5
    stack = {(x, y, layer_spacing * (z - bottom)): palette
             for part, palette in ((tile, BLUE), (other, ORANGE)) for x, y, z in part}
    on_page = projection(stack, (226, 373), 39)
    ctx.set_dash([5, 4])
    line(ctx, (on_page((2.5, 2.5, -0.3)), on_page((2.5, 2.5, max(p[2] for p in stack) + 1.5))),
         MUTED, 1.5, .65)
    ctx.set_dash([])
    draw_voxels(ctx, stack, on_page)
    for z in layers:
        high = layer_spacing * (z - bottom) + 1
        corners = ((2, 2), (3, 2), (3, 3), (2, 3), (2, 2))
        line(ctx, [on_page((x, y, high)) for x, y in corners], INK, 2.3)
    text(ctx, "Layers spaced apart", 226, 754, 23, INK, bold=True)

    captions = ("Blue only", "Amber fills blue’s dent", "Blue fills amber’s dent", "Amber only")
    size, left = 30, 500
    for i, (z, caption) in enumerate(zip(layers, captions)):
        top = 38 + 184 * i
        for x, y in product(range(5), repeat=2):
            point = (x, y, z)
            shade = BLUE[2] if point in tile else ORANGE[2] if point in other else "#F8FAFC"
            px, py = left + x * size, top + (4 - y) * size
            square(ctx, px, py, size, shade)
        ctx.rectangle(left + 2 * size + 3, top + 2 * size + 3, size - 6, size - 6)
        color(ctx, INK)
        ctx.set_line_width(2.4)
        ctx.stroke()
        label = str(z).replace("-", "−")
        text(ctx, f"z = {label}", 822, top + 70, 25, INK, bold=True)
        text(ctx, caption, 822, top + 105, 19, MUTED)

    surface.write_to_png(str(HERE / "edge-cut-tiling.png"))


def space_tiling(parts, residue, periods, highlights, cut_height, name, caption):
    """Draw whole pieces and an exact clipped window of their lattice tiling."""
    def cross(a, b):
        return tuple(a[(i + 1) % 3] * b[(i + 2) % 3] - a[(i + 2) % 3] * b[(i + 1) % 3]
                     for i in range(3))

    def dot(a, b):
        return sum(x * y for x, y in zip(a, b))

    def translated(a, b):
        return tuple(x + y for x, y in zip(a, b))

    representatives = {residue(p): (i, p) for i, part in enumerate(parts) for p in part}
    dual = [cross(periods[(i + 1) % 3], periods[(i + 2) % 3]) for i in range(3)]
    index = abs(dot(periods[0], dual[0]))
    assert all(residue(period) == 0 for period in periods)
    assert index == sum(map(len, parts))
    assert set(representatives) == set(range(index))

    palettes = (
        ("#708FA3", "#526F87", "#B0CAD8"), ("#7D709C", "#665582", "#BDADD7"),
        ("#568E7C", "#3E7461", "#A0CABA"), ("#A87777", "#8A5D65", "#E2BBC1"),
        ("#939061", "#797648", "#CFC99A"), ("#677BAC", "#4B608F", "#ABB8E3"),
        ("#9A7B60", "#83664C", "#D9C1A7"), ("#588B96", "#3D717D", "#97C2C9"),
    )

    def shade(part, shift):
        if shift in highlights:
            return highlights[shift][part]
        palette = palettes[sum(2**i * ((dot(shift, d) // index) % 2) for i, d in enumerate(dual))]
        if part == 0:
            return palette
        # The lighter shade identifies the mate within each unmarked pair.
        return tuple("#" + "".join(f"{(2*int(c[i:i+2], 16)+255)//3:02X}" for i in (1, 3, 5))
                     for c in palette)

    shifts = [(0, 0, 0)] + [tuple(-x for x in p) for p in periods]
    shifts.extend(s for s in highlights if s not in shifts)
    patch = {}
    for shift in shifts:
        for i, part in enumerate(parts):
            for point in part:
                placed = translated(point, shift)
                assert placed not in patch
                patch[placed] = shade(i, shift)

    low, high, cut_side = -1, 6, 1
    window = {}
    for x, y, z in product(range(low, high), repeat=3):
        if x >= cut_side and y >= cut_side and z >= cut_height:
            continue
        point = (x, y, z)
        i, rep = representatives[residue(point)]
        shift = tuple(p - q for p, q in zip(point, rep))
        window[point] = shade(i, shift)

    surface, ctx = canvas(1240, 605)
    line(ctx, ((619, 44), (619, 505)))
    if len(parts) == 1:
        # Look from the side to keep the two highlighted cubes visible.
        patch = {(x, -y - 1, z): palette for (x, y, z), palette in patch.items()}
    draw_voxels(ctx, patch, projection(patch, (307, 267), 39))
    on_page = projection(product(range(low, high), repeat=3), (927, 267), 44)
    draw_voxels(ctx, window, on_page)
    ctx.set_dash([5, 4])
    for p in ((cut_side, high, high), (high, cut_side, high)):
        line(ctx, (on_page(p), on_page((high, high, high))), MUTED, 1.6, .7)
    ctx.set_dash([])
    corners = ((2, 2), (3, 2), (3, 3), (2, 3), (2, 2))
    line(ctx, [on_page((x, y, cut_height)) for x, y in corners], INK, 2.3)
    for x, title, detail in ((307, "Whole copies", caption),
                             (927, "Cutaway of the space tiling", "Dashed lines mark a corner cut away")):
        text(ctx, title, x, 551, 28, INK, bold=True)
        text(ctx, detail, x, 582, 19, MUTED)
    surface.write_to_png(str(HERE / name))


if __name__ == "__main__":
    variants()
    corner_tiling()
    edge_tiling()
    space_tiling((read_tile("cube-corner-cut"),), residue, ((3, -1, 0), (0, 3, -1), (-1, 0, 3)),
                 {(0, 0, 0): (BLUE,), (2, 2, 2): (ORANGE,)}, 3, "corner-cut-space.png",
                 "Amber fills the corner missing from blue")
    edge = read_tile("cube-edge-cut")
    space_tiling((edge, reflected_edge(edge)), edge_residue, ((3, 0, 2), (-1, 3, 0), (-2, -2, 4)),
                 {(0, 0, 0): (BLUE, ORANGE)}, 2, "edge-cut-space.png",
                 "Blue and amber mark one pair")
