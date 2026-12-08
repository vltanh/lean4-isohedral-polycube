"""Draw the README's exact periodic tiling with Pycairo."""

from itertools import product
from math import cos, pi, sin, sqrt
from pathlib import Path

import cairo

WIDTH, HEIGHT = 1320, 430
# The voxel coordinates are lower corners.
TILE = ((0, 1, 0), (1, 1, 0), (1, 1, 1), (1, 0, 1))
BLUE = ("#2983AD", "#176487", "#76C7DE")
ORANGE = ("#C87239", "#A6522A", "#F6B979")
CAMERA = 26 * pi / 180


def rotated_voxel(voxel):
    """Apply the half-turn around the vertical line through (1, 1)."""
    x, y, z = voxel
    return 1 - x, 1 - y, z


def color(ctx, hex_code, alpha=1):
    rgb = (int(hex_code[i : i + 2], 16) / 255 for i in (1, 3, 5))
    ctx.set_source_rgba(*rgb, alpha)


def path(ctx, points):
    points = iter(points)
    ctx.move_to(*next(points))
    for point in points:
        ctx.line_to(*point)


def project(point):
    x, y, z = point
    return (x - y) / sqrt(2), sin(CAMERA) * (x + y) / sqrt(2) - cos(CAMERA) * z


def projection(voxels, centre, scale):
    positions = [
        project((x + dx, y + dy, z + dz))
        for x, y, z in voxels
        for dx, dy, dz in product((0, 1), repeat=3)
    ]
    col, row = zip(*positions)
    x0, y0 = (min(col) + max(col)) / 2, (min(row) + max(row)) / 2

    def on_page(point):
        x, y = project(point)
        return centre[0] + scale * (x - x0), centre[1] + scale * (y - y0)

    return on_page


def draw_voxels(ctx, voxels, on_page):
    for x, y, z in sorted(voxels, key=sum):
        faces = (
            ((x + 1, y, z), [(1, 0, 0), (1, 1, 0), (1, 1, 1), (1, 0, 1)]),
            ((x, y + 1, z), [(0, 1, 0), (1, 1, 0), (1, 1, 1), (0, 1, 1)]),
            ((x, y, z + 1), [(0, 0, 1), (1, 0, 1), (1, 1, 1), (0, 1, 1)]),
        )
        for face_color, (neighbor, corners) in zip(voxels[x, y, z], faces):
            if neighbor in voxels:
                continue
            path(ctx, (on_page((x + a, y + b, z + c)) for a, b, c in corners))
            ctx.close_path()
            color(ctx, face_color)
            ctx.fill_preserve()
            color(ctx, "#1F3348", 0.42)
            ctx.set_line_width(1.25)
            ctx.stroke()


def draw_turn(ctx, on_page):
    axis = [(1, 1, 2.02), (1, 1, 2.91)]
    path(ctx, map(on_page, axis))
    color(ctx, "#38526B", 0.65)
    ctx.set_line_width(1.7)
    ctx.set_dash([4, 4])
    ctx.stroke()
    ctx.set_dash([])

    def arc_point(angle):
        return on_page((1 + 0.77 * cos(angle), 1 + 0.77 * sin(angle), 2.65))

    arc = [arc_point(-0.65 + pi * step / 48) for step in range(49)]
    path(ctx, arc)
    color(ctx, "#243C55")
    ctx.set_line_width(2.6)
    ctx.stroke()
    tip, previous = arc[-1], arc[-2]
    dx, dy = tip[0] - previous[0], tip[1] - previous[1]
    length = sqrt(dx * dx + dy * dy)
    ux, uy = dx / length, dy / length
    base = tip[0] - 11 * ux, tip[1] - 11 * uy
    path(ctx, [tip, (base[0] - 4 * uy, base[1] + 4 * ux),
               (base[0] + 4 * uy, base[1] - 4 * ux)])
    ctx.close_path()
    ctx.fill()


def draw_cell_seams(ctx, on_page):
    seams = (
        [(2, 4, 0), (2, 4, 2), (2, 0, 2)],
        [(4, 2, 0), (4, 2, 2), (0, 2, 2)],
    )
    for seam in seams:
        path(ctx, map(on_page, seam))
        color(ctx, "#FFFFFF", 0.68)
        ctx.set_line_width(3.9)
        ctx.stroke_preserve()
        color(ctx, "#243C55", 0.75)
        ctx.set_line_width(1.65)
        ctx.set_dash([5, 4])
        ctx.stroke()
        ctx.set_dash([])


def text(ctx, content, x, y, size, shade, bold=False):
    weight = cairo.FONT_WEIGHT_BOLD if bold else cairo.FONT_WEIGHT_NORMAL
    ctx.select_font_face("DejaVu Sans", cairo.FONT_SLANT_NORMAL, weight)
    ctx.set_font_size(size)
    extents = ctx.text_extents(content)
    ctx.move_to(x - extents.x_bearing - extents.width / 2, y)
    color(ctx, shade)
    ctx.show_text(content)


def main():
    other = tuple(map(rotated_voxel, TILE))
    assert all(sum(abs(a - b) for a, b in zip(p, q)) == 1 for p, q in zip(TILE, TILE[1:]))
    assert set(TILE).isdisjoint(other)
    assert set(TILE) | set(other) == set(product(range(2), repeat=3))

    tile = dict.fromkeys(TILE, BLUE)
    cell = tile | dict.fromkeys(other, ORANGE)
    patch = {
        (x + i, y + j, z): shade
        for i, j in product((0, 2), repeat=2)
        for (x, y, z), shade in cell.items()
    }

    surface = cairo.ImageSurface(cairo.FORMAT_RGB24, WIDTH * 2, HEIGHT * 2)
    ctx = cairo.Context(surface)
    ctx.scale(2, 2)
    ctx.set_line_join(cairo.LINE_JOIN_ROUND)
    ctx.set_line_cap(cairo.LINE_CAP_ROUND)
    color(ctx, "#F8FAFC")
    ctx.paint()
    for x in (430, 863):
        path(ctx, [(x, 45), (x, 317)])
        color(ctx, "#D9E3ED")
        ctx.set_line_width(1.25)
        ctx.stroke()

    tile_view = projection(tile, (214, 179), 85)
    cell_view = projection(cell, (646, 199), 85)
    patch_view = projection(patch, (1081, 185), 62)
    draw_voxels(ctx, tile, tile_view)
    draw_voxels(ctx, cell, cell_view)
    draw_turn(ctx, cell_view)
    draw_voxels(ctx, patch, patch_view)
    draw_cell_seams(ctx, patch_view)

    captions = (
        (214, "Prototile", "A skew tetracube"),
        (646, "Repeating cell", "A half-turn swaps the copies"),
        (1081, "Tiling patch", "Translated cells fill space"),
    )
    for x, title, detail in captions:
        text(ctx, title, x, 369, 30, "#172D44", bold=True)
        text(ctx, detail, x, 401, 20, "#486078")

    surface.write_to_png(str(Path(__file__).with_suffix(".png")))


if __name__ == "__main__":
    main()
