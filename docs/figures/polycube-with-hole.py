"""Draw a polycube with a through-hole and its complementary half-turn."""

from itertools import product
import json
from pathlib import Path
from runpy import run_path

import cairo

HERE = Path(__file__).resolve().parent
EXAMPLE = HERE.parent.parent / "cpp/examples/polycube-with-hole.json"
WIDTH, HEIGHT = 1300, 375

# Reuse the projection and palette of the skew tetracube illustration.
renderer = run_path(str(HERE / "polycube-tiling.py"))
BLUE, ORANGE = renderer["BLUE"], renderer["ORANGE"]
color, path, text = renderer["color"], renderer["path"], renderer["text"]
projection, draw_voxels = renderer["projection"], renderer["draw_voxels"]


def turned(voxel):
    x, y, z = voxel
    return 3 - x, y, 1 - z


def layer_diagram(ctx, cells, z, left, top, size, peg):
    for x, y in product(range(4), range(3)):
        col = left + x * size
        row = top + (2 - y) * size
        ctx.rectangle(col, row, size, size)
        color(ctx, cells[x, y, z][2])
        ctx.fill_preserve()
        color(ctx, "#263D50", 0.48)
        ctx.set_line_width(1.35)
        ctx.stroke()
    x, y = peg
    col = left + (x + 0.5) * size
    row = top + (2 - y + 0.5) * size
    ctx.rectangle(col - 0.36 * size, row - 0.36 * size, 0.72 * size, 0.72 * size)
    color(ctx, "#183148")
    ctx.set_line_width(2)
    ctx.set_dash([3.7, 3.7])
    ctx.stroke()
    ctx.set_dash([])


def main():
    orange = set(map(tuple, json.loads(EXAMPLE.read_text())))
    blue = set(map(turned, orange))
    assert orange.isdisjoint(blue)
    assert orange | blue == set(product(range(4), range(3), range(2)))
    # The center of each ring is empty in its tile and occupied by the other copy.
    for ring, peg, x, z in ((orange, blue, 1, 0), (blue, orange, 2, 1)):
        assert (x, 1, z) in peg
        assert (x, 1, 1 - z) not in ring
        assert all((x + i, 1 + j, z) in ring
                   for i, j in product((-1, 0, 1), repeat=2) if i or j)

    tile = dict.fromkeys(blue, BLUE)
    cell = tile | dict.fromkeys(orange, ORANGE)
    surface = cairo.ImageSurface(cairo.FORMAT_RGB24, WIDTH * 2, HEIGHT * 2)
    ctx = cairo.Context(surface)
    ctx.scale(2, 2)
    ctx.set_line_join(cairo.LINE_JOIN_ROUND)
    ctx.set_line_cap(cairo.LINE_CAP_ROUND)
    color(ctx, "#F8FAFC")
    ctx.paint()
    for x in (370, 918):
        path(ctx, ((x, 40), (x, 268)))
        color(ctx, "#D9E3ED")
        ctx.set_line_width(1.25)
        ctx.stroke()

    tile_view = projection(tile, (185, 149), 55)
    draw_voxels(ctx, tile, tile_view)
    layer_diagram(ctx, cell, 0, 422, 74, 47, (1, 1))
    layer_diagram(ctx, cell, 1, 674, 74, 47, (2, 1))
    text(ctx, "Lower layer", 516, 244, 19, "#486078")
    text(ctx, "Upper layer", 768, 244, 19, "#486078")
    draw_voxels(ctx, cell, projection(cell, (1108, 149), 55))

    for x, title, detail in (
        (185, "One tile", "A square tunnel runs through it"),
        (644, "How the copies fit", "Dashed squares mark the pegs in the holes"),
        (1108, "Repeating cell", "A half-turn exchanges the tiles"),
    ):
        text(ctx, title, x, 318, 29, "#172D44", bold=True)
        text(ctx, detail, x, 347, 18, "#486078")

    surface.write_to_png(str(Path(__file__).with_suffix(".png")))


if __name__ == "__main__":
    main()
