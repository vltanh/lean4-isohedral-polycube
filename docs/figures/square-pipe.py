"""Draw the square pipe and the obstruction at its midpoint."""

from itertools import product
import json
from pathlib import Path
from runpy import run_path

import cairo

HERE = Path(__file__).resolve().parent
WIDTH, HEIGHT = 1040, 370
renderer = run_path(str(HERE / "polycube-tiling.py"))
BLUE = renderer["BLUE"]
color, path, text = renderer["color"], renderer["path"], renderer["text"]
projection, draw_voxels = renderer["projection"], renderer["draw_voxels"]


def main():
    example = HERE.parent.parent / "cpp/examples/square-pipe.json"
    pipe = set(map(tuple, json.loads(example.read_text())))
    assert pipe == {c for c in product(range(3), range(3), range(4)) if c[:2] != (1, 1)}
    surface = cairo.ImageSurface(cairo.FORMAT_RGB24, 2 * WIDTH, 2 * HEIGHT)
    ctx = cairo.Context(surface)
    ctx.scale(2, 2)
    color(ctx, "#F8FAFC")
    ctx.paint()
    cells = dict.fromkeys(pipe, BLUE)
    draw_voxels(ctx, cells, projection(cells, (210, 155), 52))
    text(ctx, "Square pipe", 210, 329, 25, "#172D44", bold=True)
    path(ctx, ((411, 40), (411, 290)))
    color(ctx, "#D9E3ED")
    ctx.set_line_width(1.25)
    ctx.stroke()

    left, top, side = 469, 47, 76
    for x, y in product(range(3), repeat=2):
        ctx.rectangle(left + x * side, top + y * side, side, side)
        color(ctx, "#DEEEF5" if (x, y) == (1, 1) else BLUE[0])
        ctx.fill_preserve()
        color(ctx, "#2A4258", 0.55)
        ctx.set_line_width(1.25)
        ctx.stroke()
    for x, shade in ((1, "#172D44"), (2, "#A6522A")):
        ctx.rectangle(left + x * side + 5, top + side + 5, side - 10, side - 10)
        color(ctx, shade)
        ctx.set_line_width(3.0)
        ctx.set_dash([] if x == 1 else [5, 5])
        ctx.stroke()
    ctx.set_dash([])
    text(ctx, "Section at the midpoint", 583, 329, 23, "#172D44", bold=True)
    text(ctx, "Forced overlap", 870, 139, 25, "#172D44", bold=True)
    text(ctx, "A cube in the channel", 870, 177, 21, "#486078")
    text(ctx, "needs a neighbor off-axis.", 870, 205, 21, "#486078")
    text(ctx, "It overlaps the wall.", 870, 233, 21, "#486078")
    surface.write_to_png(str(Path(__file__).with_suffix(".png")))


if __name__ == "__main__":
    main()
