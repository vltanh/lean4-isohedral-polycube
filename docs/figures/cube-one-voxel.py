"""Draw the tiler and non-tiler obtained by removing one voxel from a cube."""

from itertools import product
import json
from pathlib import Path
from runpy import run_path

import cairo

HERE = Path(__file__).resolve().parent
EXAMPLES = HERE.parent.parent / "cpp/examples"
WIDTH, HEIGHT = 960, 435
renderer = run_path(str(HERE / "polycube-tiling.py"))
BLUE = renderer["BLUE"]
color, path, text = renderer["color"], renderer["path"], renderer["text"]
projection, draw_voxels = renderer["projection"], renderer["draw_voxels"]


def main():
    full = set(product(range(3), repeat=3))
    surface = cairo.ImageSurface(cairo.FORMAT_RGB24, 2 * WIDTH, 2 * HEIGHT)
    ctx = cairo.Context(surface)
    ctx.scale(2, 2)
    ctx.set_line_join(cairo.LINE_JOIN_ROUND)
    ctx.set_line_cap(cairo.LINE_CAP_ROUND)
    color(ctx, "#F8FAFC")
    ctx.paint()
    path(ctx, ((480, 35), (480, 330)))
    color(ctx, "#D9E3ED")
    ctx.set_line_width(1.25)
    ctx.stroke()

    for centre, example, missing, title, status in (
        (240, "cube-corner-cut", (2, 2, 2), "Remove a corner", "Tiles by translation"),
        (720, "cube-face-dent", (1, 1, 2), "Remove a face centre", "Cannot tile space"),
    ):
        tile = set(map(tuple, json.loads((EXAMPLES / (example + ".json")).read_text())))
        assert tile == full - {missing}
        cells = dict.fromkeys(tile, BLUE)
        on_page = projection(cells, (centre, 176), 69)
        draw_voxels(ctx, cells, on_page)
        x, y, z = missing
        corners = ((x, y, z + 1), (x + 1, y, z + 1),
                   (x + 1, y + 1, z + 1), (x, y + 1, z + 1))
        path(ctx, map(on_page, corners))
        ctx.close_path()
        color(ctx, "#FFF6E9")
        ctx.set_line_width(4.4)
        ctx.stroke_preserve()
        color(ctx, "#A6522A")
        ctx.set_line_width(2.35)
        ctx.set_dash([5, 4])
        ctx.stroke()
        ctx.set_dash([])
        text(ctx, title, centre, 368, 27, "#172D44", bold=True)
        text(ctx, status, centre, 399, 20, "#486078")

    surface.write_to_png(str(Path(__file__).with_suffix(".png")))


if __name__ == "__main__":
    main()
