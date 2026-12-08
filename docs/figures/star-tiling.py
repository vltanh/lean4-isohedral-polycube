"""Draw the seven-cube star and a slice of its lattice tiling."""

from itertools import product
import json
from pathlib import Path
from runpy import run_path

import cairo

HERE = Path(__file__).resolve().parent
WIDTH, HEIGHT = 1050, 480
renderer = run_path(str(HERE / "polycube-tiling.py"))
BLUE = renderer["BLUE"]
color, path, text = renderer["color"], renderer["path"], renderer["text"]
projection, draw_voxels = renderer["projection"], renderer["draw_voxels"]


def residue(x, y, z):
    return (x - 2 * y - 3 * z) % 7


def main():
    example = HERE.parent.parent / "cpp/examples/star.json"
    star = json.loads(example.read_text())
    representatives = {residue(*point): point for point in star}
    assert set(representatives) == set(range(7))
    surface = cairo.ImageSurface(cairo.FORMAT_RGB24, 2 * WIDTH, 2 * HEIGHT)
    ctx = cairo.Context(surface)
    ctx.scale(2, 2)
    ctx.set_line_join(cairo.LINE_JOIN_ROUND)
    color(ctx, "#F8FAFC")
    ctx.paint()
    cells = {tuple(point): BLUE for point in star}
    draw_voxels(ctx, cells, projection(cells, (259, 216), 100))
    text(ctx, "Seven-cube star", 259, 435, 25, "#172D44", bold=True)
    path(ctx, ((514, 48), (514, 398)))
    color(ctx, "#D9E3ED")
    ctx.set_line_width(1.25)
    ctx.stroke()

    size, left, top = 38, 616, 48
    shade_in_slice = ("#76C7DE", "#8AC9A8", "#B6A4D9")
    for x, y in product(range(-4, 5), repeat=2):
        u, v, w = representatives[residue(x, y, 0)]
        centre = (x - u, y - v, -w)
        if centre[2] == 0:
            shade = shade_in_slice[(3 * centre[0] + centre[1]) % 3]
        else:
            shade = "#F6B979" if centre[2] == 1 else "#E6EDF3"
        ctx.rectangle(left + (x + 4) * size, top + (4 - y) * size, size, size)
        color(ctx, shade)
        ctx.fill_preserve()
        color(ctx, "#2A4258", 0.40)
        ctx.set_line_width(1.25)
        ctx.stroke()
    # Outline the central star's five cubes in this section.
    outline = ((4, 3), (5, 3), (5, 4), (6, 4), (6, 5), (5, 5),
               (5, 6), (4, 6), (4, 5), (3, 5), (3, 4), (4, 4))
    path(ctx, ((left + x * size, top + y * size) for x, y in outline))
    ctx.close_path()
    color(ctx, "#172D44")
    ctx.set_line_width(3)
    ctx.stroke()
    text(ctx, "One layer of the tiling", 787, 435, 25, "#172D44", bold=True)
    text(ctx, "Orange and pale cells come from adjacent layers", 787, 463, 17, "#486078")
    surface.write_to_png(str(Path(__file__).with_suffix(".png")))


if __name__ == "__main__":
    main()
