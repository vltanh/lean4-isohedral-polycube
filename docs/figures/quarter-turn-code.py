"""Draw a polycube whose successive runs wind around a square prism."""

from itertools import product
import json
from pathlib import Path
from runpy import run_path
import sys

import cairo

HERE = Path(__file__).resolve().parent
WIDTH, HEIGHT = 1320, 590
SQUARE = ((0, 0), (1, 0), (0, 1), (1, 1))
CONNECTOR = ((0, 0), (1, 0), (2, 0), (1, 1))
RUNS = (4, 5, 3, 1, 4, 3, 1, 2)
PALETTES = (
    ("#2983AD", "#176487", "#76C7DE"),
    ("#C87239", "#A6522A", "#F6B979"),
    ("#488670", "#2E6656", "#8AC9A8"),
    ("#7A66A1", "#584780", "#B6A4D9"),
)

renderer = run_path(str(HERE / "polycube-tiling.py"))
color, path, text = renderer["color"], renderer["path"], renderer["text"]
draw_voxels = renderer["draw_voxels"]


def turn(voxel):
    x, y, z = voxel
    return 3 - y, x, z


def polycube():
    tile = []
    z = 0
    for i, length in enumerate(RUNS):
        layers = [SQUARE] * length
        if i + 1 < len(RUNS):
            layers.append(CONNECTOR)
        for layer in layers:
            for x, y in layer:
                voxel = (x, y, z)
                for _ in range(i % 4):
                    voxel = turn(voxel)
                tile.append(voxel)
            z += 1
    return tile


def draw_prism(ctx, cells, row):
    # Put the long axis of the prism along the page.
    voxels = {(z, x, y): shade for (x, y, z), shade in cells.items()}

    def project(x, y, z):
        return x - 0.42 * y, 0.045 * x + 0.49 * y - 0.85 * z

    corners = [project(x + i, y + j, z + k) for x, y, z in voxels
               for i, j, k in product((0, 1), repeat=3)]
    u, v = zip(*corners)
    mid_x, mid_y = (min(u) + max(u)) / 2, (min(v) + max(v)) / 2

    def on_page(point):
        x, y = project(*point)
        return WIDTH / 2 + 37 * (x - mid_x), row + 37 * (y - mid_y)

    draw_voxels(ctx, voxels, on_page)


def main():
    tile = polycube()
    if sys.argv[1:] == ["--json"]:
        triples = ",\n".join("  " + json.dumps(voxel) for voxel in tile)
        print("[\n" + triples + "\n]")
        return
    example = HERE.parent.parent / "cpp/examples/quarter-turn-code.json"
    assert set(map(tuple, json.loads(example.read_text()))) == set(tile)
    cell = {}
    copy = tile
    for shade in PALETTES:
        assert not cell.keys() & set(copy)
        cell.update(dict.fromkeys(copy, shade))
        copy = list(map(turn, copy))
    assert cell.keys() == set(product(range(4), range(4), range(sum(RUNS) + len(RUNS) - 1)))

    surface = cairo.ImageSurface(cairo.FORMAT_RGB24, WIDTH * 2, HEIGHT * 2)
    ctx = cairo.Context(surface)
    ctx.scale(2, 2)
    ctx.set_line_join(cairo.LINE_JOIN_ROUND)
    ctx.set_line_cap(cairo.LINE_CAP_ROUND)
    color(ctx, "#F8FAFC")
    ctx.paint()
    draw_prism(ctx, dict.fromkeys(tile, PALETTES[0]), 132)
    text(ctx, "One piece winds around the axis", WIDTH / 2, 275, 24, "#172D44", bold=True)
    path(ctx, ((45, 294), (1275, 294)))
    color(ctx, "#D9E3ED")
    ctx.set_line_width(1.25)
    ctx.stroke()
    draw_prism(ctx, cell, 432)
    text(ctx, "Quarter-turned copies fill the prism", WIDTH / 2, 575, 24, "#172D44", bold=True)
    surface.write_to_png(str(Path(__file__).with_suffix(".png")))


if __name__ == "__main__":
    main()
