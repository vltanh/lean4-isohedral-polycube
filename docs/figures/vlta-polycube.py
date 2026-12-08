"""Draw an embossed VLTA polycube and the fit between vertical translates."""

from itertools import product
import json
from pathlib import Path
from runpy import run_path
import sys

import cairo

HERE = Path(__file__).resolve().parent
WIDTH, HEIGHT = 1440, 532
BASE = ("#A7BECF", "#809CB3", "#E4EDF4")
RELIEF = ("#C87239", "#A6522A", "#F6B979")
STACK = ("#2983AD", "#176487", "#76C7DE")
LETTERS = (
    ("#...#", "#...#", "#...#", ".#.#.", "..#.."),
    ("#..", "#..", "#..", "#..", "###"),
    ("#####", "..#..", "..#..", "..#..", "..#.."),
    (".###.", "#...#", "#####", "#...#", "#...#"),
)

renderer = run_path(str(HERE / "polycube-tiling.py"))
color, path, text = renderer["color"], renderer["path"], renderer["text"]
draw_voxels = renderer["draw_voxels"]


def heights():
    rows = ["." + ".".join(row) + "." for row in zip(*LETTERS)]
    border = "." * len(rows[0])
    return [tuple(int(ch == "#") for ch in row) for row in (border, *rows, border)]


def polycube(board):
    return [(depth, column, row) for row, line in enumerate(board)
            for column, s in enumerate(line) for depth in (s, s + 1)]


def square(ctx, left, top, size, fill):
    ctx.rectangle(left, top, size, size)
    color(ctx, fill)
    ctx.fill_preserve()
    color(ctx, "#2A4258", 0.29)
    ctx.set_line_width(1)
    ctx.stroke()


def draw_plan(ctx, board):
    size = 25
    for row, line in enumerate(board):
        for column, raised in enumerate(line):
            square(ctx, 42 + column * size, 49 + row * size, size,
                   RELIEF[0] if raised else BASE[2])


def draw_relief(ctx, tile):
    # The drawing treats the first coordinate of the input as vertical.
    voxels = {(column, row, depth): RELIEF if depth == 2 else BASE
              for depth, column, row in tile}

    def project(x, y, z):
        return x - 0.32 * y, 0.12 * x + 0.48 * y - 0.89 * z

    corners = [project(x + i, y + j, z + k) for x, y, z in voxels
               for i, j, k in product((0, 1), repeat=3)]
    u, v = zip(*corners)
    mid_x, mid_y = (min(u) + max(u)) / 2, (min(v) + max(v)) / 2

    def on_page(point):
        x, y = project(*point)
        return 1042 + 27 * (x - mid_x), 137 + 27 * (y - mid_y)

    draw_voxels(ctx, voxels, on_page)


def draw_section(ctx, line):
    size = 25
    left, top = 42, 341
    for column, s in enumerate(line):
        for offset, palette in ((0, RELIEF), (2, STACK)):
            for depth in (s + offset, s + offset + 1):
                square(ctx, left + column * size, top + (4 - depth) * size, size, palette[2])
    # Mark the stepped interface between the two translates.
    seam = []
    for column, s in enumerate(line):
        y = top + (3 - s) * size
        seam.extend(((left + column * size, y), (left + (column + 1) * size, y)))
    path(ctx, seam)
    color(ctx, "#2A4258")
    ctx.set_line_width(2.8)
    ctx.stroke()


def main():
    board = heights()
    tile = polycube(board)
    if sys.argv[1:] == ["--json"]:
        triples = ",\n".join("  " + json.dumps(voxel) for voxel in tile)
        print("[\n" + triples + "\n]")
        return
    example = HERE.parent.parent / "cpp/examples/vlta.json"
    assert set(map(tuple, json.loads(example.read_text()))) == set(tile)
    assert {(depth % 2, column, row) for depth, column, row in tile} == set(
        product(range(2), range(len(board[0])), range(len(board)))
    )

    surface = cairo.ImageSurface(cairo.FORMAT_RGB24, WIDTH * 2, HEIGHT * 2)
    ctx = cairo.Context(surface)
    ctx.scale(2, 2)
    ctx.set_line_join(cairo.LINE_JOIN_ROUND)
    ctx.set_line_cap(cairo.LINE_CAP_ROUND)
    color(ctx, "#F8FAFC")
    ctx.paint()
    for line in (((656, 46), (656, 257)), ((42, 297), (1398, 297))):
        path(ctx, line)
        color(ctx, "#D9E3ED")
        ctx.set_line_width(1.25)
        ctx.stroke()

    draw_plan(ctx, board)
    draw_relief(ctx, tile)
    draw_section(ctx, board[3])
    text(ctx, "Top view", 329, 266, 23, "#172D44", bold=True)
    text(ctx, "Raised letters on the tile", 1042, 266, 23, "#172D44", bold=True)
    text(ctx, "A section through the relief", 329, 500, 23, "#172D44", bold=True)
    text(ctx, "How the tiles stack", 1027, 376, 29, "#172D44", bold=True)
    text(ctx, "The raised cubes fit into the recesses of the next copy.", 1027, 414, 20, "#486078")
    text(ctx, "The pattern repeats every two cubes in this direction.", 1027, 446, 20, "#486078")

    surface.write_to_png(str(Path(__file__).with_suffix(".png")))


if __name__ == "__main__":
    main()
