"""Construct and draw an eight-piece rectangular box tiling."""

from collections import deque
from itertools import product
import json
from pathlib import Path
from runpy import run_path
import sys

import cairo

HERE = Path(__file__).resolve().parent
SIDE, DEPTH = 8, 64
WIDTH, HEIGHT = 1480, 690
SPINE = (2, 3)
# The routes reach the four corners in increasing order of x + 2y.
ROUTES = (
    ((2, 3), (1, 3), (0, 3), (0, 2), (0, 1), (0, 0)),
    ((2, 3), (2, 2), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 0)),
    ((2, 3), (1, 3), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7)),
    ((2, 3), (1, 3), (1, 4), (1, 5), (2, 5), (2, 6), (2, 7), (3, 7),
     (4, 7), (5, 7), (6, 7), (7, 7)),
)
PALETTES = (
    ("#2983AD", "#176487", "#76C7DE"), ("#C87239", "#A6522A", "#F6B979"),
    ("#488670", "#2E6656", "#8AC9A8"), ("#7A66A1", "#584780", "#B6A4D9"),
    ("#BD566C", "#963E51", "#F19EAA"), ("#788139", "#5C652B", "#C3CB80"),
    ("#4E64AF", "#354589", "#9EACEE"), ("#26867F", "#1C615C", "#6CC9B5"),
)

renderer = run_path(str(HERE / "polycube-tiling.py"))
color, path, text = renderer["color"], renderer["path"], renderer["text"]
draw_voxels = renderer["draw_voxels"]


def turn(point):
    x, y, z = point
    return SIDE - 1 - y, x, z


def flip(point):
    x, y, z = point
    return x, SIDE - 1 - y, DEPTH - 1 - z


def orbit(point):
    for image in (point, flip(point)):
        for _ in range(4):
            yield image
            image = turn(image)


def neighbors(point):
    for axis in range(3):
        for sign in (-1, 1):
            yield tuple(x + (sign if i == axis else 0) for i, x in enumerate(point))


def polycube():
    box = set(product(range(SIDE), range(SIDE), range(DEPTH)))
    keys = {p: min(orbit(p)) for p in box}
    tile = {(*SPINE, z) for z in range(DEPTH)}
    for i, route in enumerate(ROUTES):
        for z in (7 - i, DEPTH - 1 - i):
            tile.update((*p, z) for p in route)
    used = {keys[p] for p in tile}
    assert len(used) == len(tile)
    # Extend the connected scaffold by taking one voxel from each unused orbit.
    pending = deque(sorted(tile))
    while pending:
        for point in neighbors(pending.popleft()):
            key = keys.get(point)
            if key is None or key in used:
                continue
            used.add(key)
            tile.add(point)
            pending.append(point)
    assert used == set(keys.values())
    return sorted(tile)


def draw(ctx, cells, row):
    # The long axis lies along the page.
    voxels = {(z, x, y): shade for (x, y, z), shade in cells.items()}

    def project(x, y, z):
        return x - .45 * y, .045 * x + .49 * y - .85 * z

    corners = [project(x + i, y + j, z + k) for x, y, z in voxels
               for i, j, k in product((0, 1), repeat=3)]
    u, v = zip(*corners)
    mid_x, mid_y = (min(u) + max(u)) / 2, (min(v) + max(v)) / 2
    draw_voxels(ctx, voxels, lambda point: (
        WIDTH / 2 + 20 * (project(*point)[0] - mid_x),
        row + 20 * (project(*point)[1] - mid_y),
    ))


def main():
    tile = polycube()
    if sys.argv[1:] == ["--json"]:
        print("[\n" + ",\n".join("  " + json.dumps(p) for p in tile) + "\n]")
        return
    example = HERE.parent.parent / "cpp/examples/eight-copy.json"
    assert list(map(tuple, json.loads(example.read_text()))) == tile
    cell = {}
    for i, palette in enumerate(PALETTES):
        image = {list(orbit(p))[i] for p in tile}
        assert not cell.keys() & image
        cell.update(dict.fromkeys(image, palette))
    assert cell.keys() == set(product(range(SIDE), range(SIDE), range(DEPTH)))

    surface = cairo.ImageSurface(cairo.FORMAT_RGB24, WIDTH * 2, HEIGHT * 2)
    ctx = cairo.Context(surface)
    ctx.scale(2, 2)
    ctx.set_line_join(cairo.LINE_JOIN_ROUND)
    color(ctx, "#F8FAFC")
    ctx.paint()
    draw(ctx, dict.fromkeys(tile, PALETTES[0]), 155)
    text(ctx, "One piece", WIDTH / 2, 316, 25, "#172D44", bold=True)
    path(ctx, ((52, 343), (WIDTH - 52, 343)))
    color(ctx, "#D9E3ED")
    ctx.set_line_width(1.25)
    ctx.stroke()
    draw(ctx, cell, 499)
    text(ctx, "Eight copies fill the box", WIDTH / 2, 662, 25, "#172D44", bold=True)
    surface.write_to_png(str(Path(__file__).with_suffix(".png")))


if __name__ == "__main__":
    main()
