"""Check CLI results and reconstruct the grid witnesses with exact rationals."""

from fractions import Fraction
from itertools import groupby, product
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent


def run(cells, *options):
    return subprocess.run(
        [HERE / "isohedral-polycube", *options, "-"],
        input=json.dumps(cells),
        capture_output=True,
        text=True,
        timeout=20,
    )


def solve(cells, *options, code=0):
    result = run(cells, *options)
    assert result.returncode == code, (result.stdout, result.stderr)
    return json.loads(result.stdout)


def add(*vectors):
    return tuple(map(sum, zip(*vectors)))


def subtract(a, b):
    return add(a, (-x for x in b))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def cross(a, b):
    return tuple(a[(i + 1) % 3] * b[(i + 2) % 3] - a[(i + 2) % 3] * b[(i + 1) % 3] for i in range(3))


def apply(matrix, vector):
    return tuple(dot(row, vector) for row in matrix)


def vector(values):
    return tuple(map(Fraction, values))


def matrix(values):
    return tuple(map(vector, values))


def check_grid_witness(cells, result):
    assert result["status"] == "yes"
    basis = matrix(result["basis"])
    columns = tuple(zip(*basis))
    assert all(value.denominator == 1 for column in columns for value in column)
    cofactors = tuple(cross(columns[(i + 1) % 3], columns[(i + 2) % 3]) for i in range(3))
    determinant = dot(columns[0], cofactors[0])
    centroid = vector(result["centroid"])
    assert centroid == tuple(Fraction(sum(axis), len(cells)) for axis in zip(*cells))
    reps = result["representatives"]
    assert determinant == len(reps) * len(cells)

    orientations = [matrix(rep["orientation"]) for rep in reps]
    offsets = [vector(rep["offset"]) for rep in reps]

    def place(i, point):
        return add(centroid, apply(orientations[i], subtract(point, centroid)), offsets[i])

    placed = [{place(i, cell) for cell in cells} for i in range(len(reps))]
    assert placed[0] == set(map(tuple, cells))
    residues = set()
    for i, (rep, centers) in enumerate(zip(reps, placed)):
        orientation = orientations[i]
        lattice = matrix(rep["lattice_action"])
        assert all(sorted(abs(x) for x in row) == [0, 0, 1] for row in orientation)
        assert all(dot(row, other) == 0 for i, row in enumerate(orientation) for other in orientation[:i])
        for col, action in zip(columns, zip(*lattice)):
            assert all(value.denominator == 1 for value in action)
            assert apply(orientation, col) == apply(basis, action)
        for point in centers:
            assert all(value.denominator == 1 for value in point)
            residues.add(tuple(value % determinant for value in apply(cofactors, point)))
        assert sorted(image["representative"] for image in rep["tile_action"]) == list(range(len(reps)))
        for before, image in zip(placed, rep["tile_action"]):
            shift = apply(basis, vector(image["shift"]))
            after = placed[image["representative"]]
            assert {place(i, point) for point in before} == {add(point, shift) for point in after}
    assert len(residues) == determinant


skew = json.loads((HERE / "examples/skew-tetracube.json").read_text())
result = solve(skew)
check_grid_witness(skew, result)
assert matrix(result["basis"]) == ((2, 0, 0), (0, 2, 0), (0, 0, 2))
assert matrix(result["representatives"][1]["orientation"]) == ((-1, 0, 0), (0, -1, 0), (0, 0, 1))

ring = json.loads((HERE / "examples/polycube-with-hole.json").read_text())
result = solve(ring)
check_grid_witness(ring, result)
assert matrix(result["basis"]) == ((4, 0, 0), (0, 3, 0), (0, 0, 2))
assert matrix(result["representatives"][1]["orientation"]) == ((-1, 0, 0), (0, 1, 0), (0, 0, -1))
thick_ring = [(x, y, 2 * z + i) for x, y, z in ring for i in range(2)]
check_grid_witness(thick_ring, solve(thick_ring))

star = json.loads((HERE / "examples/star.json").read_text())
result = solve(star)
check_grid_witness(star, result)
assert {(x - 2 * y - 3 * z) % 7 for x, y, z in star} == set(range(7))

clipped = set(map(tuple, json.loads((HERE / "examples/clipped-cube.json").read_text())))
assert clipped == {c for c in product((-1, 0, 1), repeat=3) if 0 in c}
corner_failure = {"status": "no", "reason": "forced voxel placements conflict"}
assert solve(sorted(clipped)) == corner_failure
clipped_patch = list(product(range(-2, 3), repeat=3))
placements = {point: [{add(voxel, subtract(point, at)) for voxel in clipped} for at in clipped]
              for point in clipped_patch}


def can_extend_clipped_patch(occupied):
    axes = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    forced = [point for point in clipped_patch if point not in occupied and
              all(add(point, d) in occupied or subtract(point, d) in occupied for d in axes)]
    if not forced:
        return True
    options = min(([tile for tile in placements[point] if tile.isdisjoint(occupied)]
                   for point in forced), key=len)
    return any(can_extend_clipped_patch(occupied | tile) for tile in options)


assert not can_extend_clipped_patch(clipped)

corner_cut = json.loads((HERE / "examples/cube-corner-cut.json").read_text())
check_grid_witness(corner_cut, solve(corner_cut))
assert {(x + 3 * y + 9 * z) % 26 for x, y, z in corner_cut} == set(range(26))
edge_cut = json.loads((HERE / "examples/cube-edge-cut.json").read_text())
result = solve(edge_cut)
check_grid_witness(edge_cut, result)
assert len(result["representatives"]) == 2
assert matrix(result["representatives"][1]["orientation"]) == ((-1, 0, 0), (0, -1, 0), (0, 0, -1))
edge_residues = {(2 * x + 18 * y - 3 * z) % 52 for x, y, z in edge_cut}
assert len(edge_residues) == len(edge_cut)
assert edge_residues == set(range(52)) - {(25 - r) % 52 for r in edge_residues}
edge_pair = {subtract((4, 4, 1), p) for p in edge_cut}
assert (2, 2, 1) in edge_pair and (2, 2, 0) not in edge_pair
assert edge_pair.isdisjoint(map(tuple, edge_cut))
corner_edge_cut = json.loads((HERE / "examples/cube-corner-edge-cut.json").read_text())
check_grid_witness(corner_edge_cut, solve(corner_edge_cut))
assert {(x - 8 * y - 11 * z) % 25 for x, y, z in corner_edge_cut} == set(range(25))
dent = json.loads((HERE / "examples/cube-face-dent.json").read_text())
assert solve(dent) == corner_failure

twist = json.loads((HERE / "examples/quarter-turn-code.json").read_text())
result = solve(twist)
check_grid_witness(twist, result)
assert matrix(result["basis"]) == ((4, 0, 0), (0, 4, 0), (0, 0, 30))
assert matrix(result["representatives"][1]["orientation"]) == ((0, -1, 0), (1, 0, 0), (0, 0, 1))
slices = [{(x, y) for x, y, z in twist if z == layer} for layer in range(30)]
lengths = [len(list(run)) for shape, run in groupby(slices)
           if all(len({point[axis] for point in shape}) == 2 for axis in range(2))]
assert lengths[0] > lengths[-1]
assert [6 * (a - 1) + b - 1 for a, b in zip(lengths[::2], lengths[1::2])] == [22, 12, 20, 1]

# Each vertical segment joins voxel vertices or their midpoints in the hull.
levels = {point: [] for point in product(range(5), repeat=2)}
for x, y, z in twist:
    for i, j in product(range(2), repeat=2):
        levels[x + i, y + j].extend((z, z + 1))
heights = {}
for x, y in levels:
    pairs = [(a, levels[2 * x - u, 2 * y - v]) for (u, v), a in levels.items()
             if (2 * x - u, 2 * y - v) in levels]
    lower = min(Fraction(min(a) + min(b), 2) for a, b in pairs)
    upper = max(Fraction(max(a) + max(b), 2) for a, b in pairs)
    heights[x, y] = upper - lower
box_volume_lower_bound = 0
for x, y in product(range(4), repeat=2):
    a, b, c, d = (heights[x, y], heights[x + 1, y], heights[x + 1, y + 1], heights[x, y + 1])
    # Each triangle contributes its area times the mean of its vertex heights.
    box_volume_lower_bound += (a + b + c + d + max(a + c, b + d)) / 6
assert box_volume_lower_bound == Fraction(1181, 3) > 3 * len(twist)

# A 2-by-4-by-6 box has no symmetry of order four, so the four placements
# exercise subgroup search beyond the powers of a single symmetry.
half_turns = [(0, 0, z) for z in range(5)] + [(0, 1, z) for z in range(2, 5)] + [
    (0, 2, 4), (0, 2, 5), (1, 2, 5), (1, 3, 5),
]
result = solve(half_turns)
check_grid_witness(half_turns, result)
assert matrix(result["basis"]) == ((2, 0, 0), (0, 4, 0), (0, 0, 6))
assert len(result["representatives"]) == 4

ell = [[0, 0, 0], [1, 0, 0], [0, 1, 0]]
check_grid_witness(ell, solve(ell))
far_from_origin = [[10**40, -10**40, -1], [10**40, -10**40, 0]]
check_grid_witness(far_from_origin, solve(far_from_origin))

shell = json.loads((HERE / "examples/unit-cavity.json").read_text())
assert solve(shell) == {"status": "no", "reason": "enclosed unit cavity"}
shell_with_arms = shell + [tuple(k if j == axis else 2 for j in range(3))
                           for axis in range(3) for k in range(3, 20)]
assert solve(shell_with_arms) == {"status": "no", "reason": "enclosed unit cavity"}
large_shell = [cell for cell in product(range(10), repeat=3) if any(i in (0, 9) for i in cell)]
assert solve(large_shell) == {
    "status": "no",
    "reason": "enclosed cavity volume 512 leaves remainder 24 modulo tile volume 488",
}
pipe = json.loads((HERE / "examples/square-pipe.json").read_text())
assert solve(pipe) == {
    "status": "no",
    "reason": "unit-width tunnel forces a voxel neighbor into its wall",
}
assert solve([[0, 0, 0], [1, 0, 0]], "--real-only")["status"] == "yes"
assert solve(shell, "--real-only", "--timeout-ms", "1", code=2)["status"] == "unknown"
for invalid in ([], [[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [1, 1, 0]], [[1.5, 0, 0]]):
    result = run(invalid)
    assert result.returncode == 1 and result.stderr and not result.stdout

print("C++ solver tests passed")
