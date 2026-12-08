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

    def place(rep, point):
        return add(centroid, apply(matrix(rep["orientation"]), subtract(point, centroid)), vector(rep["offset"]))

    placed = [{place(rep, cell) for cell in cells} for rep in reps]
    assert placed[0] == set(map(tuple, cells))
    residues = set()
    for rep, centers in zip(reps, placed):
        orientation = matrix(rep["orientation"])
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
            assert {place(rep, point) for point in before} == {add(point, shift) for point in after}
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

corner_code = json.loads((HERE / "examples/corner-code.json").read_text())
check_grid_witness(corner_code, solve(corner_code))
assert {(x % 2, y, z) for x, y, z in corner_code} == set(product(range(2), range(13), range(13)))
raised = {(y, z) for x, y, z in corner_code if x == 2}
assert raised & set(product((0, 12), repeat=2)) == {(0, 0)}
edges = (
    [(i, 0) for i in range(1, 12)],
    [(12, i) for i in range(1, 12)],
    [(i, 12) for i in range(11, 0, -1)],
    [(0, i) for i in range(11, 0, -1)],
)
assert [tuple(len(list(run)) for present, run in groupby(spot in raised for spot in edge) if present)
        for edge in edges] == [(1, 1, 1, 3), (1, 3, 1, 1), (3,), (1, 3)]

ell = [[0, 0, 0], [1, 0, 0], [0, 1, 0]]
check_grid_witness(ell, solve(ell))
far_from_origin = [[10**40, -10**40, -1], [10**40, -10**40, 0]]
check_grid_witness(far_from_origin, solve(far_from_origin))

shell = json.loads((HERE / "examples/unit-cavity.json").read_text())
assert solve(shell) == {"status": "no", "reason": "enclosed unit cavity"}
shell_with_arms = shell + [tuple(k if j == axis else 2 for j in range(3))
                           for axis in range(3) for k in range(3, 20)]
assert solve(shell_with_arms) == {"status": "no", "reason": "enclosed unit cavity"}
large_shell = json.loads((HERE / "examples/large-cavity.json").read_text())
assert solve(large_shell) == {
    "status": "no",
    "reason": "enclosed cavity volume 512 leaves remainder 24 modulo tile volume 488",
}
assert solve([[0, 0, 0], [1, 0, 0]], "--real-only")["status"] == "yes"
assert solve(shell, "--real-only", "--timeout-ms", "1", code=2)["status"] == "unknown"
for invalid in ([], [[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [1, 1, 0]], [[1.5, 0, 0]]):
    result = run(invalid)
    assert result.returncode == 1 and result.stderr and not result.stdout

print("C++ solver tests passed")
