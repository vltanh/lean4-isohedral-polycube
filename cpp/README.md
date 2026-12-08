# C++ isohedral polycube solver

The solver searches for a periodic isohedral tiling and returns an exact description
of its placements and symmetries. Input is a JSON array of distinct integer voxel
centres. Each triple is the centre of a closed unit cube, and the cubes must be
face-connected. The input coordinates can be arbitrary-size signed integers.

## Build and run

Install a C++17 compiler, Make, GMP with its C++ bindings, and the Z3 development
library (`libgmp-dev` and `libz3-dev` on Debian and Ubuntu). The executable runs
independently of Lean.

```sh
make -C cpp
cpp/isohedral-polycube cpp/examples/skew-tetracube.json
make -C cpp test
```

If Z3 is installed under a custom prefix with `include/` and `lib/`, pass
`Z3_HOME=/path/to/z3` to Make. Use `-` to read the input from standard input.
`--timeout-ms N` sets the search budget, which defaults to 10,000 milliseconds.
Use `--timeout-ms 0` to run without a deadline. `--real-only` starts directly
with the real-algebraic search.

| JSON status | Meaning | Exit code |
| --- | --- | --- |
| `yes` | The output describes a tiling. | `0` |
| `no` | The search ruled out a tiling. | `0` |
| `unknown` | The search reached its deadline or the backend gave no decision. | `2` |

Input errors are reported on standard error with exit code `1`.

## The tiling witness

`centroid` is the mean $c$ of the input voxel centres. `basis` is a row-major
matrix $B$ whose **columns** are the period vectors. Each entry in
`representatives` gives an orthogonal matrix $Q_i$ and an offset $t_i$. The copy
with index $i$ and lattice shift $z\in\mathbb Z^3$ is the image of the input
polycube under the map

$$
x\longmapsto c+Q_i(x-c)+t_i+Bz.
$$

Representative `0` at shift zero is the input tile. `lattice_action` is the
integer matrix $A_i$ satisfying $Q_i B=B A_i$. Entry $j$ of `tile_action` gives a
representative $k$ and an integer shift $u$ such that the isometry for $(i,0)$
sends tile $(j,z)$ to $(k,u+A_i z)$. These isometries and the lattice translations
act transitively on the tiles. Matrix and vector components are exact strings.
They use integer or fraction notation for rational values and Z3's `(root-obj …)`
notation for irrational algebraic values.

For the skew tetracube in the repository illustration, the solver returns
$B=2I$. The second placement is a half-turn sending $(x,y,z)$ to
$(1-x,1-y,z)$ in the input centre coordinates. The original and turned voxel
centres fill $\{0,1\}^3$. The half-turn exchanges the copies, and the period
vectors repeat that cell throughout space.
[Example input](examples/skew-tetracube.json) · [Tiling illustration](../docs/figures/polycube-tiling.png)

## A polycube with a through-hole

This tile has a square tunnel through its ring. A half-turn of the tile puts
a peg from each copy into the other's hole. Together they fill
a $4\times3\times2$ brick. In the input centre coordinates, the half-turn is
$(x,y,z)\mapsto(3-x,y,1-z)$. It exchanges the copies and preserves the lattice
with periods $(4,0,0)$, $(0,3,0)$ and $(0,0,2)$, so the tiling is isohedral.

![A polycube with a square tunnel, the two layers marking where the pegs fit, and the assembled brick.](../docs/figures/polycube-with-hole.png)

```sh
cpp/isohedral-polycube cpp/examples/polycube-with-hole.json
```

[Example input](examples/polycube-with-hole.json) · [Figure source](../docs/figures/polycube-with-hole.py)

## A tile with a corner code

Raised marks surround a diamond on the square tile. Each raised column has a
matching recess underneath. Every column consists of two consecutive cubes,
and the shared middle layer connects the tile.

Each column covers both residue classes modulo 2 in the first coordinate.
The periods $(2,0,0)$, $(0,13,0)$ and $(0,0,13)$ tile space by translation and
carry every copy to every other.

![Raised marks around the edges of a square tile, with a cross-section showing how the copies stack.](../docs/figures/corner-code.png)

<details>
<summary>Decoding key</summary>

Start at the raised corner and read the edges clockwise from the top view.
Skip the corner marker. Along each edge a single raised cube is a Morse dot,
and a run of three is a dash. The four edges give `...-`, `.-..`, `-`, and `.-`,
which decode to **VLTA**.

</details>

```sh
cpp/isohedral-polycube cpp/examples/corner-code.json
```

[Example input](examples/corner-code.json) · [Figure and voxel generator](../docs/figures/corner-code.py)

## Polycubes that cannot tile

A copy whose interior meets a sealed chamber must have its entire connected
interior in that chamber. A tiling would therefore fill the chamber with whole
copies, so the chamber volume must be a multiple of the tile volume. This
obstruction applies to arbitrary congruent placements.

| Polycube | Tile volume | Chamber volume | Obstruction |
| --- | ---: | ---: | --- |
| One-voxel-thick shell of a $3\times3\times3$ cube | 26 | 1 | A copy is too large for the chamber. [Input](examples/unit-cavity.json) |
| One-voxel-thick shell of a $10\times10\times10$ cube | 488 | 512 | The volume leaves a remainder of 24 after one copy. [Input](examples/large-cavity.json) |

```sh
cpp/isohedral-polycube cpp/examples/unit-cavity.json
cpp/isohedral-polycube cpp/examples/large-cavity.json
```

## Search

The solver first checks sealed chambers for a volume obstruction, boxes filled
by a tile or by a tile and its symmetric complement, and translational tilings
certified by residues in integer lattices. A bounded grid scan finds sealed
chambers by exploring face-connected empty voxels. When the box exceeds the
scan budget, the chamber check looks for sealed unit cavities. The integer
lattice search can stop at a work limit and pass the input to the real-algebraic
search.

The real search uses the manuscript's bounds on the number of representatives,
the basis, its inverse, and the representative offsets. It permits arbitrary
orthogonal orientations and real offsets. The basis can be oriented to have
positive determinant, and translating a representative by a period places
its centroid in the half-open cell within the offset bound. In a branch with
$q$ representatives of an $n$-voxel tile, the solver imposes $\det B=qn$ and
checks the lattice and tile actions using the same finite bound on integer
shifts. The rotation of a
composed placement can differ from the target orientation by a symmetry of
the prototile. Such symmetries fix the centroid and permute the signed
coordinate axes, as seen from the exposed voxel faces. They can be enumerated
by their action on the voxel centres.
[Frame bounds](../IsohedralPolycube/FrameBounds.lean) · [Manuscript](../docs/paper/main.pdf)

Z3's nonlinear real solver proposes a model of these constraints. When an
entry of a proposed lattice action or shift falls between successive integers,
the program excludes that open interval from its variable's domain. It also
checks models for overlapping voxel interiors at the lattice shifts whose
projections could permit overlap. The separating axes for two cubes are their
face normals and the cross products of their edge directions. Model values and
intersection tests use exact real algebraic arithmetic. If two cube interiors
overlap, the solver adds a separation constraint at that pair and shift and
tries again. The crystallographic bounds make the set of such constraints
finite. [Z3 nonlinear real tactic](https://microsoft.github.io/z3guide/docs/strategies/summary/#tactic-qfnra-nlsat)

Disjoint interiors and the determinant condition imply coverage. The periodic
copies have total volume $qn$ modulo the lattice, which equals the cell volume.
They form a locally finite union of closed sets, so an uncovered point would
lie in an open hole of positive volume. The tile action and lattice equations
then supply the required symmetries. The C++ solver uses this feasibility search
with Z3, while the Lean polynomial-time bound applies to the paper's binary-tape
algorithm. [Lean search formula](../IsohedralPolycube/Sentence.lean) · [Lean theorem](../IsohedralPolycube/PolynomialDecision.lean)
