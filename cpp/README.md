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

## The seven-cube star

Put one voxel at the origin and one across each of its faces. The seven
centres have distinct values of $x-2y-3z$ modulo $7$, so they represent every
coset of the lattice

$$
\{(x,y,z)\in\mathbb Z^3:x-2y-3z\equiv0\pmod 7\}.
$$

Place a copy at each lattice point. Every integer voxel centre is the sum of
exactly one lattice point and one centre of the star. This gives an isohedral
tiling by translations with periods $(7,0,0)$, $(2,1,0)$ and $(3,0,1)$.
In this tiling the smallest axis-aligned rectangular period cell is
$7\times7\times7$, because each axis period must be a multiple of seven.
It has $49$ star representatives modulo its periods, with copies extending
across its faces.

The default C++ run returns `yes` with this basis. The test suite checks the
basis and the distinct voxel residues exactly. [Star input](examples/star.json) ·
[Witness test](test_solver.py)

![The seven-cube star and a layer of its tiling, with the centre star outlined.](../docs/figures/star-tiling.png)

The star cannot tile a rectangular box. A voxel reaching a corner of the
box has three orthogonal inward directions in the box's octant. Their
nonnegative coordinates and mutual orthogonality force them onto the three
box axes. The voxel and its tile are therefore aligned with the box. To
reach the corner, that tile would need an occupied voxel at the corresponding
corner of its own bounding box. Every such voxel is missing from the star.
The same box argument applies to the cube with only its corner voxels removed.

For that clipped cube, a finite test also rules out tilings on the integer
grid. A copy centred at the origin leaves a set of nearby voxel centres that
cannot be covered by disjoint translates. The test enumerates every integer
placement that reaches one of these centres. The obstruction applies to all
placements with parallel voxel axes. A translate of the sampling lattice
that avoids tile boundaries picks one point from each unit cube and turns
any such tiling into a tiling on the integer grid. The real search on the
clipped cube returns `unknown` within the default budget.
[Clipped cube input](examples/clipped-cube.json) · [Grid check](test_solver.py)

## The quarter-turn tile

A $2\times2$ square run in one corner of the prism connects to the next run
through a T-shaped layer. Each connection takes the piece a quarter-turn
around the long axis. In every layer, the piece takes one voxel from each
orbit of the quarter-turn. Its rotated copies therefore fill a $4\times4\times30$
prism, and the T-shaped layers keep each piece connected.

Translating the prism by $(4,0,0)$, $(0,4,0)$ and $(0,0,30)$ fills space.
The quarter-turn preserves this lattice and cycles the pieces, so the
tiling is isohedral.

Four copies are necessary to fill any rectangular box with this piece. A
box containing a single copy contains its convex hull. The volume check
builds a region of volume $1181/3$ inside the hull by interpolating vertical
segments over triangles in the prism's square footprint. That exceeds the
volume $360$ of three copies. [Volume check](test_solver.py)

![One polycube winding around an axis and its quarter-turned copies filling a rectangular prism.](../docs/figures/quarter-turn-code.png)

<details>
<summary>Decoding key</summary>

Start at the end with the longer square run. Skip the T-shaped layers and
measure the square runs in pairs. Subtract one from each length and read the
pair as a base-six number. The pairs $(4,5)$, $(3,1)$, $(4,3)$ and $(1,2)$
give $22,12,20,1$, which are the alphabet positions of **VLTA**.

</details>

```sh
cpp/isohedral-polycube cpp/examples/quarter-turn-code.json
```

[Example input](examples/quarter-turn-code.json) · [Figure and voxel generator](../docs/figures/quarter-turn-code.py)

## Polycubes that cannot tile

### A square pipe with open ends

Remove the axial column from a $3\times3\times4$ brick. The pipe has an
open channel of width one and length four. A unit cube that covers the
channel midpoint stays between the ends because its diameter $\sqrt3$ is
less than the distance $2$ to either end. The walls confine the cube to the
unit square cross-section. A unit cube has width at least one in each
direction, with equality only along its edge directions. The channel
therefore forces the covering cube to align with the pipe.

Every voxel of a pipe has face neighbors along two perpendicular axes,
including one in its ring and one along its length. At least one of the
neighbors of the covering cube points across the channel, where it overlaps
a wall. The same argument applies to arbitrarily rotated or reflected copies.

![A square pipe and a midpoint cross-section with the forced neighboring cube overlapping a wall.](../docs/figures/square-pipe.png)

[Pipe input](examples/square-pipe.json) · [Figure source](../docs/figures/square-pipe.py)

### A sealed unit cavity

The one-voxel-thick shell of a $3\times3\times3$ cube has volume $26$ and
encloses a chamber of volume $1$. A congruent copy whose interior enters the
chamber must have its entire connected interior there. A tiling would fill
the chamber with whole copies, so its volume would have to be a multiple of
the tile volume. [Shell input](examples/unit-cavity.json)

```sh
cpp/isohedral-polycube cpp/examples/square-pipe.json
cpp/isohedral-polycube cpp/examples/unit-cavity.json
```

## Search

The solver checks whether the tile's bounding box is filled by successive
images under a box symmetry. It also checks for sealed chambers whose volume
is incompatible with the tile volume, unit-width tunnel obstructions, and
translational tilings certified by residues in integer lattices. A bounded
grid scan finds sealed chambers by exploring face-connected empty voxels.
When the box exceeds the scan budget, the chamber check looks for sealed unit
cavities. The integer lattice search can stop at a work limit and pass the
input to the real-algebraic search.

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
