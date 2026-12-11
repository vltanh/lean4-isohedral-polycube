# Recognizing isohedral polycubes in polynomial time, in Lean 4

[![Lean Action CI](https://github.com/vltanh/lean4-isohedral-polycube/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/vltanh/lean4-isohedral-polycube/actions/workflows/lean_action_ci.yml?query=branch%3Amain)

## The question

Join unit cubes along square faces to make a polycube. An isohedral tiling covers all of
three-space with copies of the polycube whose interiors are disjoint. A symmetry of the
whole tiling can carry any tile to any other.

**Given the list of cubes, can you decide in polynomial time whether such a tiling exists?**
[Winslow's Open Problem 3](https://andrewwinslow.com/papers/polyprobs-dlt18.pdf)

The manuscript gives a polynomial-time algorithm for explicit voxel lists, and the Lean
formalization proves its correctness and running-time bound in the binary tape model.
[Manuscript](docs/paper/main.pdf) · [LaTeX source and build instructions](docs/paper/README.md)

![A blue skew tetracube, a blue and orange pair filling a cube, and a patch of the repeated tiling.](docs/figures/polycube-tiling.png)

*A half-turn about the vertical axis swaps the blue and orange copies in a
$2\times2\times2$ cell. Translating the cell by vectors in $2\mathbb{Z}^3$ fills
space. The half-turn preserves the tiling, so together with the translations it
can carry any tile to any other.*

## Explore a tiling

[Polycube Lab](docs/index.html) runs in the browser. Serve the site from the
repository root and open [the local explorer](http://localhost:8000/).

```sh
python3 -m http.server 8000 --directory docs
```

Pick an example or click cube faces to build a prototile. **Run solver** looks
for a periodic tiling. Use **Repeat unit** to see the placements before
translation, **Explode** to separate them and **Cutaway** to inspect hidden
layers. **Solver details** gives the period vectors and downloads the input
and result in the [C++ solver's JSON format](cpp/README.md#the-tiling-witness).

The browser uses the box, lattice and obstruction tests from the C++ solver.
An inconclusive result leaves open whether the shape tiles. The C++ executable
can continue the search over real placements.

GitHub Pages can serve the static site from `/docs`. Run
`node --test web/test.mjs` with Node.js 24 to check the examples
and reconstruct the witnesses. The tests compare results with
`cpp/isohedral-polycube` when the executable is present.

## Try the C++ solver

```sh
make -C cpp
cpp/isohedral-polycube cpp/examples/star.json
```

A positive result gives the exact period vectors, the placement of each tile
representative, and the symmetries that map between them.
[Build requirements and witness format](cpp/README.md)

A polycube with a square through-hole also tiles. Each copy fills the other's
hole with a peg. [Illustrated example](cpp/README.md#a-polycube-with-a-through-hole)

[Seven-cube star](cpp/README.md#the-seven-cube-star) ·
[Quarter-turn tile](cpp/README.md#the-quarter-turn-tile) ·
[Cube cuts and cavities](cpp/README.md#cuts-and-cavities-in-a-cube)

## Definitions

A `Polycube` is a nonempty finite set of integer voxel centres connected through shared
faces. Its realization uses closed unit cubes and puts their common centroid at the origin.
The copies may have arbitrary real placements, including reflections and partial-face
contacts. [Shared definitions](IsohedralPolycube/Defs.lean)

```lean
def HasIsohedralTiling (P : Set V) : Prop :=
  ∃ (I : Type) (T : I → Set V) (base : I), T base = P ∧
    (∀ x, ∃ i, x ∈ T i) ∧
    (∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))) ∧
    ∀ i, ∃ (g : Rigid) (σ : Equiv.Perm I), σ base = i ∧ ∀ j, g '' T j = T (σ j)
```

The input lists the voxel centres without duplicates. Its binary code records the list
length and each signed coordinate in order. Each magnitude is encoded by its digit count
in unary, a separator, and its binary digits from least significant to most significant.

## Results

The Challenge states the targets in Mathlib's vocabulary under the namespace
`IsohedralPolycubeChallenge`. The Solution proves the corresponding statements.
[Challenge](Palomar/Challenge.lean) · [Solution](Palomar/Solution.lean) ·
[Statement alignment](Palomar/formalization.yaml)

| Declaration | Statement |
| --- | --- |
| `polynomial_isohedral_recognition` | One deterministic binary single-tape machine decides isohedral tiling existence for all valid voxel lists. For a binary input of length $L$, it halts within $C(L+1)^k$ steps for constants $C$ and $k$ independent of the list. |
| `voxelsCode_injective` | The binary encoding determines the ordered list of voxel centres. |

## Proof outline

The symmetry group of an isohedral tiling has a full translation lattice and a point
group of order dividing 48. At most 48 tile representatives suffice modulo translations.
A reduced lattice basis and the volume of the tile bound the integer offsets needed
to test coverage in one lattice cell, packing at bounded shifts, and the action of
each proposed symmetry on whole tiles.

The voxel writer produces an equivalent real formula of degree at most three and
quantifier depth at most 597. To eliminate an innermost quantified variable, the
algorithm samples zero, roots, midpoints between roots, and points beyond the extreme
roots. The samples cover every attainable sign pattern in that variable. Fixed
Sturm–Tarski templates express the tests at the samples. Each pass preserves truth
and costs polynomial time in the length of its input. After the bounded sequence of
passes, exact binary rational arithmetic evaluates the resulting formula. The
construction gives a polynomial existence bound with large constants and degree.

| Stage | Lean |
| --- | --- |
| Translation lattice, bounded representatives, and reduction to a finite search | [Crystallographic extraction](IsohedralPolycube/GroupRecognition.lean), [search formula](IsohedralPolycube/Sentence.lean) |
| Binary voxel writer and agreement with the search formula | [Physical sentence](IsohedralPolycube/PhysicalSentence.lean), [correctness](IsohedralPolycube/PhysicalCorrectness.lean) |
| Ranked-root tests and the clocked elimination passes | [Root templates](IsohedralPolycube/RootTemplates.lean), [tape passes](IsohedralPolycube/NativePass.lean) |
| Exact rational evaluation and polynomial-time recognition | [Ground evaluator](IsohedralPolycube/GroundDecider.lean), [main theorem](IsohedralPolycube/PolynomialDecision.lean) |

## Prior work

Keating and Vince gave a polynomial-time recognition algorithm for planar polyominoes. Stefan
Langerman and Andrew Winslow obtained a quasilinear bound using boundary words. The geometry
here uses the crystallographic group of a three-dimensional tiling and Buser's commutator
argument for finite linear parts. [Keating and Vince](https://people.clas.ufl.edu/avince/files/Isohedral.pdf) ·
[Langerman and Winslow](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.SoCG.2016.50) ·
[Buser](https://www.unige.ch/~bucherka/Affine/pdfAffine/BuserBieberbach.pdf)

## Verification

Lean and Mathlib are pinned at `v4.35.0-rc2`. The axiom audit checks the
library and solution against Lean's standard axioms `propext`, `Classical.choice`
and `Quot.sound`. Comparator checks the Solution against the independent
Challenge with Lean's kernel and NanoDa. The Challenge uses `sorry` to present the
statements for comparison.

```sh
lake exe cache get
lake build
python3 scripts/sync_challenge_defs.py --check
python3 scripts/axiom_audit.py
lake env lake comparator --config=Palomar/comparator.json
```

[Comparator configuration](Palomar/comparator.json) · [Palomar metadata](Palomar/formalization.yaml)

## Layout

[IsohedralPolycube.lean](IsohedralPolycube.lean) exports the proof library.

```text
IsohedralPolycube/  Tiling geometry, real algebra, and binary tape programs
Palomar/            Challenge, Solution, Comparator configuration, and metadata
docs/figures/       Tiling illustration and its generator
docs/paper/         Manuscript PDF and LaTeX source
scripts/            Axiom audit, definition synchronization, and replay scripts
```

## Credits

The-Anh Vu-Le maintains the repository. The signed-remainder and Sturm–Tarski
proofs draw on Tau Ceti and Mathlib. [Credits](docs/CREDITS.md) ·
[Source notices](IsohedralPolycube/RealAlgebra/README.md)

## License

[Apache-2.0](LICENSE).
