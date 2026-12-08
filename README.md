# Recognizing isohedral polycubes in polynomial time, in Lean 4

[![Lean Action CI](https://github.com/vltanh/lean4-isohedral-polycube/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/vltanh/lean4-isohedral-polycube/actions/workflows/lean_action_ci.yml?query=branch%3Amain)

A tiling is isohedral if a symmetry of the whole tiling can take any tile to any other. In
2018 Andrew Winslow asked whether one can decide in polynomial time if a given polycube
admits such a tiling. A polycube is a nonempty union of unit lattice cubes connected through
shared faces. [Winslow's Open Problem 3](https://andrewwinslow.com/papers/polyprobs-dlt18.pdf)

The main Lean theorem gives one deterministic binary single-tape Turing machine for this problem
when the input explicitly lists the voxel centres without duplicates. Its time bound is
polynomial in the binary length of the list. The tiling allows arbitrary real placements,
including reflections and partial-face contacts.

The [companion manuscript](docs/paper/main.pdf) gives the mathematical proof and describes
the tape algorithm. [LaTeX source and build instructions](docs/paper/README.md)

## Statements

The statements in [Palomar/Challenge.lean](Palomar/Challenge.lean) import only Mathlib.
The [shared definitions](IsohedralPolycube/Defs.lean) give the Euclidean tiling predicate,
the voxel encoding and the tape-machine semantics.

```lean
theorem polynomial_isohedral_recognition : PolynomialIsohedralRecognition
```

| Theorem | In words |
| --- | --- |
| `voxelsCode_injective` | The binary encoding determines the ordered voxel list. |
| `polynomial_isohedral_recognition` | A single machine decides isohedral tiling existence in polynomial time on every valid voxel list. |

## How the proof works

The symmetry group of an isohedral tiling has a full translation lattice. Its point group
has order dividing 48, so a tiling can be described by a lattice and at most 48 tile
representatives. A reduced basis and the voxel volume bound the frame and the integer
offsets. Coverage in one lattice cell, packing at bounded shifts, and preservation of the
whole tiles then characterize when the proposed frame gives an isohedral tiling.
[Crystallographic extraction](IsohedralPolycube/GroupRecognition.lean) ·
[Finite search](IsohedralPolycube/Sentence.lean)

The tape writer produces an equivalent real formula of degree at most three and quantifier
depth at most 597. At each innermost quantifier, roots, midpoints and exterior points meet
every attainable sign pattern. Fixed Sturm–Tarski templates express the tests at those points.
The machine evaluates the resulting ground formula with exact binary rational arithmetic.
The construction gives a polynomial existence bound with large constants and degree.
[Formula writer](IsohedralPolycube/PhysicalCorrectness.lean) ·
[Root templates](IsohedralPolycube/RootTemplates.lean) ·
[Tape decision](IsohedralPolycube/PolynomialDecision.lean)

## Prior work

Keating and Vince gave a polynomial-time recognition algorithm for planar polyominoes. Stefan
Langerman and Andrew Winslow obtained a quasilinear bound using boundary words. The geometry
here uses the crystallographic group of a three-dimensional tiling and Buser's commutator
argument for finite linear parts. [Keating and Vince](https://people.clas.ufl.edu/avince/files/Isohedral.pdf) ·
[Langerman and Winslow](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.SoCG.2016.50) ·
[Buser](https://www.unige.ch/~bucherka/Affine/pdfAffine/BuserBieberbach.pdf)

## Build and check

```sh
lake exe cache get
lake build
python3 scripts/sync_challenge_defs.py --check
python3 scripts/axiom_audit.py
lake env lake comparator --config=Palomar/comparator.json
```

The axiom audit checks the library and solution against Lean's standard axioms
`propext`, `Classical.choice`, and `Quot.sound`. The Challenge uses `sorry` to present the
statements for comparison.
[Solution](Palomar/Solution.lean) · [Comparator configuration](Palomar/comparator.json) ·
[Formalization metadata](Palomar/formalization.yaml) · [Credits](docs/CREDITS.md)
