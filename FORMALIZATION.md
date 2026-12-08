# Lean draft and proof scope

For a valid explicit voxel list, the constructed real sentence is equivalent to existence of a bounded crystal. A crystal is a tile-transitive lattice orbit with at most 48 rigid representatives, the prescribed covolume, and explicit basis and translation bounds. Every satisfying assignment yields an actual tiling of three-space. Every bounded crystal supplies a satisfying assignment. Neither implication assumes a spatial or matrix interpretation theorem. The draft permits reflections and partial-face contacts. [Exact theorem](IsohedralPolycube/CrystalDecision.lean) · [Statement](RecognitionChallenge.lean)

| Comparator configuration | Results |
| --- | --- |
| [Geometry](comparator.json) | The radius of an n-voxel connected shape is at most 2n about its centroid. Frobenius and translation bounds give the coordinate estimates needed to test one lattice cell. Bounded tests characterize global coverage and packing, a compatible action yields transitivity, and strict voxel packing is equivalent to whole-tile interior packing. In any interior-disjoint packing, a nonzero translation taking the base polycube to a member has length at least one. |
| [Search syntax](search-comparator.json) | The concrete formula has maximum identifier exactly 596, degree exactly 3, and quantifier depth exactly 597. The determinant attains degree three, and the 48-representative clause attains the identifier and depth maxima. A shift box of radius m contains exactly (2m+1)³ listed triples. The fully expanded formula has Θ(n⁴) atomic equalities/inequalities in voxel count n. The exact voxel-code length yields a quartic upper bound in the number of input bits. |
| [Semantics and recognition](recognition-comparator.json) | Encoding and decoding of matrices, exact spatial coverage/packing and whole-tile action tests, bounded correction vectors, soundness for arbitrary tilings, exact equivalence for bounded crystals, and conditional unrestricted recognition from qualitative point group finiteness. |

## The two directions

**From an assignment to a tiling.** A left-inverse matrix gives a genuine basis. Orthogonal matrices give rigid placements. For a rotation Q and basis B, the three integer column witnesses form a matrix M with QB=BM. Taking determinants gives det(M)=det(Q)=±1, so the integer map is a lattice automorphism. The action test chooses one permutation per placement and one shift for each entire tile; the universal test point comes after those choices. Disjoint interiors force the base representative to have the correct index and zero correction. The cover and pack tests then give a tile-transitive orbit. The determinant test supplies the required covolume. [Matrix decoding](IsohedralPolycube/MatrixDecoding.lean) · [Spatial clauses](IsohedralPolycube/SpatialSemantics.lean) · [Orbit reconstruction](IsohedralPolycube/MatrixReduction.lean)

**From a bounded crystal to an assignment.** Renumber the base representative as index zero and write the basis, inverse, linear isometries and translations into disjoint variable blocks. Norm bounds put all transported basis columns inside the enumerated box. Their action on entire representative tiles also has bounded correction vectors: the physical shift is at most 6004n in each coordinate, hence the integer vector is at most 180120n, inside the specified radius 200000n. The original crystal supplies coverage, packing, and all tested tile identities. [Matrix encoding](IsohedralPolycube/MatrixEncoding.lean) · [Bounding the geometry](IsohedralPolycube/FrameBounds.lean) · [Bounded corrections](IsohedralPolycube/Recognition.lean)

The complete encoded output has a polynomial size bound. The proof charges bits for each variable number, quantifier, connective, numerator and denominator. The implementation gives an exponent of 153 and the manuscript estimates 5. The decoder recovers the input and the untouched suffix on every well-formed prefix. The compiler then emits the exact sentence used by the semantic theorem. A polynomial-time tape writer for that output remains to be constructed. The tape-composition theorem accounts for all writer and decider steps, including the length of the intermediate tape. [Output bound](IsohedralPolycube/EncodedSize.lean) · [Word compiler](IsohedralPolycube/BinaryCompiler.lean) · [Tape composition](IsohedralPolycube/TapeComposition.lean)

## From arbitrary tilings to bounded crystals

The symmetry group of an actual tiling has finitely many elements at each displacement bound. Its orbit of the origin comes within $2n$ of every point. A voxel insphere and packing bound the number of tiles meeting any ball. Finite vertex permutations of the convex hull bound tile stabilizers. [Symmetries](IsohedralPolycube/TilingSymmetries.lean) · [Stabilizers](IsohedralPolycube/PolycubeStabilizer.lean)

Finiteness of the set of linear parts makes the orbit of the translation subgroup relatively dense. Its vectors form a full lattice. For a finite group acting on that lattice, the integral traces of rotations and their character averages imply that the orientation-preserving subgroup order divides 24. The full point group order therefore divides 48. [Translation lattice](IsohedralPolycube/TranslationLattice.lean) · [Order of the point group](IsohedralPolycube/PointGroupOrder.lean) · [Finite holonomy](IsohedralPolycube/FiniteHolonomy.lean)

Given a full translation lattice of index at most 48, quotienting the orbit of the *tile* by translations gives at most 48 representatives, even when distinct group elements carry the base tile to the same place. Conjugation induces a lattice automorphism. The half-open cell and the union of representatives have equal volume as lattice fundamental domains, which gives covolume $qn$. Minimizing the first column and its projected successor and applying integral column operations gives a size-reduced basis. Gram–Schmidt coordinates give the required forward and inverse norm bounds, and translating representatives into the cell bounds their origins. [Translation orbits](IsohedralPolycube/TranslationOrbits.lean) · [Covolume](IsohedralPolycube/PeriodicVolume.lean) · [Choice of basis](IsohedralPolycube/LatticeMinima.lean) · [Orthogonal coordinates](IsohedralPolycube/LatticeCoordinates.lean)

## Remaining obligations for unrestricted polynomial-time recognition

| Input in the recognition theorem | Remaining proof |
| --- | --- |
| `BieberbachFiniteHolonomy3` | Prove that a discrete cocompact Euclidean group has finitely many linear parts. |
| `BoundedRealDecision` | Decide truth of the bounded cubic real formulas on the specified binary machine in polynomial time. |
| `PolynomialWriter` for the actual sentence | Implement the word compiler on that tape model and bound its running time. |

The geometric equivalence uses only the first input. The two machine-level inputs occur in the complexity theorem. The input promise is a duplicate-free list of the cells of a nonempty face-connected polycube. The exposed-face input extension remains a manuscript argument. [Recognition](IsohedralPolycube/GroupRecognition.lean) · [Companion manuscript](paper/isohedral-polycubes.md)

## Verification status

The independent statement modules import Mathlib. The implementation modules contain draft proof terms. Source checks compare signatures and definition bodies and validate the dependency lock and metadata schema. Lean elaboration and kernel checking are pending. [Project configuration](lakefile.toml) · [Formalization metadata](formalization.yaml)
