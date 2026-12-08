# Lean draft and proof scope

For a valid explicit voxel list, the constructed real sentence is equivalent to existence of a bounded crystal. A crystal is a tile-transitive lattice orbit with at most 48 rigid representatives, the prescribed covolume, and explicit basis and translation bounds. Every satisfying assignment yields an actual tiling of three-space. Every bounded crystal supplies a satisfying assignment. Neither implication assumes a spatial or matrix interpretation theorem. The draft permits reflections and partial-face contacts. [Exact theorem](IsohedralPolycube/CrystalDecision.lean) · [Statement](RecognitionChallenge.lean)

| Comparator configuration | Results |
| --- | --- |
| [Geometry](comparator.json) | The radius of an n-voxel connected shape is at most 2n about its centroid. Frobenius and translation bounds give the coordinate estimates needed to test one lattice cell. Bounded tests characterize global coverage and packing, a compatible action yields transitivity, and strict voxel packing is equivalent to whole-tile interior packing. In any interior-disjoint packing, a nonzero translation taking the base polycube to a member has length at least one. |
| [Search syntax](search-comparator.json) | The concrete formula has maximum identifier exactly 596, degree exactly 3, and quantifier depth exactly 597. The determinant attains degree three, and the 48-representative clause attains the identifier and depth maxima. A shift box of radius m contains exactly (2m+1)³ listed triples. The fully expanded formula has Θ(n⁴) atomic equalities/inequalities in voxel count n. The exact voxel-code length yields a quartic upper bound in the number of input bits. |
| [Semantics and recognition](recognition-comparator.json) | Encoding and decoding of matrices, exact spatial coverage/packing and whole-tile action tests, bounded correction vectors, soundness for arbitrary tilings, exact equivalence for bounded crystals, and the two conditional unrestricted results. |

## The two directions

**From an assignment to a tiling.** A left-inverse matrix gives a genuine basis. Orthogonal matrices give rigid placements. For a rotation Q and basis B, the three integer column witnesses form a matrix M with QB=BM. Taking determinants gives det(M)=det(Q)=±1, so the integer map is a lattice automorphism. The action test chooses one permutation per placement and one shift for each entire tile; the universal test point comes after those choices. Disjoint interiors force the base representative to have the correct index and zero correction. The cover and pack tests then give a tile-transitive orbit. The determinant test supplies the required covolume. [Matrix decoding](IsohedralPolycube/MatrixDecoding.lean) · [Spatial clauses](IsohedralPolycube/SpatialSemantics.lean) · [Orbit reconstruction](IsohedralPolycube/MatrixReduction.lean)

**From a bounded crystal to an assignment.** Renumber the base representative as index zero and write the basis, inverse, linear isometries and translations into disjoint variable blocks. Norm bounds put all transported basis columns inside the enumerated box. Their action on entire representative tiles also has bounded correction vectors: the physical shift is at most 6004n in each coordinate, hence the integer vector is at most 180120n, inside the specified radius 200000n. The original crystal supplies coverage, packing, and all tested tile identities. [Matrix encoding](IsohedralPolycube/MatrixEncoding.lean) · [Bounding the geometry](IsohedralPolycube/FrameBounds.lean) · [Bounded corrections](IsohedralPolycube/Recognition.lean)

The syntactic growth bound counts repeated atom occurrences, including the finitely many permutations at each of the 48 branches. If n is the voxel count and m=(400000n+1)³, the coverage test alone contributes at least 6nm atoms. The manuscript further bounds the output encoding by O((L+1)⁵) bits for an L-bit input. This estimate is informal. The specified compiler still needs a polynomial-time bit-level implementation that handles rational constants and writes the full syntax. [Formula counts](IsohedralPolycube/FormulaSize.lean) · [Input code length](IsohedralPolycube/InputSize.lean)

## Remaining obligations for unrestricted polynomial-time recognition

| Hypothesis | Remaining proof |
| --- | --- |
| `FrameExtraction` | Extract a bounded crystal from an arbitrary isohedral tiling. This includes a rank-three translation lattice, at most 48 representatives, the covolume, and a suitable reduced basis. |
| `BoundedRealDecision` | Implement quantitative real decision for formulas with identifier ≤596, degree ≤3, and depth ≤597 with polynomial running time on the specified binary tape. |
| `CompilerBound` | Implement polynomial-time precomposition with the actual voxel-to-formula map, including the cost of rational coefficients, output length, and machine simulation. |

Only the first hypothesis occurs in the unrestricted geometric equivalence. All three occur in the polynomial-time theorem. The input promise requires a duplicate-free list of the cells of a nonempty face-connected polycube. The exposed-face input extension in the manuscript is informal. [Companion manuscript](paper/isohedral-polycubes.md)

## Verification status

The three independent statement modules import Mathlib. Together they contain 20 deliberate theorem placeholders. Their solution modules have draft proof terms with zero placeholders. Static checks compare the signatures, definition bodies, dependency lock and metadata schema. The semantic statement file occupies 606 lines, above Palomar’s 300-line advisory and within its 1,000-line limit. Lean compilation, Comparator and independent review are pending. [Project configuration](lakefile.toml) · [Formalization metadata](formalization.yaml)
