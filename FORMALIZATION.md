# Lean draft and proof scope

The open recognition problem takes a nonempty face-connected polycube given as a duplicate-free list of integer voxel centres. It allows arbitrary Euclidean isometries, including reflections, and partial face contacts. The target asks for one binary Turing machine with a polynomial time bound in the encoded bit length, correct on every such input. Its exact Lean statement is the proposition `PolynomialIsohedralRecognition`. The manuscript proposes a proof. The draft provides proof terms for the following component results and an implication to the target.

| Comparator configuration | Theorems with draft proof terms | Mathematical content |
| --- | --- | --- |
| [Geometry](comparator.json) | `Frame.indexedChecks_iff_cover_pack`, `Frame.indexedChecks_isohedral` | For a prescribed lattice basis, rigid representatives and supplied bounds, coverage on the half-open cell and packing over offsets in the coordinate box of radius 200000n characterize global coverage and packing. A supplied action table gives transitivity. |
| [Geometry](comparator.json) | `Search.rigid_disjoint_openVoxels_iff` | For any two finite voxel unions and any two rigid placements, a pair of strict voxel interiors intersect exactly when the interiors of the whole sets intersect. Internal shared faces are allowed. |
| [Search encoding](search-comparator.json) | `Search.syntax_bounds`, `Search.shifts_length` | The constructed formula has maximum variable identifier at most 596, atomic polynomial degree at most 10 and quantifier depth at most 597. The length of the integer shift list is exactly (2m+1)³. |
| [Conditional recognition](recognition-comparator.json) | `sentence_correct_of_bridges`, `polynomialIsohedralRecognition_of_bridges` | The first theorem derives equivalence of formula truth and existence of a tiling from three geometric premises. The second derives the recognition target with two additional machine-complexity premises. |

All names in the table have the prefix `IsohedralPolycube.`. Coverage still quantifies over real points in the fundamental cell. The frame bounds and the transport equation for the action also contain universal hypotheses. A checked verifier for finite certificate data would need additional proofs interpreting those hypotheses. The finite shift bound counts integer offsets.

## What remains for unconditional recognition

| Lean proposition | Proof still needed |
| --- | --- |
| `FrameExtraction` | Extract a bounded translation lattice, at most 48 representatives, the covolume and a compatible action from an arbitrary isohedral tiling. This includes the crystallographic group and lattice-reduction arguments. |
| `BranchSoundness` | Construct an admissible frame, coordinate bounds, global action and local checks from a satisfying valuation for a branch. The closed/open membership and rigid voxel packing lemmas supply part of this step. |
| `BranchCompleteness` | Convert an extracted crystal into a satisfying valuation, with one representative permutation and a single integer correction valid on each entire tile. |
| `BoundedRealDecision` | Realize quantitative real decision for the specified bounded formulas as a polynomial-time machine on their binary encodings. |
| `CompilerBound` | Establish polynomial-time precomposition with the concrete voxel-to-formula map in the stated tape model, accounting for rational bit lengths, output length and simulation costs. |

These five propositions occur as hypotheses of the conditional theorems. Their definitions contain no proof assumptions or custom axioms. The [manuscript](paper/isohedral-polycubes.md) describes a route to each. The full result is a promise problem on valid voxel lists. The manuscript's extension to lists of exposed faces is informal.

## Checking the draft

The three statement modules import Mathlib independently. Each configuration uses `Solution.lean`, whose project imports lead to proof implementations independent of those statement modules. The intentional proof placeholders occur only in the three statement modules. Every Challenge definition has a mathematical docstring. The conditional recognition statement occupies 503 lines because it includes the search formula, input encodings and machine semantics. This exceeds Palomar’s 300-line advisory threshold and stays within its 1,000-line limit. The proof sources use Mathlib and ordinary Lean tactics. The project pins the Lean toolchain, Mathlib and transitive packages. [Lake configuration](lakefile.toml) · [Dependency lock](lake-manifest.json) · [Formalization metadata](formalization.yaml)

For a kernel check, run `lake build` with the pinned toolchain and run Comparator separately with each configuration above. Compilation, Comparator, and Palomar review are pending for this draft.
