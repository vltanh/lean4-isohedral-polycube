# Lean formalization

The manuscript proves the recognition bound for an explicit face-connected polycube. The Lean project is an uncompiled proof draft. The entry theorem `IsohedralPolycube.polynomialIsohedralRecognition` quantifies over ordinary single-tape deterministic Turing machines, a polynomial step bound in the binary input length, and all valid voxel lists. The output bit decides existence of an isohedral Euclidean tiling. Reflection, off-grid alignment and partial-face contact are allowed by the tiling definition.

| File | Contents |
| --- | --- |
| `IsohedralPolycube/Geometry.lean` | Definition of Euclidean tilings, finite representatives, shift localization, action on all tile indices, packing and coverage. `Frame.sound` derives an infinite tile-transitive tiling from the local checks and action table. |
| `IsohedralPolycube/Sentence.lean` | Explicit syntax and semantics for the bounded real sentence. `branch` builds the basis, rigid motion, covering, packing, lattice preservation and coset action conditions. |
| `IsohedralPolycube/Recognition.lean` | Basis-length arithmetic, orbit-to-local implications, both directions of the recognition statement, a binary input encoding and a concrete Turing-machine step semantics. |

## Remaining Lean obligations

The following declarations contain `sorry`. Their mathematical arguments are in the manuscript. Other proof terms have not yet been elaborated and may need API or tactic changes.

- `extractFrame` needs the crystallographic orbit extraction, the point-group bound, volume accounting and the projected basis construction. `gramBounds` supplies the scalar bounds after the successive length inequalities.
- `decodeBranch` and `encodeBranch` connect the implemented formula syntax to Euclidean linear isometries, whole-tile equality and the bounded lattice shifts. The finite construction itself is explicit. The setwise action and finite-to-infinite geometry are separate proof terms.
- `sentence_bounds` needs the syntactic bounds on the generated formula. Its maximum variable index is 596, quantifier depth is at most 597, and the largest polynomial degree used is at most 10.
- `renegar` is the external real-algebraic decision theorem in the chosen bit-cost model. `precomposeCompiler` needs the polynomial-time Turing implementation of the explicit syntax builder and composition. Its large constants make this a complexity upper bound of theoretical interest.

With the pinned toolchain and dependencies available, `lake build` elaborates the package. A successful build with these six `sorry` declarations would check the surrounding proof terms while retaining the listed obligations.
