module

public import Mathlib

@[expose] public section

/-!
# Bounded lattice tests for tile-transitive polycube tilings

For prescribed Euclidean placements and a nonsingular translation basis, test the
half-open lattice cell and a bounded list of relative integer offsets. The first
theorem characterizes when the entire orbit covers space with disjoint interiors.
The second uses an explicit action on representatives to obtain transitivity.
The remaining statements justify strict-voxel intersection tests, bound radii and
coordinate boxes, and give a minimum length for translations in any packing.
-/
noncomputable section

namespace IsohedralPolycube

/-- The three Cartesian coordinate indices. -/
abbrev Axis := Fin 3
/-- Euclidean three-space with its usual distance. -/
abbrev V := EuclideanSpace ℝ Axis
/-- Integer triples serving as voxel centres or lattice coordinates. -/
abbrev Z3 := Axis → ℤ
/-- All bijective Euclidean isometries of three-space, including reflections. -/
abbrev Rigid := V ≃ᵢ V

/-- The closed axis-parallel unit cube centred at the integer point c. -/
def cube (c : Z3) : Set V := {x | ∀ k, |x k - (c k : ℝ)| ≤ 1/2}

/-- The arithmetic mean of the voxel centres. The empty set has mean zero by the field convention for
division by zero. -/
def centre (s : Finset Z3) : V := WithLp.toLp 2
  (fun k => (∑ c ∈ s, (c k : ℝ)) / (s.card : ℝ))

/-- The union of the closed unit voxels translated by the negative of their common centroid. -/
def shape (s : Finset Z3) : Set V := {x | ∃ c ∈ s, x + centre s ∈ cube c}

/-- Two lattice cells share a whole square face if their centres differ by one along exactly one
coordinate. -/
def adjacent (a b : Z3) : Prop := ∃ k : Axis,
  |a k - b k| = 1 ∧ ∀ j, j ≠ k → a j = b j

/-- A nonempty finite set of voxel centres connected by paths through shared faces. -/
structure Polycube where
  cells : Finset Z3
  nonempty : cells.Nonempty
  connected : ∀ a b : {z // z ∈ cells},
    Relation.ReflTransGen (fun x y : {z // z ∈ cells} => adjacent x.1 y.1) a b

/-- There is a covering family with pairwise disjoint interiors and distinguished tile P. For every
tile, a Euclidean symmetry permutes the whole family and sends P to that tile. -/
def HasIsohedralTiling (P : Set V) : Prop :=
  ∃ (I : Type) (T : I → Set V) (base : I), T base = P ∧
    (∀ x, ∃ i, x ∈ T i) ∧
    (∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))) ∧
    ∀ i, ∃ (g : Rigid) (σ : Equiv.Perm I), σ base = i ∧ ∀ j, g '' T j = T (σ j)

/-- The isometry sending each point x to x + v. -/
def slide (v : V) : Rigid := IsometryEquiv.addRight v

/-- The image of a point set under translation by v. -/
def translate (v : V) (T : Set V) : Set V := slide v '' T

/-- View an integer triple as a real Euclidean vector with the same coordinates. -/
def zvec (z : Z3) : V := WithLp.toLp 2 (fun k => (z k : ℝ))

/-- An invertible real lattice basis and q rigid placements of the prototile, one of which is
distinguished and equal to the identity. -/
structure Frame (q : ℕ) where
  basis : V ≃ₗ[ℝ] V
  move : Fin q → Rigid
  base : Fin q
  base_move : move base = IsometryEquiv.refl V

namespace Frame
variable {q : ℕ} (F : Frame q)

/-- The real translation vector with lattice-basis coordinates z. -/
def shift (z : Z3) := F.basis (zvec z)

/-- The half-open fundamental parallelepiped consisting of points whose coordinates in the supplied
basis belong to [0,1). -/
def cell : Set V := {x | ∀ k, 0 ≤ (F.basis.symm x) k ∧ (F.basis.symm x) k < 1}

/-- The image of the prototile under the i-th representative isometry. -/
def rep (P : Set V) (i : Fin q) := F.move i '' P

/-- The prescribed tile obtained by applying a representative isometry and then translating by the
given lattice vector. -/
def tile (P : Set V) (j : Fin q × Z3) := translate (F.shift j.2) (F.rep P j.1)

/-- Coordinate bounds of 2002n on the representatives and 2000n on the cell, together with a factor-30
bound on integer coordinates in terms of the largest physical shift coordinate. -/
structure Bounds (P : Set V) (n : ℕ) : Prop where
  rep_bound : ∀ i x, x ∈ F.rep P i → ∀ k, |x k| ≤ 2002 * (n : ℝ)
  cell_bound : ∀ x ∈ F.cell, ∀ k, |x k| ≤ 2000 * (n : ℝ)
  inverse_bound : ∀ z : Z3, ∀ r : ℝ, (∀ k, |F.shift z k| ≤ r) →
    ∀ k, |(z k : ℝ)| ≤ 30*r

/-- Each representative motion permutes representative indices and acts by an additive automorphism on
lattice shifts. An integer correction identifies each moved representative set with the translated
target. The base representative maps to the chosen one with zero correction. -/
structure ActionTable (P : Set V) where
  perm : Fin q → Equiv.Perm (Fin q)
  linear : Fin q → Z3 ≃+ Z3
  correction : Fin q → Fin q → Z3
  base_index : ∀ i, perm i F.base = i
  base_correction : ∀ i, correction i F.base = 0
  transport : ∀ i x z, F.move i (x + F.shift z) = F.move i x + F.shift (linear i z)
  rep_image : ∀ i j, F.move i '' F.rep P j =
    translate (F.shift (correction i j)) (F.rep P (perm i j))

end Frame

namespace Search

/-- All integers from −m through m in increasing order. -/
def boundedIntegers (m : ℕ) : List ℤ :=
  (List.range (2*m+1)).map fun j => (j : ℤ)-(m : ℤ)

/-- The Cartesian product of three copies of the integer interval [−m,m], enumerated as a list of
triples. -/
def shifts (m : ℕ) : List Z3 :=
  (boundedIntegers m).flatMap fun a => (boundedIntegers m).flatMap fun b =>
    (boundedIntegers m).map fun c => ![a,b,c]

/-- The union of the strict interiors of the unit voxels after centring the polycube. -/
def openVoxels (s : Finset Z3) : Set V :=
  {x | ∃ z ∈ s, ∀ k : Axis, |x k + (centre s) k - (z k : ℝ)| < 1/2}

end Search

/-- The cell is covered using the explicitly enumerated offsets. Each representative interior is
disjoint from the interiors of the listed translates, with only its identical index excluded. -/
def Frame.IndexedChecks {q : ℕ} (F : Frame q) (P : Set V) (n : ℕ) : Prop :=
  (∀ y ∈ F.cell, ∃ i, ∃ z ∈ Search.shifts (200000 * n), y ∈ F.tile P (i, z)) ∧
  (∀ i j, ∀ z ∈ Search.shifts (200000 * n), (i ≠ j ∨ z ≠ 0) →
    Disjoint (interior (F.rep P i)) (interior (F.tile P (j, z))))

/-- For a prescribed frame satisfying the coordinate bounds, the enumerated tests are equivalent to
global coverage and pairwise interior packing. -/
theorem Frame.indexedChecks_iff_cover_pack {q : ℕ} (F : Frame q) (P : Set V)
    (n : ℕ) (bounds : F.Bounds P n) :
    F.IndexedChecks P n ↔
      (∀ x, ∃ t, x ∈ F.tile P t) ∧
      (∀ t u, t ≠ u → Disjoint (interior (F.tile P t)) (interior (F.tile P u))) := by
  sorry

/-- For a supplied bounded frame with a compatible action on representatives, the enumerated local
tests yield a tile-transitive tiling. -/
theorem Frame.indexedChecks_isohedral {q : ℕ} (F : Frame q) (P : Set V)
    (n : ℕ) (bounds : F.Bounds P n) (action : F.ActionTable P)
    (checks : F.IndexedChecks P n) : HasIsohedralTiling P := by
  sorry

namespace Search

/-- For arbitrary rigid placements, disjointness of the open constituent voxel unions is equivalent to
disjointness of the interiors of the two whole polycubes. -/
theorem rigid_disjoint_openVoxels_iff (s t : Finset Z3) (g h : Rigid) :
    Disjoint (g '' openVoxels s) (h '' openVoxels t) ↔
      Disjoint (interior (g '' shape s)) (interior (h '' shape t)) := by
  sorry

end Search
/-- In a face-connected n-voxel union centred at the mean of its cell
centres, each point has Euclidean norm at most 2n. -/
theorem Polycube.shape_norm_le (P : Polycube) {x : V} (hx : x ∈ shape P.cells) :
    ‖x‖ ≤ 2*(P.cells.card : ℝ) := by
  sorry

/-- The two matrix Frobenius bounds and the bounds on representative origins
already imply every coordinate estimate needed for the finite shift search. -/
theorem Frame.bounds_of_frobenius {q : ℕ} (F : Frame q) (P : Polycube)
    (basis : (∑ j : Axis, ‖F.basis (EuclideanSpace.single j (1 : ℝ))‖^2) ≤ (1000*(P.cells.card : ℝ))^2)
    (inverse : (∑ j : Axis, ‖F.basis.symm (EuclideanSpace.single j (1 : ℝ))‖^2) ≤ 10^2)
    (moves : ∀ i, ‖F.move i 0‖ ≤ 2000*(P.cells.card : ℝ)) :
    F.Bounds (shape P.cells) P.cells.card := by
  sorry

/-- In any interior-disjoint packing, every nonzero translation that carries
the specified polycube to a member of the packing has length at least one.
The collection need not already have a lattice or a transitive symmetry group. -/
theorem tiling_translation_minimum (P : Polycube) {ι : Type*} (T : ι → Set V)
    (base : ι) (hb : T base = shape P.cells)
    (pack : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)))
    (v : V) (hv : v ≠ 0) (image : ∃ j, T j = translate v (T base)) : 1 ≤ ‖v‖ := by
  sorry

/-- An arbitrary isohedral tiling supplies a subgroup with finite sets of
bounded-displacement symmetries, a uniformly dense orbit, and no nonzero
translation shorter than one. The compact covering set is the closed ball
of radius twice the voxel count. -/
theorem isohedral_proper_cocompact_action (P : Polycube)
    (h : HasIsohedralTiling (shape P.cells)) :
    ∃ G : Subgroup Rigid,
      (∀ R : ℝ, {g : Rigid | g ∈ G ∧ ‖g 0‖ ≤ R}.Finite) ∧
      (∀ x : V, ∃ g ∈ G, dist x (g 0) ≤ 2*(P.cells.card : ℝ)) ∧
      (∀ v : V, v ≠ 0 → slide v ∈ G → 1 ≤ ‖v‖) ∧
      (∀ x : V, ∃ g ∈ G, x ∈ g '' shape P.cells) ∧
      (∀ g ∈ G, ∀ k ∈ G, g '' shape P.cells ≠ k '' shape P.cells →
        Disjoint (interior (g '' shape P.cells)) (interior (k '' shape P.cells)))  := by
  sorry

/-- In any full-rank lattice tiling by q representatives, the determinant of
the basis equals q times the volume of one polycube. This uses coverage and
disjoint interiors, without any norm, crystallographic symmetry or covolume
hypotheses. -/
theorem Frame.det_eq_of_cover_pack {q : ℕ} (F : Frame q) (P : Polycube)
    (covers : ∀ x, ∃ j, x ∈ F.tile (shape P.cells) j)
    (packs : ∀ u v, u ≠ v → Disjoint (interior (F.tile (shape P.cells) u))
      (interior (F.tile (shape P.cells) v))) :
    |LinearMap.det F.basis.toLinearMap| = (q*P.cells.card : ℕ)  := by
  sorry

/-- Starting with a group of tiling symmetries, a basis for its translations,
and a cover of the group by at most 48 translation cosets, construct the
finite frame, its action table and the indexed covering and packing. Tile
stabilizers may identify distinct group cosets. -/
theorem periodic_frame_of_translation_cosets (P : Polycube) (G : Subgroup Rigid)
    (B : V ≃ₗ[ℝ] V)
    (lattice : ∀ v : V, slide v ∈ G ↔ ∃ z : Z3, B (zvec z) = v)
    (cosets : ∃ r : Fin 48 → G, ∀ g : G, ∃ i z, g.val = slide (B (zvec z)) * (r i).val)
    (cover : ∀ x : V, ∃ g ∈ G, x ∈ g '' shape P.cells)
    (packing : ∀ g ∈ G, ∀ k ∈ G, g '' shape P.cells ≠ k '' shape P.cells →
      Disjoint (interior (g '' shape P.cells)) (interior (k '' shape P.cells))) :
    ∃ (q : ℕ) (F : Frame q), q ≤ 48 ∧ F.basis = B ∧
      Nonempty (F.ActionTable (shape P.cells)) ∧
      (∀ x, ∃ t, x ∈ F.tile (shape P.cells) t) ∧
      (∀ t u, t ≠ u → Disjoint (interior (F.tile (shape P.cells) t))
        (interior (F.tile (shape P.cells) u)))  := by
  sorry

end IsohedralPolycube
