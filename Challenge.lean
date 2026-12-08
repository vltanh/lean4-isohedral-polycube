module

public import Mathlib

@[expose] public section

/-!
# Bounded lattice tests for tile-transitive polycube tilings

For prescribed Euclidean placements and a nonsingular translation basis, test the
half-open lattice cell and a bounded list of relative integer offsets. The first
theorem characterizes when the entire orbit covers space with disjoint interiors.
The second uses an explicit action on representatives to obtain transitivity.
The final theorem justifies testing intersections of strict voxel interiors for
two rigid placements, even when adjacent closed voxels share a face.
-/
noncomputable section

namespace IsohedralPolycube

abbrev Axis := Fin 3
abbrev V := EuclideanSpace ℝ Axis
abbrev Z3 := Axis → ℤ
abbrev Rigid := V ≃ᵢ V

/-- Centred at the lattice points; closed cubes may touch on partial faces. -/
def cube (c : Z3) : Set V := {x | ∀ k, |x k - (c k : ℝ)| ≤ 1/2}

def centre (s : Finset Z3) : V := WithLp.toLp 2
  (fun k => (∑ c ∈ s, (c k : ℝ)) / (s.card : ℝ))

def shape (s : Finset Z3) : Set V := {x | ∃ c ∈ s, x + centre s ∈ cube c}

/-- One can move any base tile to the given placement of P, conjugating the whole
symmetry group. Transitivity from this base point is equivalent to pairwise
transitivity by composing a symmetry with the inverse of another. -/
def HasIsohedralTiling (P : Set V) : Prop :=
  ∃ (I : Type) (T : I → Set V) (base : I), T base = P ∧
    (∀ x, ∃ i, x ∈ T i) ∧
    (∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))) ∧
    ∀ i, ∃ (g : Rigid) (σ : Equiv.Perm I), σ base = i ∧ ∀ j, g '' T j = T (σ j)

/-- Addition of a vector as a bijective Euclidean isometry. -/
def slide (v : V) : Rigid := IsometryEquiv.addRight v

def translate (v : V) (T : Set V) : Set V := slide v '' T

def zvec (z : Z3) : V := WithLp.toLp 2 (fun k => (z k : ℝ))

/-- Lattice coordinates and rigid placements. The normalization bound is stated
for all real vectors. In the real formula it is a norm bound on the inverse matrix. -/
structure Frame (q : ℕ) where
  basis : V ≃ₗ[ℝ] V
  move : Fin q → Rigid
  base : Fin q
  base_move : move base = IsometryEquiv.refl V

namespace Frame
variable {q : ℕ} (F : Frame q)

def shift (z : Z3) := F.basis (zvec z)

def cell : Set V := {x | ∀ k, 0 ≤ (F.basis.symm x) k ∧ (F.basis.symm x) k < 1}

def rep (P : Set V) (i : Fin q) := F.move i '' P

def tile (P : Set V) (j : Fin q × Z3) := translate (F.shift j.2) (F.rep P j.1)

/-- Explicit conditions ensuring that only a polynomial-size box of lattice
coordinates can contribute. Using 30 on sup coordinates follows from the
Frobenius bound 10 for the inverse basis. -/
structure Bounds (P : Set V) (n : ℕ) : Prop where
  rep_bound : ∀ i x, x ∈ F.rep P i → ∀ k, |x k| ≤ 2002 * (n : ℝ)
  cell_bound : ∀ x ∈ F.cell, ∀ k, |x k| ≤ 2000 * (n : ℝ)
  inverse_bound : ∀ z : Z3, ∀ r : ℝ, (∀ k, |F.shift z k| ≤ r) →
    ∀ k, |(z k : ℝ)| ≤ 30*r

/-- The frame's finite coset multiplication table. Equality of representative
sets allows a stabilizer of the polycube and is strictly weaker than equality
of the representative isometries. -/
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

def boundedIntegers (m : ℕ) : List ℤ :=
  (List.range (2*m+1)).map fun j => (j : ℤ)-(m : ℤ)

/-- Explicit cartesian cube of integer offsets. -/
def shifts (m : ℕ) : List Z3 :=
  (boundedIntegers m).flatMap fun a => (boundedIntegers m).flatMap fun b =>
    (boundedIntegers m).map fun c => ![a,b,c]

/-- The strict test ranges over the union of open constituent cubes. -/
def openVoxels (s : Finset Z3) : Set V :=
  {x | ∃ z ∈ s, ∀ k : Axis, |x k + (centre s) k - (z k : ℝ)| < 1/2}

end Search

/-- Packing and coverage for the explicitly enumerated integer offsets.
The tested Euclidean points still range over their respective sets. -/
def Frame.IndexedChecks {q : ℕ} (F : Frame q) (P : Set V) (n : ℕ) : Prop :=
  (∀ y ∈ F.cell, ∃ i, ∃ z ∈ Search.shifts (200000 * n), y ∈ F.tile P (i, z)) ∧
  (∀ i j, ∀ z ∈ Search.shifts (200000 * n), (i ≠ j ∨ z ≠ 0) →
    Disjoint (interior (F.rep P i)) (interior (F.tile P (j, z))))

/-- Under explicit coordinate bounds, a prescribed lattice orbit tiles space
exactly when coverage and interior-packing tests pass on the stated shift list. -/
theorem Frame.indexedChecks_iff_cover_pack {q : ℕ} (F : Frame q) (P : Set V)
    (n : ℕ) (bounds : F.Bounds P n) :
    F.IndexedChecks P n ↔
      (∀ x, ∃ t, x ∈ F.tile P t) ∧
      (∀ t u, t ≠ u → Disjoint (interior (F.tile P t)) (interior (F.tile P u))) := by
  sorry

/-- When representative isometries act on the lattice and on the cosets as
specified by the action table, the bounded tests yield a tile-transitive tiling. -/
theorem Frame.indexedChecks_isohedral {q : ℕ} (F : Frame q) (P : Set V)
    (n : ℕ) (bounds : F.Bounds P n) (action : F.ActionTable P)
    (checks : F.IndexedChecks P n) : HasIsohedralTiling P := by
  sorry

namespace Search

/-- For two arbitrary rigid placements of centred voxel unions, absence of a common
point strictly inside constituent voxels is equivalent to disjoint interiors of the
whole polycubes. The voxel lists may differ. -/
theorem rigid_disjoint_openVoxels_iff (s t : Finset Z3) (g h : Rigid) :
    Disjoint (g '' openVoxels s) (h '' openVoxels t) ↔
      Disjoint (interior (g '' shape s)) (interior (h '' shape t)) := by
  sorry

end Search
end IsohedralPolycube
