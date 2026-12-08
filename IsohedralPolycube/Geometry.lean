module

public import Mathlib

@[expose] public section

/-! The abstract and periodic tilings below take place in Euclidean three-space.
The cell, radius and lattice bounds are separated from the group-action proof.
The manuscript proposes geometric inputs to the frame-extraction argument. -/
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

def adjacent (a b : Z3) : Prop := ∃ k : Axis,
  |a k - b k| = 1 ∧ ∀ j, j ≠ k → a j = b j

structure Polycube where
  cells : Finset Z3
  nonempty : cells.Nonempty
  connected : ∀ a b : {z // z ∈ cells},
    Relation.ReflTransGen (fun x y : {z // z ∈ cells} => adjacent x.1 y.1) a b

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

@[simp] theorem slide_apply (v x : V) : slide v x = x + v := rfl

def translate (v : V) (T : Set V) : Set V := slide v '' T

@[simp] theorem translate_zero (T : Set V) : translate 0 T = T := by
  ext x
  simp [translate]

theorem translate_twice (v w : V) (T : Set V) :
    translate w (translate v T) = translate (v + w) T := by
  ext x
  simp only [translate, Set.mem_image, slide_apply]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, (add_assoc y v w).symm⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y+v, ⟨y, hy, rfl⟩, add_assoc y v w⟩

/-- A first-principles openness fact for translations, independent of tiling. -/
theorem interior_translate (v : V) (T : Set V) :
    interior (translate v T) = translate v (interior T) := by
  exact ((slide v).toHomeomorph.image_interior T).symm

/-- A lattice shift after a change of coset representatives acts by this permutation. -/
def permuteIndices {q : ℕ} (π : Equiv.Perm (Fin q)) (a : Z3 ≃+ Z3)
    (d : Fin q → Z3) : Equiv.Perm (Fin q × Z3) where
  toFun p := (π p.1, a p.2 + d p.1)
  invFun p := (π.symm p.1, a.symm (p.2 - d (π.symm p.1)))
  left_inv := by rintro ⟨i,z⟩; simp
  right_inv := by rintro ⟨i,z⟩; simp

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

@[simp] theorem shift_add (u v : Z3) : F.shift (u+v) = F.shift u + F.shift v := by
  have h : zvec (u+v) = zvec u + zvec v := by ext k; simp [zvec]
  simp [shift, h]

@[simp] theorem shift_zero : F.shift 0 = 0 := by
  have h : zvec 0 = 0 := by ext k; simp [zvec]
  simp [shift, h]

@[simp] theorem shift_sub (u v : Z3) : F.shift (u-v) = F.shift u - F.shift v := by
  have h : zvec (u-v) = zvec u - zvec v := by ext k; simp [zvec]
  simp [shift, h]

def cell : Set V := {x | ∀ k, 0 ≤ (F.basis.symm x) k ∧ (F.basis.symm x) k < 1}

theorem reduce_cell (x : V) : ∃ z : Z3, x - F.shift z ∈ F.cell := by
  let z : Z3 := fun k => ⌊(F.basis.symm x) k⌋
  refine ⟨z, ?_⟩
  intro k
  have h : F.basis.symm (x - F.shift z) = F.basis.symm x - zvec z := by simp [shift]
  rw [h]
  change 0 ≤ (F.basis.symm x) k - ((z k : ℤ) : ℝ) ∧ _
  constructor
  · exact sub_nonneg.mpr (Int.floor_le _)
  · change (F.basis.symm x) k - (⌊(F.basis.symm x) k⌋ : ℝ) < 1
    linarith [Int.lt_floor_add_one ((F.basis.symm x) k)]

def rep (P : Set V) (i : Fin q) := F.move i '' P

def tile (P : Set V) (j : Fin q × Z3) := translate (F.shift j.2) (F.rep P j.1)

def Small (n : ℕ) (z : Z3) : Prop := ∀ k, |(z k : ℝ)| ≤ 200000 * (n : ℝ)

/-- Explicit conditions ensuring that only a polynomial-size box of lattice
coordinates can contribute. Using 30 on sup coordinates follows from the
Frobenius bound 10 for the inverse basis. -/
structure Bounds (P : Set V) (n : ℕ) : Prop where
  rep_bound : ∀ i x, x ∈ F.rep P i → ∀ k, |x k| ≤ 2002 * (n : ℝ)
  cell_bound : ∀ x ∈ F.cell, ∀ k, |x k| ≤ 2000 * (n : ℝ)
  inverse_bound : ∀ z : Z3, ∀ r : ℝ, (∀ k, |F.shift z k| ≤ r) →
    ∀ k, |(z k : ℝ)| ≤ 30*r

/-- If a point with bounded coordinates meets a translated tile, its translate
is in the enumerated box. This also applies to intersections of two tiles. -/
theorem localize {P n} (h : F.Bounds P n) {i z x}
    (hx : ∀ k, |x k| ≤ 2002*(n : ℝ))
    (ht : x ∈ F.tile P (i,z)) : Small n z := by
  obtain ⟨y, hy, e⟩ := ht
  change y + F.shift z = x at e
  have hz : F.shift z = x-y := by rw [← e]; abel
  intro k
  have hn := h.inverse_bound z (4004*(n : ℝ)) (by
    intro a
    rw [hz]
    change |x a - y a| ≤ _
    exact (abs_sub_le (x a) 0 (y a)).trans (by
      simp only [sub_zero, zero_sub, abs_neg]
      linarith [hx a, h.rep_bound i y hy a])) k
  linarith [Nat.cast_nonneg (α := ℝ) n]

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

/-- Moving by a representative isometry and then a lattice translation realizes
a permutation of every tile of the infinite tiling. -/
theorem acts {P} (a : F.ActionTable P) (i : Fin q) (w : Z3) :
    ∃ (g : Rigid) (σ : Equiv.Perm (Fin q × Z3)), σ (F.base,0) = (i,w) ∧
      ∀ j, g '' F.tile P j = F.tile P (σ j) := by
  let g := (F.move i).trans (slide (F.shift w))
  let σ := permuteIndices (a.perm i) (a.linear i) (fun j => a.correction i j+w)
  refine ⟨g, σ, ?_, ?_⟩
  · simp [σ, permuteIndices, a.base_index, a.base_correction]
  · rintro ⟨j,z⟩
    have hi : F.move i '' F.tile P (j,z) =
        translate (F.shift (a.linear i z)) (F.move i '' F.rep P j) := by
      ext x
      change (∃ v ∈ translate (F.shift z) (F.rep P j), F.move i v = x) ↔ _
      constructor
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨F.move i v, ⟨v,hv,rfl⟩, (a.transport i v z).symm⟩
      · rintro ⟨_, ⟨v,hv,rfl⟩, rfl⟩
        exact ⟨v + F.shift z, ⟨v,hv,rfl⟩, a.transport i v z⟩
    change (slide (F.shift w) ∘ F.move i) '' F.tile P (j,z) = _
    rw [Set.image_comp, hi, a.rep_image]
    change translate (F.shift w) (translate _ (translate _ _)) = _
    rw [translate_twice, translate_twice]
    change translate _ _ = translate (F.shift (a.linear i z + (a.correction i j+w))) _
    simp only [shift_add]
    congr 1 <;> abel

structure LocalChecks (P : Set V) (n : ℕ) : Prop where
  cover : ∀ y ∈ F.cell, ∃ i z, Small n z ∧ y ∈ F.tile P (i,z)
  pack : ∀ i j z, Small n z → (i ≠ j ∨ z ≠ 0) →
    Disjoint (interior (F.rep P i)) (interior (F.tile P (j,z)))

theorem global_cover {P n} (h : F.LocalChecks P n) (x : V) :
    ∃ a, x ∈ F.tile P a := by
  obtain ⟨k,hk⟩ := F.reduce_cell x
  obtain ⟨i,z,_,y,hy,he⟩ := h.cover _ hk
  change y + F.shift z = x - F.shift k at he
  refine ⟨(i,z+k), y, hy, ?_⟩
  change y + F.shift (z+k) = x
  rw [F.shift_add, ← add_assoc, he]; abel

theorem global_pack {P n} (b : F.Bounds P n) (h : F.LocalChecks P n)
    {a a' : Fin q × Z3} (hne : a ≠ a') :
    Disjoint (interior (F.tile P a)) (interior (F.tile P a')) := by
  rcases a with ⟨i,u⟩; rcases a' with ⟨j,v⟩
  apply Set.disjoint_left.mpr
  intro x hi hj
  change x ∈ interior (translate _ _) at hi hj
  rw [interior_translate] at hi hj
  obtain ⟨y,hy,he⟩ := hi
  obtain ⟨y',hy',he'⟩ := hj
  change y + F.shift u = x at he
  change y' + F.shift v = x at he'
  have e : y' + F.shift (v-u) = y := by
    rw [F.shift_sub, ← add_sub_assoc, he', ← he]
    abel
  have hmem : y ∈ interior (F.tile P (j,v-u)) := by
    change y ∈ interior (translate _ _)
    rw [interior_translate]
    exact ⟨y',hy',e⟩
  have hz := F.localize b (b.rep_bound i y (interior_subset hy)) (interior_subset hmem)
  have hd : i ≠ j ∨ v-u ≠ 0 := by
    by_contra! hbad
    obtain ⟨rfl, heq⟩ := hbad
    exact hne (by rw [sub_eq_zero.mp heq])
  exact Set.disjoint_left.mp (h.pack i j _ hz hd) hy hmem

/-- For the prescribed orbit of a frame, testing coverage in one cell and
packing at bounded relative offsets is equivalent to covering every point and
packing all distinct translates. The bounds and the lattice are supplied. -/
theorem localChecks_iff_cover_pack {P : Set V} {n : ℕ} (b : F.Bounds P n) :
    F.LocalChecks P n ↔
      (∀ x, ∃ t, x ∈ F.tile P t) ∧
      (∀ t u, t ≠ u → Disjoint (interior (F.tile P t)) (interior (F.tile P u))) := by
  constructor
  · intro h
    exact ⟨F.global_cover h, fun _ _ hne => F.global_pack b h hne⟩
  · rintro ⟨hcover, hpack⟩
    constructor
    · intro y hy
      obtain ⟨⟨i, z⟩, ht⟩ := hcover y
      have hy' : ∀ k, |y k| ≤ 2002 * (n : ℝ) := by
        intro k
        linarith [b.cell_bound y hy k, Nat.cast_nonneg (α := ℝ) n]
      exact ⟨i, z, F.localize b hy' ht, ht⟩
    · intro i j z _ hij
      have hne : (i, (0 : Z3)) ≠ (j, z) := by
        intro e
        have hi := congrArg Prod.fst e
        have hz := congrArg Prod.snd e
        exact hij.elim (fun h => h hi) (fun h => h hz.symm)
      simpa [tile] using hpack (i, 0) (j, z) hne

theorem sound {P n} (b : F.Bounds P n) (a : F.ActionTable P)
    (h : F.LocalChecks P n) : HasIsohedralTiling P := by
  refine ⟨Fin q × Z3, F.tile P, (F.base,0), ?_, F.global_cover h,
    fun _ _ hne => F.global_pack b h hne, ?_⟩
  · simp [tile, rep, F.base_move]
  · rintro ⟨i,w⟩; exact F.acts a i w

end Frame
end IsohedralPolycube
