module

public import IsohedralPolycube.Recognition

@[expose] public section
noncomputable section

namespace IsohedralPolycube
namespace Frame

variable {q : ℕ} (F : Frame q)

private theorem shift_neg (z : Z3) : F.shift (-z) = -F.shift z := by
  simpa only [zero_sub, shift_zero] using F.shift_sub 0 z

/-- Change each representative independently by an integral lattice shift. -/
def reposition (d : Fin q → Z3) (hb : d F.base = 0) : Frame q where
  basis := F.basis
  base := F.base
  move i := (F.move i).trans (slide (F.shift (d i)))
  base_move := by
    apply IsometryEquiv.ext
    intro x
    change F.move F.base x + F.shift (d F.base) = x
    rw [F.base_move, hb, shift_zero, add_zero]
    rfl

private theorem reposition_tile (d : Fin q → Z3) (hb : d F.base = 0) (P : Set V)
    (i : Fin q) (z : Z3) :
    (F.reposition d hb).tile P (i,z) = F.tile P (i,d i+z) := by
  have hrep : (F.reposition d hb).rep P i = translate (F.shift (d i)) (F.rep P i) := by
    change (fun x => slide (F.shift (d i)) (F.move i x)) '' P =
      slide (F.shift (d i)) '' (F.move i '' P)
    rw [Set.image_image]
  change translate (F.shift z) ((F.reposition d hb).rep P i) = _
  rw [hrep, translate_twice, ← shift_add] <;> rfl

private theorem image_shift {P : Set V} (a : F.ActionTable P) (i : Fin q)
    (z : Z3) (S : Set V) :
    F.move i '' translate (F.shift z) S = translate (F.shift (a.linear i z)) (F.move i '' S) := by
  ext x
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨F.move i y,⟨y,hy,rfl⟩,(a.transport i y z).symm⟩
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨y+F.shift z,⟨y,hy,rfl⟩,a.transport i y z⟩

/-- Conjugating the coordinate formula for each representative leaves the
same permutation and integral linear part. The correction term records the
two new origins and the shift of the image representative. -/
def ActionTable.reposition {P : Set V} (a : F.ActionTable P)
    (d : Fin q → Z3) (hb : d F.base = 0) : (F.reposition d hb).ActionTable P where
  perm := a.perm
  linear := a.linear
  correction i j := a.correction i j + a.linear i (d j) + d i - d (a.perm i j)
  base_index := a.base_index
  base_correction i := by
    change a.correction i F.base + a.linear i (d F.base) + d i - d (a.perm i F.base) = 0
    simp [hb, a.base_index, a.base_correction]
  transport i x z := by
    change F.move i (x+F.shift z) + F.shift (d i) =
      (F.move i x + F.shift (d i)) + F.shift (a.linear i z)
    rw [a.transport]
    abel
  rep_image i j := by
    have moved (k : Fin q) (S : Set V) :
        (F.reposition d hb).move k '' S = translate (F.shift (d k)) (F.move k '' S) := by
      change (fun x => slide (F.shift (d k)) (F.move k x)) '' S =
        slide (F.shift (d k)) '' (F.move k '' S)
      rw [Set.image_image]
    have rep (k : Fin q) : (F.reposition d hb).rep P k =
        translate (F.shift (d k)) (F.rep P k) := moved k P
    rw [moved, rep, F.image_shift a, a.rep_image, rep, translate_twice,
      translate_twice, translate_twice]
    change translate _ _ = translate
      (F.shift (d (a.perm i j)) + F.shift (a.correction i j + a.linear i (d j) + d i - d (a.perm i j))) _
    simp only [shift_add, shift_sub]
    congr 1 <;> abel

/-- Any periodic transitive presentation obeying the determinant and basis
bounds can choose its representatives within the required translation
radius; the original representatives may be arbitrarily far away. -/
theorem exists_crystal_of_unbounded_representatives (P : Polycube)
    (small : q ≤ 48) (a : F.ActionTable (shape P.cells))
    (covers : ∀ x, ∃ j, x ∈ F.tile (shape P.cells) j)
    (packs : ∀ u v, u ≠ v → Disjoint (interior (F.tile (shape P.cells) u))
      (interior (F.tile (shape P.cells) v)))
    (det_eq : |LinearMap.det F.basis.toLinearMap| = (q*P.cells.card : ℕ))
    (basis : (∑ j : Axis, ‖F.basis (EuclideanSpace.single j (1 : ℝ))‖^2) ≤ (1000*(P.cells.card : ℝ))^2)
    (inverse : (∑ j : Axis, ‖F.basis.symm (EuclideanSpace.single j (1 : ℝ))‖^2) ≤ 10^2) :
    Nonempty (Crystal P) := by
  classical
  have chooseShift (i : Fin q) : ∃ z : Z3,
      F.move i 0 + F.shift z ∈ F.cell ∧ (i = F.base → z = 0) := by
    by_cases h : i = F.base
    · subst i
      refine ⟨0, ?_, fun _ => rfl⟩
      rw [F.base_move, F.shift_zero]
      change (0 : V) + 0 ∈ F.cell
      rw [add_zero]
      intro k
      simp
    · obtain ⟨w,hw⟩ := F.reduce_cell (F.move i 0)
      refine ⟨-w, ?_, fun eq => (h eq).elim⟩
      simpa only [F.shift_neg, ← sub_eq_add_neg] using hw
  choose d hd using chooseShift
  have hb : d F.base = 0 := (hd F.base).2 rfl
  let F' := F.reposition d hb
  refine ⟨⟨q, small, F', ActionTable.reposition F a d hb, ?_, ?_, det_eq, basis, inverse, ?_⟩⟩
  · intro x
    obtain ⟨⟨i,z⟩,h⟩ := covers x
    refine ⟨(i,z-d i), ?_⟩
    rw [show F'.tile (shape P.cells) (i,z-d i) = _ from F.reposition_tile d hb _ _ _]
    have hz : d i + (z - d i) = z := by abel
    rwa [hz]
  · rintro ⟨i,z⟩ ⟨j,w⟩ hne
    rw [show F'.tile (shape P.cells) (i,z) = _ from F.reposition_tile d hb _ _ _,
      show F'.tile (shape P.cells) (j,w) = _ from F.reposition_tile d hb _ _ _]
    apply packs
    rintro eq
    obtain he : i = j := congrArg Prod.fst eq
    subst j
    have hz : d i + z = d i + w := congrArg Prod.snd eq
    exact hne (by rw [add_left_cancel hz])
  · intro i
    have h := F.norm_le_of_mem_cell (hd i).1 (by positivity) basis
    change ‖F.move i 0 + F.shift (d i)‖ ≤ _
    linarith

end Frame
end IsohedralPolycube
