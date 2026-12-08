module

public import IsohedralPolycube.MatrixReduction
public import IsohedralPolycube.PolycubeStabilizer

@[expose] public section
noncomputable section

namespace IsohedralPolycube
open Set

private theorem lin_add (g : Rigid) (x v : V) :
    g (x+v) = g x + g.toRealLinearIsometryEquiv v := by
  have h := g.toRealLinearIsometryEquiv.map_add x v
  simp only [IsometryEquiv.toRealLinearIsometryEquiv_apply] at h ⊢
  calc
    _ = ((g x - g 0) + (g v - g 0)) + g 0 := sub_eq_iff_eq_add.mp h
    _ = _ := by abel

private theorem lin_inverse (g : Rigid) (v : V) :
    g.symm.toRealLinearIsometryEquiv (g.toRealLinearIsometryEquiv v) = v := by
  have h := lin_add g.symm (g 0) (g.toRealLinearIsometryEquiv v)
  have h' := lin_add g 0 v
  rw [zero_add] at h'
  rw [← h',g.symm_apply_apply,g.symm_apply_apply,zero_add] at h
  exact h.symm

theorem Frame.shift_injective {q : ℕ} (F : Frame q) : Function.Injective F.shift := by
  intro z w e
  have ez : zvec z = zvec w := F.basis.injective e
  funext k
  have hk := congrArg (fun v : V => v k) ez
  change (z k : ℝ) = (w k : ℝ) at hk
  exact_mod_cast hk

/-- When the pure translations of a subgroup are precisely the given lattice,
every group element induces an additive automorphism of its integer coordinates. -/
theorem Frame.coordinate_action {q : ℕ} (F : Frame q) (G : Subgroup Rigid)
    (lattice : ∀ v : V, slide v ∈ G ↔ ∃ z, F.shift z = v) (g : G) :
    ∃ a : Z3 ≃+ Z3, ∀ x z, g.val (x+F.shift z) = g.val x + F.shift (a z) := by
  have normalized (k : G) (z : Z3) :
      ∃ w, F.shift w = k.val.toRealLinearIsometryEquiv (F.shift z) := by
    apply (lattice _).mp
    have eq : slide (k.val.toRealLinearIsometryEquiv (F.shift z)) =
        k.val * slide (F.shift z) * k.val⁻¹ := by
      apply IsometryEquiv.ext
      intro x
      change x + k.val.toRealLinearIsometryEquiv (F.shift z) =
        k.val (k.val.symm x + F.shift z)
      rw [lin_add, k.val.apply_symm_apply]
    rw [eq]
    exact G.mul_mem (G.mul_mem k.property ((lattice _).mpr ⟨z,rfl⟩)) (G.inv_mem k.property)
  choose a ha using normalized g
  choose b hb using normalized g⁻¹
  have inverse (z : Z3) : b (a z) = z := by
    apply F.shift_injective
    rw [hb,ha]
    exact lin_inverse g.val _
  have inverse' (z : Z3) : a (b z) = z := by
    apply F.shift_injective
    rw [ha,hb]
    exact lin_inverse g.val.symm _
  refine ⟨{ toFun := a, invFun := b, left_inv := inverse, right_inv := inverse',
            map_add' := ?_ },?_⟩
  · intro z w
    apply F.shift_injective
    calc
      F.shift (a (z+w)) = g.val.toRealLinearIsometryEquiv (F.shift z + F.shift w) := by
        rw [ha,F.shift_add]
      _ = F.shift (a z) + F.shift (a w) := by rw [map_add,ha z,ha w]
      _ = F.shift (a z+a w) := (F.shift_add _ _).symm
  · intro x z
    change g.val (x+F.shift z) = g.val x + F.shift (a z)
    rw [ha,lin_add]

private theorem image_translate {g : Rigid} {v w : V}
    (law : ∀ x, g (x+v) = g x + w) (S : Set V) :
    g '' translate v S = translate w (g '' S) := by
  ext x
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨g y,⟨y,hy,rfl⟩,(law y).symm⟩
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨y+v,⟨y,hy,rfl⟩,law y⟩

private theorem left_image {G : Subgroup Rigid} (g h : G) (P : Set V) :
    (g*h).val '' P = g.val '' (h.val '' P) := by
  change (fun x => g.val (h.val x)) '' P = _
  exact (Set.image_image g.val h.val P).symm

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
        (interior (F.tile (shape P.cells) u))) := by
  classical
  let A : Frame 1 := ⟨B,fun _ => IsometryEquiv.refl _,0,rfl⟩
  let tile (g : G) := g.val '' shape P.cells
  let R : Setoid G := {
    r := fun g k => ∃ z : Z3, tile g = translate (A.shift z) (tile k)
    iseqv := {
      refl := fun g => ⟨0,by simp⟩
      symm := by
        rintro g k ⟨z,h⟩
        refine ⟨-z,?_⟩
        rw [h,translate_twice,← A.shift_add,add_neg_cancel,A.shift_zero,translate_zero]
      trans := by
        rintro g k l ⟨z,h⟩ ⟨w,e⟩
        exact ⟨w+z,by rw [h,e,translate_twice,A.shift_add]⟩ } }
  let Q := Quotient R
  let cls : G → Q := Quotient.mk R
  have eqClass (g k : G) :
      cls g = cls k ↔ ∃ z : Z3, tile g = translate (A.shift z) (tile k) :=
    ⟨@Quotient.exact _ R g k,@Quotient.sound _ R g k⟩
  obtain ⟨r,hr⟩ := cosets
  have onto : Function.Surjective (fun i => cls (r i)) := by
    intro c
    obtain ⟨i,z,e⟩ := hr c.out
    refine ⟨i,Eq.trans ((eqClass _ _).mpr ⟨z,?_⟩).symm (Quotient.out_eq c)⟩
    change c.out.val '' _ = _
    rw [e]
    change (fun x => slide (A.shift z) ((r i).val x)) '' shape P.cells = _
    exact (Set.image_image (slide (A.shift z)) (r i).val (shape P.cells)).symm
  have labels : ∃ q : ℕ, q ≤ 48 ∧ Nonempty (Q ≃ Fin q) := by
    letI := Fintype.ofSurjective _ onto
    exact ⟨Fintype.card Q, by simpa using Fintype.card_le_of_surjective _ onto,
      ⟨Fintype.equivFin Q⟩⟩
  obtain ⟨q, small, ⟨e⟩⟩ := labels
  let b := e (cls 1)
  let rep (i : Fin q) : G := if i=b then 1 else (e.symm i).out
  have base : rep b = 1 := if_pos rfl
  have label (i : Fin q) : cls (rep i) = e.symm i := by
    by_cases h : i=b
    · subst i; rw [base]; exact (e.symm_apply_apply _).symm
    · exact (congrArg cls (if_neg h : rep i = _)).trans (Quotient.out_eq _)
  let F : Frame q := ⟨B,fun i => (rep i).val,b,by rw [base] <;> rfl⟩
  have frameTile (i : Fin q) (z : Z3) :
      F.tile (shape P.cells) (i, z) = translate (A.shift z) (tile (rep i)) := by
    unfold Frame.tile Frame.shift Frame.rep
    rfl
  have decoded (g : G) :
      ∃ z, tile g = F.tile (shape P.cells) (e (cls g),z) := by
    have heq := ((label (e (cls g))).trans (e.symm_apply_apply (cls g))).symm
    obtain ⟨z, hz⟩ := (eqClass g (rep (e (cls g)))).mp heq
    exact ⟨z, hz.trans (frameTile _ z).symm⟩
  have represented (i : Fin q) (z : Z3) :
      ∃ g : G, tile g = F.tile (shape P.cells) (i,z) := by
    let t : G := ⟨slide (A.shift z),(lattice _).mpr ⟨z,rfl⟩⟩
    exact ⟨t * rep i, (left_image t (rep i) _).trans (frameTile i z).symm⟩
  have linear (g : G) := A.coordinate_action G lattice g
  have respects (g k h : G) (hk : cls k = cls h) : cls (g*k) = cls (g*h) := by
    obtain ⟨z,hz⟩ := (eqClass _ _).mp hk
    obtain ⟨a,ha⟩ := linear g
    refine (eqClass _ _).mpr ⟨a z,?_⟩
    change (g*k).val '' _ = translate _ ((g*h).val '' _)
    rw [left_image,left_image]
    change g.val '' tile k = translate _ (g.val '' tile h)
    rw [hz,image_translate (fun x => ha x z)]
  have distinct : Function.Injective (F.tile (shape P.cells)) := by
    rintro ⟨i,z⟩ ⟨j,w⟩ eq
    rw [frameTile, frameTile] at eq
    have unshift := congrArg (translate (A.shift (-z))) eq
    simp only [translate_twice,← A.shift_add,add_neg_cancel,A.shift_zero,translate_zero] at unshift
    have qeq := (eqClass (rep i) (rep j)).mpr ⟨w+(-z),unshift⟩
    simp only [label] at qeq
    have ij : i = j := e.symm.injective qeq
    subst j
    let k := rep i
    obtain ⟨a,ha⟩ := linear k⁻¹
    have h0 : k.val.symm '' tile k = shape P.cells := by
      change k.val.symm '' (k.val '' shape P.cells) = shape P.cells
      rw [Set.image_image]
      simp
    have hu := congrArg (fun S => k.val.symm '' S) unshift
    change k.val.symm '' tile k = k.val.symm '' translate _ (tile k) at hu
    have hx (x : V) : k.val.symm (x + A.shift (w + -z)) =
        k.val.symm x + A.shift (a (w + -z)) := ha x (w + -z)
    rw [image_translate hx, h0] at hu
    have hv := translation_fixing_shape (P := P) hu.symm
    have hz := A.shift_injective (hv.trans A.shift_zero.symm)
    have hu' : w + -z = 0 := a.injective (hz.trans a.map_zero.symm)
    have zw : z = w := (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hu')).symm
    cases zw; rfl
  have packs (t u : Fin q × Z3) (h : t ≠ u) :
      Disjoint (interior (F.tile (shape P.cells) t)) (interior (F.tile (shape P.cells) u)) := by
    obtain ⟨g,hg⟩ := represented t.1 t.2
    obtain ⟨k,hk⟩ := represented u.1 u.2
    rw [← hg, ← hk]
    exact packing g.val g.property k.val k.property
      (fun eq => h (distinct (hg.symm.trans (eq.trans hk))))
  have images (i : Fin q) : ∃ σ : Equiv.Perm (Fin q), ∀ j, ∃ z : Z3,
      F.move i '' F.rep (shape P.cells) j = F.tile (shape P.cells) (σ j,z) := by
    let idx (j : Fin q) := e (cls (rep i * rep j))
    have inj : Function.Injective idx := by
      intro j l eq
      have c := respects (rep i)⁻¹ _ _ (e.injective eq)
      simp only [inv_mul_cancel_left] at c
      simp only [label] at c
      exact e.symm.injective c
    refine ⟨Equiv.ofBijective idx ⟨inj,Finite.surjective_of_injective inj⟩,?_⟩
    intro j
    obtain ⟨z,hz⟩ := decoded (rep i * rep j)
    exact ⟨z,(left_image (rep i) (rep j) _).symm.trans hz⟩
  refine ⟨q, F, small, rfl,
    action_of_images F P (fun i => linear (rep i)) packs images,?_,packs⟩
  intro x
  obtain ⟨g,hg,hx⟩ := cover x
  obtain ⟨z,hz⟩ := decoded ⟨g,hg⟩
  exact ⟨_,hz ▸ (show x ∈ tile ⟨g,hg⟩ from hx)⟩

end IsohedralPolycube
