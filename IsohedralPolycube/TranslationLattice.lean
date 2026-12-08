module

public import IsohedralPolycube.LatticeMinima

@[expose] public section
noncomputable section

namespace IsohedralPolycube
open Set Metric Module
open scoped InnerProductSpace

private def translations (G : Subgroup Rigid) : AddSubgroup V where
  carrier := {v | slide v ∈ G}
  zero_mem' := by
    have h : slide (0 : V) = 1 := IsometryEquiv.ext (fun x => by simp)
    change slide 0 ∈ G
    rw [h]
    exact G.one_mem
  add_mem' := by
    intro u v hu hv
    have h : slide (u+v) = slide u * slide v := by
      apply IsometryEquiv.ext
      intro x
      change x+(u+v) = (x+v)+u
      abel
    change slide (u+v) ∈ G
    rw [h]
    exact G.mul_mem hu hv
  neg_mem' := by
    intro v hv
    have h : slide (-v) = (slide v)⁻¹ := by
      apply IsometryEquiv.ext
      intro x
      apply (slide v).injective
      change (x + -v) + v = slide v ((slide v).symm x)
      rw [(slide v).apply_symm_apply]
      abel
    change slide (-v) ∈ G
    rw [h]
    exact G.inv_mem hv

private theorem discrete_translations (G : Subgroup Rigid)
    (proper : ∀ R : ℝ, {g : Rigid | g ∈ G ∧ ‖g 0‖ ≤ R}.Finite) :
    DiscreteTopology (translations G).toIntSubmodule := by
  let L := (translations G).toIntSubmodule
  let near := {x : L | x ≠ 0 ∧ ‖x‖ ≤ 1}
  have fin : near.Finite := by
    apply (proper 1).of_injOn (f := fun x : L => slide x.val)
    · intro x hx
      have hn := hx.2
      change ‖x.val‖ ≤ 1 at hn
      exact ⟨x.property, by simpa only [slide_apply, zero_add] using hn⟩
    · intro x _ y _ eq
      exact Subtype.ext (by simpa only [slide_apply,zero_add] using congrArg (fun g : Rigid => g 0) eq)
  apply discreteTopology_iff_isOpen_singleton_zero.mpr
  have eq : ({0} : Set L) = ball (0 : L) 1 \ near := by
    ext x
    constructor
    · rintro rfl
      exact ⟨mem_ball_self (by norm_num),fun h => h.1 rfl⟩
    · rintro ⟨hx,hn⟩
      change x = 0
      by_contra h
      have xsmall : ‖x‖ < 1 := by
        simpa only [mem_ball, dist_zero_right] using hx
      exact hn ⟨h, xsmall.le⟩
  rw [eq]
  exact isOpen_ball.sdiff fin.isClosed

/-- A relatively dense additive subgroup spans the ambient Euclidean space
over the reals. A line in the orthogonal complement would otherwise move
arbitrarily far away from the subgroup. -/
private theorem span_of_dense (L : Submodule ℤ V) (R : ℝ)
    (dense : ∀ x : V, ∃ v ∈ L, dist x v ≤ R) : Submodule.span ℝ (L : Set V) = ⊤ := by
  let S := Submodule.span ℝ (L : Set V)
  by_contra h
  have hn : Sᗮ ≠ ⊥ := fun eq => h (Submodule.orthogonal_eq_bot_iff.mp eq)
  obtain ⟨w, hw, hwn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have nw := norm_pos_iff.mpr hwn
  let t := (|R|+1)/‖w‖
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have n : ‖t • w‖ = |R|+1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
    dsimp [t]
    field_simp [nw.ne']
  obtain ⟨v,hv,hR⟩ := dense (t•w)
  have hinner : inner ℝ (t•w) v = 0 := by
    rw [real_inner_smul_left,(S.mem_orthogonal' _).mp hw v (Submodule.subset_span hv),mul_zero]
  have far : ‖t•w‖ ≤ ‖t•w - v‖ :=
    le_of_sq_le_sq (by
      rw [pow_two, pow_two, norm_sub_sq_eq_norm_sq_add_norm_sq_real hinner]
      nlinarith only [sq_nonneg ‖v‖])
      (norm_nonneg _)
  rw [dist_eq_norm] at hR
  linarith [le_abs_self R]

private theorem basis_for_translations (G : Subgroup Rigid)
    (proper : ∀ R : ℝ, {g : Rigid | g ∈ G ∧ ‖g 0‖ ≤ R}.Finite)
    (R : ℝ) (dense : ∀ x : V, ∃ v ∈ translations G, dist x v ≤ R) :
    ∃ B : V ≃ₗ[ℝ] V, ∀ v : V, slide v ∈ G ↔ v ∈ latticeVectors B := by
  let L := (translations G).toIntSubmodule
  letI : DiscreteTopology L := discrete_translations G proper
  letI : IsZLattice ℝ L := ⟨span_of_dense L R dense⟩
  letI : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  letI : Module.Free ℤ L := ZLattice.module_free ℝ L
  have rank : Module.finrank ℤ L = 3 := (ZLattice.rank ℝ L).trans (finrank_euclideanSpace_fin (𝕜 := ℝ))
  let b := Module.finBasisOfFinrankEq ℤ L rank
  let c := b.ofZLatticeBasis ℝ L
  let B := (WithLp.linearEquiv 2 ℝ (Axis → ℝ)).trans c.equivFun.symm
  have coord (z : Z3) : c.equivFun (B (zvec z)) = fun k => (z k : ℝ) :=
    c.equivFun.apply_symm_apply _
  refine ⟨B,fun v => ?_⟩
  change v ∈ L ↔ _
  rw [← b.ofZLatticeBasis_span ℝ L, c.mem_span_iff_repr_mem ℤ]
  constructor
  · intro hv
    choose z hz using hv
    refine ⟨z, c.equivFun.injective ?_⟩
    rw [coord]
    funext k
    exact hz k
  · rintro ⟨z,rfl⟩ k
    refine ⟨z k,?_⟩
    exact (congrFun (coord z) k).symm

/-- A properly discontinuous, cocompact Euclidean group with finitely many
linear parts has a rank-three translation lattice covered by the same coset representatives.
No lattice, basis estimates or tiling are supplied as input. -/
theorem translation_lattice_of_covering_linear_parts {ι : Type*} [Finite ι] [Nonempty ι]
    (G : Subgroup Rigid)
    (proper : ∀ R : ℝ, {g : Rigid | g ∈ G ∧ ‖g 0‖ ≤ R}.Finite)
    (dense : ∃ R : ℝ, ∀ x : V, ∃ g ∈ G, dist x (g 0) ≤ R)
    (linear : ∃ r : ι → G, ∀ g : G, ∃ i,
      g.val.toRealLinearIsometryEquiv = (r i).val.toRealLinearIsometryEquiv) :
    ∃ B : V ≃ₗ[ℝ] V,
      (∀ v : V, slide v ∈ G ↔ ∃ z : Z3, B (zvec z) = v) ∧
      (∃ r : ι → G, ∀ g : G, ∃ i z, g.val = slide (B (zvec z)) * (r i).val) := by
  classical
  obtain ⟨r,rep⟩ := linear
  have coset (g : G) : ∃ (i : ι) (v : V), slide v ∈ G ∧ g.val = slide v * (r i).val := by
    obtain ⟨i,hi⟩ := rep g
    let v := g.val 0 - (r i).val 0
    have eq : g.val = slide v * (r i).val := by
      apply IsometryEquiv.ext
      intro x
      have h := congrArg (fun Q : V ≃ₗᵢ[ℝ] V => Q x) hi
      simp only [IsometryEquiv.toRealLinearIsometryEquiv_apply] at h
      change g.val x = (r i).val x + (g.val 0 - (r i).val 0)
      rw [sub_eq_iff_eq_add.mp h]
      abel
    refine ⟨i,v,?_,eq⟩
    have he : slide v = g.val * (r i).val⁻¹ := by rw [eq]; group
    rw [he]
    exact G.mul_mem g.property (G.inv_mem (r i).property)
  obtain ⟨R,hR⟩ := dense
  obtain ⟨j,M⟩ := Finite.exists_max (fun i : ι => ‖(r i).val 0‖)
  have tdense (x : V) : ∃ v ∈ translations G, dist x v ≤ R+‖(r j).val 0‖ := by
    obtain ⟨g,hg,hd⟩ := hR x
    obtain ⟨i,v,hv,eq⟩ := coset ⟨g,hg⟩
    have d : dist (g 0) v = ‖(r i).val 0‖ := by
      change g = slide v * (r i).val at eq
      rw [eq]
      change dist ((r i).val 0 + v) v = _
      simp [dist_eq_norm]
    exact ⟨v,hv,(dist_triangle x (g 0) v).trans (add_le_add hd (d.le.trans (M i)))⟩
  obtain ⟨B,hB⟩ := basis_for_translations G proper _ tdense
  refine ⟨B,hB,r,fun g => ?_⟩
  obtain ⟨i,v,hv,eq⟩ := coset g
  obtain ⟨z,hz⟩ := (hB v).mp hv
  change B (zvec z) = v at hz
  exact ⟨i, z, by rw [hz]; exact eq⟩

/-- A properly discontinuous, cocompact Euclidean group with at most 48
linear parts has a rank-three translation lattice with at most 48 cosets.
No lattice, basis estimates or tiling are supplied as input. -/
theorem translation_lattice_of_linear_parts (G : Subgroup Rigid)
    (proper : ∀ R : ℝ, {g : Rigid | g ∈ G ∧ ‖g 0‖ ≤ R}.Finite)
    (dense : ∃ R : ℝ, ∀ x : V, ∃ g ∈ G, dist x (g 0) ≤ R)
    (linear : ∃ r : Fin 48 → G, ∀ g : G, ∃ i,
      g.val.toRealLinearIsometryEquiv = (r i).val.toRealLinearIsometryEquiv) :
    ∃ B : V ≃ₗ[ℝ] V,
      (∀ v : V, slide v ∈ G ↔ ∃ z : Z3, B (zvec z) = v) ∧
      (∃ r : Fin 48 → G, ∀ g : G, ∃ i z, g.val = slide (B (zvec z)) * (r i).val) :=
  translation_lattice_of_covering_linear_parts G proper dense linear

end IsohedralPolycube
