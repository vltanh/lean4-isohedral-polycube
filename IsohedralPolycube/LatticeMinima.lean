module

public import IsohedralPolycube.Geometry

@[expose] public section
noncomputable section

namespace IsohedralPolycube
open Set

def latticeColumn (B : V ≃ₗ[ℝ] V) (i : Axis) : V :=
  B (EuclideanSpace.single i (1 : ℝ))

def latticeVectors (B : V ≃ₗ[ℝ] V) : Set V := Set.range (fun z : Z3 => B (zvec z))

def projectionCoeff (u x : V) : ℝ := inner ℝ u x / ‖u‖^2

def projectAway (u x : V) : V := x - projectionCoeff u x • u

private theorem coeff_add_smul (u x y : V) (t : ℝ) :
    projectionCoeff u (x+t•y) = projectionCoeff u x + t*projectionCoeff u y := by
  simp only [projectionCoeff,inner_add_right,real_inner_smul_right]
  ring

private theorem coeff_self {u : V} (hu : u ≠ 0) : projectionCoeff u u = 1 := by
  simp [projectionCoeff,real_inner_self_eq_norm_sq,hu]

private theorem away_add_smul (u x y : V) (t : ℝ) :
    projectAway u (x+t•y) = projectAway u x + t • projectAway u y := by
  simp only [projectAway,coeff_add_smul]
  module

private theorem away_self {u : V} (hu : u ≠ 0) : projectAway u u = 0 := by
  simp [projectAway,coeff_self hu]

private theorem col_nonzero (B : V ≃ₗ[ℝ] V) (i : Axis) : latticeColumn B i ≠ 0 := by
  intro hz
  have e := B.injective (hz.trans B.map_zero.symm)
  have hi := congrArg (fun x : V => x i) e
  simpa [EuclideanSpace.single_apply] using hi

private theorem projected_col_nonzero (B : V ≃ₗ[ℝ] V) :
    projectAway (latticeColumn B 0) (latticeColumn B 1) ≠ 0 := by
  intro hz
  let t := projectionCoeff (latticeColumn B 0) (latticeColumn B 1)
  have e : B (EuclideanSpace.single 1 (1 : ℝ)) = t • B (EuclideanSpace.single 0 (1 : ℝ)) :=
    sub_eq_zero.mp hz
  rw [← B.map_smul] at e
  have he := congrArg (fun x : V => x 1) (B.injective e)
  norm_num [EuclideanSpace.single_apply] at he

private theorem col_mem (B : V ≃ₗ[ℝ] V) (i : Axis) : latticeColumn B i ∈ latticeVectors B := by
  refine ⟨fun k => if k=i then 1 else 0, congrArg B ?_⟩
  ext k
  by_cases h : k=i <;> simp [zvec,EuclideanSpace.single_apply,h,eq_comm]

private theorem finite_lattice_ball (B : V ≃ₗ[ℝ] V) (R : ℝ) :
    {x ∈ latticeVectors B | ‖x‖ ≤ R}.Finite := by
  let inv := B.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let K : ℤ := ⌈‖inv‖ * |R|⌉
  let box := Set.univ.pi (fun _ : Axis => Set.Icc (-K) K)
  have fin : box.Finite := Set.Finite.pi (fun _ => Set.finite_Icc _ _)
  apply (fin.image (fun z : Z3 => B (zvec z))).subset
  rintro _ ⟨⟨z,rfl⟩,hz⟩
  refine ⟨z, ?_,rfl⟩
  intro i _
  have h := inv.le_opNorm_of_le (hz.trans (le_abs_self _))
  have he : inv (B (zvec z)) = zvec z := B.symm_apply_apply _
  rw [he] at h
  have c : |(z i : ℝ)| ≤ ‖zvec z‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (zvec z) i
  have b : |(z i : ℝ)| ≤ (K : ℝ) := (c.trans h).trans (Int.le_ceil _)
  exact_mod_cast abs_le.mp b

/-- Change one column by adding an integer multiple of a different column. -/
private def shear (i j : Axis) (h : i ≠ j) (m : ℤ) : V ≃ₗ[ℝ] V :=
  LinearEquiv.transvection (f := PiLp.projₗ (𝕜 := ℝ) 2 (β := fun _ : Axis => ℝ) j)
    (v := (m : ℝ) • EuclideanSpace.single i (1 : ℝ))
    (by change (m : ℝ) * (EuclideanSpace.single i (1 : ℝ)) j = 0
        simp [EuclideanSpace.single_apply,h,Ne.symm h])

private theorem shear_col (B : V ≃ₗ[ℝ] V) (i j : Axis) (h : i ≠ j) (m : ℤ) (k : Axis) :
    latticeColumn ((shear i j h m).trans B) k =
      if k=j then latticeColumn B k + (m : ℝ) • latticeColumn B i else latticeColumn B k := by
  by_cases eq : k = j
  · subst k
    simp [latticeColumn,shear,LinearEquiv.transvection.apply,EuclideanSpace.single_apply,PiLp.projₗ_apply]
  · simp [latticeColumn,shear,LinearEquiv.transvection.apply,EuclideanSpace.single_apply,PiLp.projₗ_apply,eq,Ne.symm eq]

private theorem shear_lattice (B : V ≃ₗ[ℝ] V) (i j : Axis) (h : i ≠ j) (m : ℤ) :
    latticeVectors ((shear i j h m).trans B) = latticeVectors B := by
  let changeZ (n : ℤ) (z : Z3) : Z3 := fun k => z k + if k=i then n*z j else 0
  have act (z : Z3) : shear i j h m (zvec z) = zvec (changeZ m z) := by
    ext k
    by_cases hi : k=i
    · subst k
      simp [shear,LinearEquiv.transvection.apply,EuclideanSpace.single_apply,zvec,changeZ,PiLp.projₗ_apply]
      <;> ring
    · simp [shear,LinearEquiv.transvection.apply,EuclideanSpace.single_apply,zvec,changeZ,
          PiLp.projₗ_apply,hi,Ne.symm hi]
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨changeZ m z,(congrArg B (act z)).symm⟩
  · rintro ⟨z,rfl⟩
    refine ⟨changeZ (-m) z, ?_⟩
    change B (shear i j h m _) = _
    rw [act]
    apply congrArg B
    apply congrArg zvec
    funext k
    by_cases hi : k=i <;> simp [changeZ,hi,h,Ne.symm h] <;> ring

private def permuteColumns (B : V ≃ₗ[ℝ] V) (π : Equiv.Perm Axis) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π).toLinearEquiv.trans B

private theorem permuted_col (B : V ≃ₗ[ℝ] V) (π : Equiv.Perm Axis) (i : Axis) :
    latticeColumn (permuteColumns B π) i = latticeColumn B (π i) := by
  change B (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π (PiLp.single 2 i (1 : ℝ))) = _
  rw [LinearIsometryEquiv.piLpCongrLeft_single] <;> rfl

private theorem permuted_lattice (B : V ≃ₗ[ℝ] V) (π : Equiv.Perm Axis) :
    latticeVectors (permuteColumns B π) = latticeVectors B := by
  have h (z : Z3) : permuteColumns B π (zvec z) = B (zvec (fun k => z (π.symm k))) := by
    rfl
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨_,(h z).symm⟩
  · rintro ⟨z,rfl⟩
    refine ⟨fun k => z (π k), ?_⟩
    simp only [h,π.apply_symm_apply]

/-- Minimize on a discrete set by cutting off at one witness, provided every
point below the cutoff has an equally good representative in a single ball. -/
private theorem minimize_representatives (B : V ≃ₗ[ℝ] V) (S : Set V) (f : V → ℝ)
    (inside : S ⊆ latticeVectors B) (x : V) (hx : x ∈ S) (R : ℝ)
    (reduce : ∀ y ∈ S, f y ≤ f x → ∃ v ∈ S, ‖v‖ ≤ R ∧ f v = f y) :
    ∃ v ∈ S, ∀ y ∈ S, f v ≤ f y := by
  classical
  let K := {v ∈ S | ‖v‖ ≤ R}
  have fin : K.Finite := (finite_lattice_ball B R).subset (fun y h => ⟨inside h.1,h.2⟩)
  obtain ⟨x',hh,hr,hf⟩ := reduce x hx le_rfl
  letI : Finite K := fin.to_subtype
  letI : Nonempty K := ⟨⟨x',hh,hr⟩⟩
  obtain ⟨v,hv⟩ := Finite.exists_min (fun t : K => f t.val)
  refine ⟨v.val,v.property.1,?_⟩
  intro y hy
  by_cases h : f y ≤ f x
  · obtain ⟨w,hS,hw,he⟩ := reduce y hy h
    exact (hv ⟨w,hS,hw⟩).trans_eq he
  · exact ((hv ⟨x',hh,hr⟩).trans_eq hf).trans (le_of_not_ge h)

/-- Minimize the first column length; among bases with that first column,
minimize the length of the second column after orthogonal projection. -/
private theorem minimizing_basis (A : V ≃ₗ[ℝ] V) :
    ∃ B : V ≃ₗ[ℝ] V, latticeVectors B = latticeVectors A ∧
      (∀ C : V ≃ₗ[ℝ] V, latticeVectors C = latticeVectors A →
        ‖latticeColumn B 0‖ ≤ ‖latticeColumn C 0‖) ∧
      (∀ C : V ≃ₗ[ℝ] V, latticeVectors C = latticeVectors A → latticeColumn C 0 = latticeColumn B 0 →
        ‖projectAway (latticeColumn B 0) (latticeColumn B 1)‖ ≤
        ‖projectAway (latticeColumn B 0) (latticeColumn C 1)‖) := by
  let first := {x | ∃ B : V ≃ₗ[ℝ] V, latticeVectors B = latticeVectors A ∧ latticeColumn B 0 = x}
  have inL : first ⊆ latticeVectors A := by
    rintro _ ⟨B,h,rfl⟩
    exact h ▸ col_mem B 0
  obtain ⟨u,⟨B₁,hB₁,hu₁⟩,least₁⟩ := minimize_representatives A first (fun x => ‖x‖) inL
    (latticeColumn A 0) ⟨A,rfl,rfl⟩ ‖latticeColumn A 0‖ (fun y hy h => ⟨y,hy,h,rfl⟩)
  have hu : u ≠ 0 := hu₁ ▸ col_nonzero B₁ 0
  let second := {x | ∃ B : V ≃ₗ[ℝ] V, latticeVectors B = latticeVectors A ∧ latticeColumn B 0 = u ∧ latticeColumn B 1 = x}
  have inL₂ : second ⊆ latticeVectors A := by
    rintro _ ⟨B,h,_,rfl⟩
    exact h ▸ col_mem B 1
  let objective (x : V) := ‖projectAway u x‖
  let start := latticeColumn B₁ 1
  have reduce (y : V) (hy : y ∈ second) (h : objective y ≤ objective start) :
      ∃ v ∈ second, ‖v‖ ≤ objective start + (1/2)*‖u‖ ∧ objective v = objective y := by
    obtain ⟨D,hD,h₀,h₁⟩ := hy
    let k := round (projectionCoeff u y)
    let E := (shear 0 1 (by decide) (-k)).trans D
    let v := y + ((-k : ℤ) : ℝ) • u
    have vcol : latticeColumn E 1 = v := by simp [E,shear_col,h₀,h₁,v]
    refine ⟨v,⟨E,(shear_lattice _ _ _ _ _).trans hD,by simpa [E,shear_col] using h₀,vcol⟩,?_,?_⟩
    · have eq : v = projectAway u y + (projectionCoeff u y - (k : ℝ)) • u := by
        simp only [v,Int.cast_neg,projectAway]
        module
      rw [eq]
      calc
        _ ≤ ‖projectAway u y‖ + ‖(projectionCoeff u y - (k : ℝ)) • u‖ := norm_add_le _ _
        _ ≤ _ := by
          rw [norm_smul,Real.norm_eq_abs]
          exact add_le_add h (mul_le_mul_of_nonneg_right (abs_sub_round _) (norm_nonneg _))
    · simp [objective,v,away_add_smul,away_self hu]
  obtain ⟨v,⟨B,hB,h₀,h₁⟩,least₂⟩ := minimize_representatives A second objective inL₂
    start ⟨B₁,hB₁,hu₁,rfl⟩ _ reduce
  refine ⟨B,hB,?_,?_⟩
  · intro C hC
    rw [h₀]
    exact least₁ _ ⟨C,hC,rfl⟩
  · intro C hC e
    rw [h₀,h₁]
    exact least₂ _ ⟨C,hC,e.trans h₀,rfl⟩

private def roundedMultiple (u x : V) : ℤ := -round (projectionCoeff u x)

private theorem round_coeff {u : V} (hu : u ≠ 0) (x : V) :
    |projectionCoeff u (x + ((roundedMultiple u x : ℤ) : ℝ) • u)| ≤ 1/2 := by
  rw [coeff_add_smul, coeff_self hu]
  simpa only [roundedMultiple,Int.cast_neg,mul_one,sub_eq_add_neg] using abs_sub_round (projectionCoeff u x)

/-- Every real basis of a full integer lattice can be changed to a basis
of the same lattice with successively shortest projected columns and
Gram–Schmidt coefficients of absolute value at most one half. -/
theorem exists_reduced_lattice_columns (A : V ≃ₗ[ℝ] V) :
    ∃ B : V ≃ₗ[ℝ] V, latticeVectors B = latticeVectors A ∧
      (let u := latticeColumn B 0
       let v := latticeColumn B 1
       let w := latticeColumn B 2
       ‖u‖ ≤ ‖v‖ ∧ ‖projectAway u v‖ ≤ ‖projectAway u w‖ ∧
       |projectionCoeff u v| ≤ 1/2 ∧ |projectionCoeff u w| ≤ 1/2 ∧
       |projectionCoeff (projectAway u v) (projectAway u w)| ≤ 1/2) := by
  obtain ⟨D,hD,first,second⟩ := minimizing_basis A
  let u := latticeColumn D 0
  let v := latticeColumn D 1
  let w := latticeColumn D 2
  let a := roundedMultiple u v
  let v' := v + (a : ℝ) • u
  let k := roundedMultiple (projectAway u v) (projectAway u w)
  let w' := w + (k : ℝ) • v'
  let t := roundedMultiple u w'
  let w'' := w' + (t : ℝ) • u
  let B₁ := (shear 0 1 (by decide) a).trans D
  let B₂ := (shear 1 2 (by decide) k).trans B₁
  let B := (shear 0 2 (by decide) t).trans B₂
  have hB : latticeVectors B = latticeVectors A :=
    (shear_lattice _ _ _ _ _).trans ((shear_lattice _ _ _ _ _).trans
      ((shear_lattice _ _ _ _ _).trans hD))
  have eu : latticeColumn B 0 = u := by simp [B,B₂,B₁,shear_col,u]
  have ev : latticeColumn B 1 = v' := by simp [B,B₂,B₁,shear_col,v',u,v]
  have ew : latticeColumn B 2 = w'' := by simp [B,B₂,B₁,shear_col,w'',w',v',u,v,w]
  have hu : u ≠ 0 := col_nonzero D 0
  have hv : projectAway u v ≠ 0 := projected_col_nonzero D
  have pv : projectAway u v' = projectAway u v := by simp [v',away_add_smul,away_self hu]
  have pw : projectAway u w'' = projectAway u w + (k : ℝ) • projectAway u v := by
    simp [w'',w',away_add_smul,away_self hu,pv]
  refine ⟨B,hB,?_⟩
  dsimp only
  rw [eu,ev,ew]
  refine ⟨?_, ?_, round_coeff hu v, round_coeff hu w', ?_⟩
  · let C := permuteColumns B (Equiv.swap 0 1)
    have h := first C ((permuted_lattice _ _).trans hB)
    simpa only [C,permuted_col,Equiv.swap_apply_left,ev] using h
  · let C := permuteColumns B (Equiv.swap 1 2)
    have HC₀ : latticeColumn C 0 = latticeColumn D 0 := by
      simpa [C,u,permuted_col,Equiv.swap_apply_def] using eu
    have h := second C ((permuted_lattice _ _).trans hB) HC₀
    rw [pv]
    simpa only [C,permuted_col,Equiv.swap_apply_left,ew,u,v] using h
  · rw [pv,pw]
    exact round_coeff hv (projectAway u w)

end IsohedralPolycube
