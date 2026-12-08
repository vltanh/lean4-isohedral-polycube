module

public import IsohedralPolycube.ParametricPolynomial

@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
namespace IsohedralPolycube.Search.Projection.Parametric
open Polynomial TauCeti.Sturm

abbrev Family := {p : Env → ℝ[X] // Poly p}
def PolyList (g : Env → List ℝ[X]) : Prop :=
  ∃ t : Plan (List Family), ∀ v, (t.run v).map (fun r => r.val v)=g v

private def takeChain : ℕ → ℝ[X] → ℝ[X] → List ℝ[X]
  | 0,_,_ => []
  | n+1,p,q => if p=0 then [] else p::takeChain n q (-p%q)

private def fuel (p q : ℝ[X]) : ℕ := if p=0 then 0 else if q=0 then 1 else 2+q.natDegree

private theorem chain_correct (n : ℕ) (p q : ℝ[X]) (enough : fuel p q≤n) :
    takeChain n p q=sturmSeq p q := by
  induction n generalizing p q with
  | zero =>
    by_cases z : p=0
    · simp [takeChain,z]
    · by_cases hq : q = 0 <;> simp [fuel, z, hq] at enough
  | succ n ih =>
    by_cases pz : p=0
    · simp [takeChain,pz]
    rw [takeChain, ite_eq_right pz, sturmSeq_cons pz]
    congr 1
    apply ih
    by_cases qz : q=0
    · simp [fuel,qz]
    by_cases rz : -p%q=0
    · simp only [fuel, qz, rz, ite_false, ite_true]
      simp [fuel,pz,qz] at enough; omega
    · have lt := natDegree_lt_natDegree rz (degree_mod_lt (-p) qz)
      simp [fuel,pz,qz,rz] at enough ⊢
      omega

private theorem represent_chain (n : ℕ) {p q : Env → ℝ[X]} (hp : Poly p) (hq : Poly q) :
    PolyList (fun v => takeChain n (p v) (q v)) := by
  induction n generalizing p q with
  | zero => exact ⟨.leaf [],fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨f,hf,eq⟩ := poly_zero_test hp
    obtain ⟨r,hr⟩ := ih hq (poly_mod (poly_neg hp) hq)
    refine ⟨.test f hf (.leaf []) (r.bind (fun tail => .leaf (⟨p,hp⟩::tail))),fun v => ?_⟩
    simp only [Plan.run,eq,takeChain]
    split_ifs <;> simp [Plan.run_bind,Plan.run,hr]

theorem poly_sturm {p q : Env → ℝ[X]} (hp : Poly p) (hq : Poly q) :
    PolyList (fun v => sturmSeq (p v) (q v)) := by
  obtain ⟨d,hd⟩ := hq.bounded
  have h (v : Env) : fuel (p v) (q v)≤d+2 := by
    simp only [fuel]; split_ifs <;> have := hd v <;> omega
  simpa only [fun v => chain_correct (d+2) (p v) (q v) (h v)] using represent_chain (d+2) hp hq

theorem finite_sign {a : Env → ℝ} (h : Scalar a) : FiniteValue (fun v => SignType.sign (a v)) := by
  have z := finite_if (scalar_zero_test h) (finite_const (0 : SignType))
    (finite_if (scalar_le_zero h) (finite_const (-1 : SignType)) (finite_const (1 : SignType)))
  have eqn (v : Env) : (if a v=0 then (0 : SignType) else if a v≤0 then -1 else 1)=SignType.sign (a v) := by
    rcases lt_trichotomy (a v) 0 with k|k|k <;> simp [*,sign_neg,sign_pos,ne_of_lt,ne_of_gt,le_of_lt,not_le.mpr]
  simpa only [eqn] using z

theorem finite_variations {c : Env → List ℝ[X]} (hc : PolyList c) {x : Env → ℝ} (hx : Scalar x) :
    FiniteValue (fun v => signVariationsAt (c v) (x v)) := by
  obtain ⟨t,ht⟩ := hc
  have signs (l : List Family) : FiniteValue (fun v =>
        l.map (fun p => SignType.sign ((p.val v).eval (x v)))) := by
    induction l with
    | nil => exact finite_const []
    | cons p tail ih =>
      exact finite_bind (finite_sign (scalar_eval p.property hx)) (fun a => finite_bind ih (fun b => finite_const (a::b)))
  have source : FiniteValue (fun v => (t.run v)) := ⟨t,fun _ => rfl⟩
  have z := finite_bind source (fun l => finite_bind (signs l) (fun ss => finite_const ss.signVariations))
  have e (v : Env) : ((t.run v).map (fun p => SignType.sign ((p.val v).eval (x v)))).signVariations =
      signVariationsAt (c v) (x v) := by
    rw [← ht v,signVariationsAt_def]
    simpa only [List.map_map,Function.comp_def] using
      List.signVariations_map_sign ((t.run v).map (fun p => (p.val v).eval (x v)))
  simpa only [e] using z

private theorem scalar_max {a b : Env → ℝ} (ha : Scalar a) (hb : Scalar b) : Scalar (fun v => max (a v) (b v)) := by
  have guard := scalar_le_zero (scalar_add ha (scalar_neg hb))
  have same (v : Env) : (if a v+ -b v≤0 then b v else a v)=max (a v) (b v) := by
    split_ifs with h
    · exact (max_eq_right (by linarith)).symm
    · exact (max_eq_left (by linarith)).symm
  simpa only [same] using scalar_if guard hb ha

theorem scalar_cauchy {p : Env → ℝ[X]} (hp : Poly p) :
    Scalar (fun v => ((p v).cauchyBound : ℝ)) := by
  have sup (m : ℕ) : Scalar (fun v =>
      ((Finset.range m).sup (fun i => ‖(p v).coeff i‖₊) : NNReal)) := by
    induction m with
    | zero => simpa using scalar_rat 0
    | succ d ih =>
      simp only [Finset.range_add_one, Finset.sup_insert]
      simpa only [NNReal.coe_max, coe_nnnorm, Real.norm_eq_abs] using
        scalar_max (scalar_abs (hp.coeff d)) ih
  have c := scalar_add (scalar_mul (scalar_branch (finite_degree hp) sup) (scalar_inv (scalar_abs (scalar_leading hp)))) (scalar_rat 1)
  simpa [Polynomial.cauchyBound,div_eq_mul_inv,Real.norm_eq_abs] using c

theorem finite_sturm_answer {p g : Env → ℝ[X]} (hp : Poly p) (hg : Poly g) :
    FiniteValue (fun v => sturmAnswer (p v) (g v)) := by
  have chain := poly_sturm hp (poly_mul hg (poly_derivative hp))
  have bound := scalar_cauchy hp
  exact finite_bind (finite_variations chain (scalar_neg bound)) (fun a =>
    finite_bind (finite_variations chain bound) (fun b => finite_const ((a : ℤ)-(b : ℤ))))

end IsohedralPolycube.Search.Projection.Parametric
