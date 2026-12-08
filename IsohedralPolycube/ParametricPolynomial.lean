module

public import IsohedralPolycube.Parametric

@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
namespace IsohedralPolycube.Search.Projection.Parametric
open Polynomial

/-- A uniform degree bound and piecewise rational coefficients. -/
structure Poly (p : Env → ℝ[X]) : Prop where
  bounded : ∃ D : ℕ, ∀ v, (p v).natDegree≤D
  coeff : ∀ j, Scalar (fun v => (p v).coeff j)

theorem poly_C {a : Env → ℝ} (h : Scalar a) : Poly (fun v => C (a v)) := by
  refine ⟨⟨0,fun v => by simp⟩,fun j => ?_⟩
  by_cases z : j=0
  · subst j; simpa using h
  · simpa [coeff_C,z] using scalar_rat 0

theorem poly_X : Poly (fun _ => (X : ℝ[X])) := by
  refine ⟨⟨1,fun _ => by simp⟩,fun j => ?_⟩
  by_cases z : j=1
  · subst j; simpa using scalar_rat 1
  · simpa [coeff_X,z,Ne.symm z] using scalar_rat 0

theorem poly_add {p q : Env → ℝ[X]} (hp : Poly p) (hq : Poly q) : Poly (fun v => p v+q v) := by
  obtain ⟨A,ha⟩ := hp.bounded
  obtain ⟨B,hb⟩ := hq.bounded
  exact ⟨⟨max A B,fun v => (natDegree_add_le _ _).trans (max_le_max (ha v) (hb v))⟩,
    fun j => by simpa only [coeff_add] using scalar_add (hp.coeff j) (hq.coeff j)⟩

theorem poly_neg {p : Env → ℝ[X]} (hp : Poly p) : Poly (fun v => -(p v)) := by
  exact ⟨by simpa using hp.bounded,fun j => by simpa only [coeff_neg] using scalar_neg (hp.coeff j)⟩

theorem poly_sub {p q : Env → ℝ[X]} (hp : Poly p) (hq : Poly q) : Poly (fun v => p v-q v) := by
  simpa only [sub_eq_add_neg] using poly_add hp (poly_neg hq)

theorem poly_mul {p q : Env → ℝ[X]} (hp : Poly p) (hq : Poly q) : Poly (fun v => p v*q v) := by
  obtain ⟨A,ha⟩ := hp.bounded
  obtain ⟨B,hb⟩ := hq.bounded
  exact ⟨⟨A+B,fun v => (natDegree_mul_le).trans (Nat.add_le_add (ha v) (hb v))⟩,fun j => by
    simp only [coeff_mul]
    exact scalar_sum (Finset.HasAntidiagonal.antidiagonal j)
      (fun t => scalar_mul (hp.coeff t.1) (hq.coeff t.2))⟩

theorem poly_one : Poly (fun _ => (1 : ℝ[X])) := by simpa using poly_C (scalar_rat 1)
theorem poly_zero : Poly (fun _ => (0 : ℝ[X])) := by simpa using poly_C (scalar_rat 0)

theorem poly_pow {p : Env → ℝ[X]} (hp : Poly p) (m : ℕ) : Poly (fun v => p v^m) := by
  induction m with
  | zero => simpa using poly_one
  | succ m ih => simpa [pow_succ] using poly_mul ih hp

theorem poly_mono (k : ℕ) {a : Env → ℝ} (h : Scalar a) : Poly (fun v => monomial k (a v)) := by
  simpa only [C_mul_X_pow_eq_monomial] using poly_mul (poly_C h) (poly_pow poly_X k)

theorem poly_sum {ι : Type} (s : Finset ι) {p : ι → Env → ℝ[X]} (h : ∀ j, Poly (p j)) :
    Poly (fun v => ∑ j∈s, p j v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using poly_zero
  | insert j s hj ih => simpa [Finset.sum_insert,hj] using poly_add (h j) ih

theorem poly_if {Q : Env → Prop} {p q : Env → ℝ[X]} (h : Predicate Q) (hp : Poly p) (hq : Poly q) :
    Poly (fun v => if Q v then p v else q v) := by
  obtain ⟨A,ha⟩ := hp.bounded
  obtain ⟨B,hb⟩ := hq.bounded
  refine ⟨⟨max A B,fun v => ?_⟩,fun j => ?_⟩
  · split_ifs <;> first | exact (ha v).trans (le_max_left _ _) | exact (hb v).trans (le_max_right _ _)
  · simpa only [apply_ite (fun r : ℝ[X] => r.coeff j)] using scalar_if h (hp.coeff j) (hq.coeff j)

theorem poly_branch {r : Env → α} (hr : FiniteValue r) {p : α → Env → ℝ[X]} (h : ∀ a, Poly (p a)) :
    Poly (fun v => p (r v) v) := by
  obtain ⟨s,hs⟩ := hr
  have go (q : Plan α) : Poly (fun v => p (q.run v) v) := by
    induction q with
    | leaf a => exact h a
    | test f hf y n iy ino =>
      have g : Predicate (fun v => f.TrueAt v) := ⟨f,hf,fun _ => Iff.rfl⟩
      have eval : (fun v => p ((Plan.test f hf y n).run v) v) =
          fun v => if f.TrueAt v then p (y.run v) v else p (n.run v) v := by
        funext v
        rw [Plan.run]
        split_ifs <;> rfl
      rw [eval]
      exact poly_if g iy ino
  simpa only [hs] using go s

private def lastIndex (p : Env → ℝ[X]) : ℕ → Env → ℕ
  | 0,_ => 0
  | k+1,v => if (p v).coeff (k+1)=0 then lastIndex p k v else k+1

theorem finite_degree {p : Env → ℝ[X]} (hp : Poly p) : FiniteValue (fun v => (p v).natDegree) := by
  obtain ⟨D,hd⟩ := hp.bounded
  have finite (m : ℕ) : FiniteValue (lastIndex p m) := by
    induction m with
    | zero => exact finite_const 0
    | succ k ih => exact finite_if (scalar_zero_test (hp.coeff (k+1))) ih (finite_const _)
  have same (m : ℕ) (v : Env) (hle : (p v).natDegree ≤ m) : lastIndex p m v=(p v).natDegree := by
    induction m with
    | zero => exact (Nat.eq_zero_of_le_zero hle).symm
    | succ k ih =>
      by_cases z : (p v).coeff (k+1)=0
      · rw [lastIndex, ite_eq_left z]
        apply ih
        by_contra! gt
        have deg : (p v).natDegree=k+1 := by omega
        have ne : p v≠0 := by intro e; simp [e] at deg
        exact (leadingCoeff_ne_zero.mpr ne) (by simpa [leadingCoeff,deg] using z)
      · rw [lastIndex, ite_eq_right z]
        exact Nat.le_antisymm (le_natDegree_of_ne_zero z) hle
  simpa only [funext (fun v => same D v (hd v))] using finite D

theorem scalar_leading {p : Env → ℝ[X]} (hp : Poly p) : Scalar (fun v => (p v).leadingCoeff) :=
  scalar_branch (finite_degree hp) (fun k => hp.coeff k)

theorem poly_zero_test {p : Env → ℝ[X]} (hp : Poly p) : Predicate (fun v => p v=0) := by
  simpa only [leadingCoeff_eq_zero] using scalar_zero_test (scalar_leading hp)

theorem poly_derivative {p : Env → ℝ[X]} (hp : Poly p) : Poly (fun v => (p v).derivative) := by
  obtain ⟨D,hd⟩ := hp.bounded
  refine ⟨⟨D,fun v => (natDegree_derivative_le _).trans (by have := hd v; omega)⟩,fun j => ?_⟩
  simpa [coeff_derivative] using scalar_mul (hp.coeff (j+1)) (scalar_rat (j+1))

private theorem reconstruct (p : ℝ[X]) (d : ℕ) (hd : p.natDegree≤d) :
    (∑ j∈Finset.range (d+1), C (p.coeff j)*X^j)=p := by
  ext i
  simp only [C_mul_X_pow_eq_monomial, finsetSum_coeff, coeff_monomial]
  by_cases hi : i<d+1
  · simp [eq_comm,Finset.mem_range.mpr hi]
  · simp [eq_comm,Finset.mem_range,hi,coeff_eq_zero_of_natDegree_lt (show p.natDegree < i by omega)]

theorem poly_comp {p q : Env → ℝ[X]} (hp : Poly p) (hq : Poly q) : Poly (fun v => (p v).comp (q v)) := by
  obtain ⟨d,hd⟩ := hp.bounded
  have eqn (v : Env) := congrArg (fun r : ℝ[X] => r.comp (q v)) (reconstruct (p v) d (hd v))
  have exactSum (v : Env) : (∑ j∈Finset.range (d+1), C ((p v).coeff j)*(q v)^j)=(p v).comp (q v) := by
    simpa [Polynomial.comp, eval₂_finsetSum] using eqn v
  simpa only [exactSum] using poly_sum (Finset.range (d+1)) (fun j => poly_mul (poly_C (hp.coeff j)) (poly_pow hq j))

theorem scalar_eval {p : Env → ℝ[X]} {a : Env → ℝ} (hp : Poly p) (ha : Scalar a) :
    Scalar (fun v => (p v).eval (a v)) := by
  obtain ⟨d,hd⟩ := hp.bounded
  have eqn (v : Env) := congrArg (Polynomial.eval (a v)) (reconstruct (p v) d (hd v))
  have exactSum (v : Env) : (∑ j∈Finset.range (d+1), (p v).coeff j*(a v)^j)=(p v).eval (a v) := by
    simpa [eval_finsetSum] using eqn v
  simpa only [exactSum] using scalar_sum (Finset.range (d+1)) (fun j => scalar_mul (hp.coeff j) (scalar_pow ha j))

/-- Fixed-size long division. One pass cancels the indicated coefficient.
Splitting once on the divisor degree handles any drop under specialization. -/
private def reduce (m : ℕ) : ℕ → ℝ[X] → ℝ[X] → ℝ[X]
  | 0,p,_ => p
  | t+1,p,q => if m≤t then reduce m t (p-monomial (t-m) (p.coeff t/q.coeff m)*q) q else p

private theorem reduce_correct (m t : ℕ) (p q : ℝ[X]) (hq : q≠0) (qm : q.natDegree=m)
    (cut : ∀ j,t≤j → p.coeff j=0) : reduce m t p q=p%q := by
  have small (p : ℝ[X]) (h : ∀ j,m≤j → p.coeff j=0) : p=p%q :=
    ((mod_eq_self_iff hq).mpr (by rw [degree_eq_natDegree hq,qm]; exact (degree_lt_iff_coeff_zero p m).mpr h)).symm
  induction t generalizing p with
  | zero => exact small p (fun j _ => cut j (Nat.zero_le _))
  | succ t ih =>
    by_cases mt : m≤t
    · rw [reduce, ite_eq_left mt, ih]
      · apply mod_eq_of_dvd_sub
        refine ⟨-(monomial (t-m) (p.coeff t/q.coeff m)),?_⟩
        ring
      · intro j hj
        have decomp : j=(j-(t-m))+(t-m) := by omega
        rw [coeff_sub,show (monomial (t-m) (p.coeff t / q.coeff m)*q).coeff j =
          (p.coeff t/q.coeff m)*q.coeff (j-(t-m)) by
            calc
              _ = (monomial (t-m) (p.coeff t/q.coeff m)*q).coeff ((j-(t-m))+(t-m)) :=
                congrArg (fun h => (monomial (t-m) (p.coeff t/q.coeff m)*q).coeff h) decomp
              _ = _ := coeff_monomial_mul q (t-m) (j-(t-m)) _]
        by_cases eq : j=t
        · subst j
          rw [show t-(t-m)=m by omega]
          have nz : q.coeff m≠0 := by simpa [leadingCoeff,qm] using (leadingCoeff_ne_zero.mpr hq)
          field_simp [nz]
          ring
        · rw [cut j (by omega),coeff_eq_zero_of_natDegree_lt (show q.natDegree<j-(t-m) by omega)]
          ring
    · rw [reduce, ite_eq_right mt]
      exact small p (fun j hj => cut j (by omega))

theorem poly_mod {p q : Env → ℝ[X]} (hp : Poly p) (hq : Poly q) : Poly (fun v => p v % q v) := by
  obtain ⟨D,hd⟩ := hp.bounded
  have closed (m t : ℕ) {r : Env → ℝ[X]} (hr : Poly r) : Poly (fun v => reduce m t (r v) (q v)) := by
    induction t generalizing r with
    | zero => exact hr
    | succ t ih =>
      by_cases mt : m≤t
      · have ratio : Scalar (fun v => (r v).coeff t / (q v).coeff m) := by
          simpa [div_eq_mul_inv] using scalar_mul (hr.coeff t) (scalar_inv (hq.coeff m))
        simp only [reduce, ite_eq_left mt]
        exact ih (poly_sub hr (poly_mul (poly_mono (t - m) ratio) hq))
      · simpa only [reduce, ite_eq_right mt] using hr
  let rem (v : Env) := @ite _ (q v = 0) (Classical.propDecidable _) (p v)
    (reduce (q v).natDegree (D + 1) (p v) (q v))
  have hrem : Poly rem := poly_if (poly_zero_test hq) hp (poly_branch (finite_degree hq) (fun m => closed m (D+1) hp))
  have eqn (v : Env) : rem v=p v%q v := by
    dsimp only [rem]
    split_ifs with z
    · simp [z]
    · exact reduce_correct _ _ _ _ z rfl (fun j hj => coeff_eq_zero_of_natDegree_lt (by have := hd v; omega))
  simpa only [funext eqn] using hrem

end IsohedralPolycube.Search.Projection.Parametric
