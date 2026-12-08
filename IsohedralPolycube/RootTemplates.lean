module

public import IsohedralPolycube.QuantifierElimination

@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
namespace IsohedralPolycube.Search.Projection.RootTemplates
open Polynomial Parametric

def below (p : ℝ[X]) (x : ℝ) := ((rootsOf p).filter (·<x)).card

def ranked (p : ℝ[X]) (k : ℕ) (x : ℝ) := x∈rootsOf p ∧ below p x=k

theorem rank_unique {p : ℝ[X]} {k : ℕ} {x y : ℝ} (hx : ranked p k x) (hy : ranked p k y) : x=y := by
  have grow (a b : ℝ) (ab : a<b) (hit : a∈rootsOf p) : below p a<below p b := by
    apply Finset.card_lt_card
    apply lt_of_le_of_ne
    · intro i hi
      obtain ⟨mem,less⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨mem,less.trans ab⟩
    intro eq
    have mem : a∈(rootsOf p).filter (·<b) := Finset.mem_filter.mpr ⟨hit,ab⟩
    rw [← eq,Finset.mem_filter] at mem
    exact (lt_irrefl a) mem.2
  rcases lt_trichotomy x y with lt|eq|gt
  · exact ((grow _ _ lt hx.1).ne (hx.2.trans hy.2.symm)).elim
  · exact eq
  · exact ((grow _ _ gt hy.1).ne (hy.2.trans hx.2.symm)).elim

def selected (p : ℝ[X]) (k : ℕ) : ℝ :=
  if h : ∃ x, ranked p k x then Classical.choose h else 0

theorem select_rank {p : ℝ[X]} {x : ℝ} (hx : x∈rootsOf p) : selected p (below p x)=x := by
  have ex : ∃ y,ranked p (below p x) y := ⟨x,hx,rfl⟩
  simp only [selected, dite_eq_left ex]
  exact rank_unique (Classical.choose_spec ex) ⟨hx,rfl⟩

theorem rank_bound {p : ℝ[X]} {x : ℝ} (hx : x∈rootsOf p) : below p x<p.natDegree := by
  have lt : below p x<(rootsOf p).card := by
    apply Finset.card_lt_card
    apply lt_of_le_of_ne
    · exact Finset.filter_subset _ _
    intro eq
    have seen : x∈(rootsOf p).filter (·<x) := eq.symm ▸ hx
    exact (lt_irrefl x) (Finset.mem_filter.mp seen).2
  exact lt.trans_le ((Multiset.toFinset_card_le _).trans p.card_roots')

private theorem pred_and {P Q : Env → Prop} (p : Predicate P) (q : Predicate Q) :
    Predicate (fun v => P v ∧ Q v) := by
  obtain ⟨a,af,ha⟩ := p
  obtain ⟨b,bf,hb⟩ := q
  exact ⟨.conj a b,by simp [Formula.depth,af,bf],fun v => and_congr (ha v) (hb v)⟩

private theorem pred_or {P Q : Env → Prop} (p : Predicate P) (q : Predicate Q) :
    Predicate (fun v => P v ∨ Q v) := by
  obtain ⟨a,af,ha⟩ := p
  obtain ⟨b,bf,hb⟩ := q
  exact ⟨.disj a b,by simp [Formula.depth,af,bf],fun v => or_congr (ha v) (hb v)⟩

private theorem pred_not {P : Env → Prop} (p : Predicate P) : Predicate (fun v => ¬P v) := by
  obtain ⟨a,h,q⟩ := p
  exact ⟨.neg a,h,fun v => not_congr (q v)⟩

theorem pred_exists (i : ℕ) {P : Env → Prop} (p : Predicate P) :
    Predicate (fun v => ∃ x : ℝ, P (Function.update v i x)) := by
  obtain ⟨f,hd,h⟩ := p
  obtain ⟨q,qd,spec⟩ := eliminate_coordinate i f hd
  exact ⟨q,qd,fun v => (spec v).trans (exists_congr fun x => h _)⟩

/-- The index of a real root is itself obtained from two sign queries. -/
private theorem below_queries (p : ℝ[X]) (x : ℝ) :
    2*(below p x : ℚ) = tarskiQuery p ((X-C x)^2)-tarskiQuery p (X-C x) := by
  have point (r : ℝ) : sgn ((r-x)^2)-sgn (r-x) = (if r<x then 2 else 0) := by
    rcases lt_trichotomy r x with h|rfl|h
    · have h1 := sub_neg.mpr h
      have h2 := sq_pos_of_ne_zero h1.ne
      norm_num [sgn, h, h1, not_lt_of_gt h2, ne_of_gt h2, le_of_lt h2]
    · simp [sgn]
    · have h1 := sub_pos.mpr h
      have h2 := sq_pos_of_ne_zero h1.ne'
      norm_num [sgn, not_lt_of_gt h, not_lt_of_gt h1, ne_of_gt h1, le_of_lt h1,
        not_lt_of_gt h2, ne_of_gt h2, le_of_lt h2]
  simp only [tarskiQuery]
  rw [← Finset.sum_sub_distrib]
  simp only [eval_pow,eval_sub,eval_X,eval_C,point]
  rw [← Finset.sum_filter]
  simp [below,nsmul_eq_mul,mul_comm]

private theorem sturm_all (p g : ℝ[X]) : (sturmAnswer p g : ℚ)=tarskiQuery p g := by
  by_cases h : p=0
  · subst p; simp [sturmAnswer,tarskiQuery,rootsOf,TauCeti.Sturm.signVariationsAt_def]
  · exact sturmAnswer_correct p g h

theorem ranked_pred {p : Env → ℝ[X]} (hp : Poly p) (k : ℕ) {x : Env → ℝ} (hx : Scalar x) :
    Predicate (fun v => ranked (p v) k (x v)) := by
  let diff (v : Env) := X-C (x v)
  have hd : Poly diff := poly_sub poly_X (poly_C hx)
  have left := finite_sturm_answer hp (poly_pow hd 2)
  have right := finite_sturm_answer hp hd
  have sum := finite_bind left (fun a => finite_bind right (fun b => finite_const (a-b)))
  have val := predicate_of_finite sum (fun (s : ℤ) => s=2*k)
  have count : Predicate (fun v => below (p v) (x v)=k) := by
    obtain ⟨f,fd,h⟩ := val
    refine ⟨f,fd,fun v => (h v).trans ?_⟩
    have eqn := below_queries (p v) (x v)
    rw [← sturm_all,← sturm_all] at eqn
    change _ = (2:ℤ)*k ↔ _
    constructor
    · intro e
      have e' := congrArg (fun z : ℤ => (z:ℚ)) e
      push_cast at e'
      dsimp [diff] at e'
      exact_mod_cast (show (below (p v) (x v):ℚ)=k by linarith)
    · intro e
      rw [e] at eqn
      exact_mod_cast eqn.symm
  have hit := pred_and (pred_not (poly_zero_test hp)) (scalar_zero_test (scalar_eval hp hx))
  obtain ⟨f,fd,h⟩ := pred_and hit count
  refine ⟨f,fd,fun v => (h v).trans ?_⟩
  by_cases z : p v=0
  · simp [ranked,rootsOf,z]
  · simp [ranked,rootsOf,z,Polynomial.mem_roots z]

/-- A missing root rank denotes zero. This convention lets a Boolean formula
be evaluated at every candidate even when a degree specializes downwards. -/
theorem selected_pred {p : Env → ℝ[X]} (hp : Poly p) (k slot : ℕ)
    (indep : ∀ v x, p (Function.update v slot x)=p v) :
    Predicate (fun v => selected (p v) k=v slot) := by
  have rank := ranked_pred hp k (scalar_var slot)
  have ex := pred_exists slot rank
  have valid : Predicate (fun v => ∃ x,ranked (p v) k x) := by
    simpa only [indep,Function.update_self] using ex
  have left := pred_or rank (pred_and (pred_not valid) (scalar_zero_test (scalar_var slot)))
  obtain ⟨f,fd,h⟩ := left
  refine ⟨f,fd,fun v => (h v).trans ?_⟩
  by_cases some : ∃ x,ranked (p v) k x
  · simp only [selected, some, not_true_eq_false, false_and, or_false]
    exact ⟨fun a => rank_unique (Classical.choose_spec some) a,fun a => a ▸ Classical.choose_spec some⟩
  · simp [selected,some,show ¬ranked (p v) k (v slot) from fun h => some ⟨_,h⟩,eq_comm]

/-- Fixed interpolation sites let a substitution copy the source term at
ordinary integer constants. This avoids expanding large arithmetic trees. -/
def model (d lane : ℕ) (v : Env) : ℝ[X] :=
  Lagrange.interpolate (Finset.range (d+1)) (fun i : ℕ => (i:ℝ)) (fun i => v (2+lane*(d+1)+i))

theorem model_poly (d lane : ℕ) : Poly (model d lane) := by
  have prod (s : Finset ℕ) (i : ℕ) : Poly (fun _ : Env =>
      ∏ j∈s, Lagrange.basisDivisor (i:ℝ) (j:ℝ)) := by
    induction s using Finset.induction_on with
    | empty => simpa using poly_one
    | insert j s hj ih =>
      have f := poly_mul (poly_C (scalar_rat (((i:ℚ)-j)⁻¹))) (poly_sub poly_X (poly_C (scalar_rat j)))
      simpa [Finset.prod_insert,hj,Lagrange.basisDivisor] using poly_mul f ih
  have hModel : model d lane = fun v =>
      ∑ i ∈ Finset.range (d + 1), C (v (2 + lane * (d + 1) + i)) *
        ∏ j ∈ (Finset.range (d + 1)).erase i, Lagrange.basisDivisor (i : ℝ) (j : ℝ) := by
    funext v
    simp only [model, Lagrange.interpolate_apply, Lagrange.basis]
  rw [hModel]
  exact poly_sum (Finset.range (d + 1)) (fun i => poly_mul
    (poly_C (scalar_var (2 + lane * (d + 1) + i))) (prod ((Finset.range (d + 1)).erase i) i))

theorem model_indep (d lane slot : ℕ) (hs : slot<2) (v : Env) (r : ℝ) :
    model d lane (Function.update v slot r)=model d lane v := by
  unfold model
  apply Lagrange.interpolate_eq_of_values_eq_on _ _
  intro i _
  exact Function.update_of_ne (by omega) _ _

inductive Mode | zero | atRoot | left | right | midpoint deriving DecidableEq

instance : Fintype Mode :=
  Fintype.ofList [.zero, .atRoot, .left, .right, .midpoint] (by intro m; cases m <;> simp)

def Mode.point : Mode → ℝ → ℝ → ℝ
  | .zero,_,_ => 0
  | .atRoot,a,_ => a
  | .left,a,_ => a-1
  | .right,a,_ => a+1
  | .midpoint,a,b => (a+b)/2

def AtomHolds (eq : Bool) (x : ℝ) := if eq then x=0 else x≤0

/-- Each template sees three polynomials of bounded degree: the two that
select the sample and one to test there. Its syntax is independent of the
number of comparisons and the bit lengths of their coefficients. -/
theorem fixed_template (d a b : ℕ) (m : Mode) (eq : Bool) :
    ∃ f : Formula, f.depth=0 ∧ ∀ v : Env, f.TrueAt v ↔
      AtomHolds eq ((model d 2 v).eval (m.point (selected (model d 0 v) a) (selected (model d 1 v) b))) := by
  have point : Scalar (fun v : Env => m.point (v 0) (v 1)) := by
    cases m
    · simpa only [Mode.point,Rat.cast_zero] using scalar_rat 0
    · exact scalar_var 0
    · simpa [Mode.point,sub_eq_add_neg] using scalar_add (scalar_var 0) (scalar_rat (-1))
    · simpa only [Mode.point,Rat.cast_one] using scalar_add (scalar_var 0) (scalar_rat 1)
    · simpa [Mode.point,div_eq_mul_inv] using scalar_mul (scalar_add (scalar_var 0) (scalar_var 1)) (scalar_rat (1/2))
  have eval := scalar_eval (model_poly d 2) point
  have test : Predicate (fun v : Env => AtomHolds eq ((model d 2 v).eval (m.point (v 0) (v 1)))) := by
    cases eq <;> first | exact scalar_le_zero eval | exact scalar_zero_test eval
  have use := pred_and (selected_pred (model_poly d 0) a 0 (model_indep d 0 0 (by decide)))
    (pred_and (selected_pred (model_poly d 1) b 1 (model_indep d 1 1 (by decide))) test)
  obtain ⟨f,fd,h⟩ := pred_exists 0 (pred_exists 1 use)
  refine ⟨f,fd,fun v => (h v).trans ?_⟩
  simp only [model_indep d _ 1 (by decide),model_indep d _ 0 (by decide),
    Function.update_self,Function.update_of_ne (by decide : (0:ℕ)≠1)]
  constructor
  · rintro ⟨x,y,hx,hy,ok⟩; rwa [← hx,← hy] at ok
  · intro ok; exact ⟨_,_,rfl,rfl,ok⟩

end IsohedralPolycube.Search.Projection.RootTemplates
