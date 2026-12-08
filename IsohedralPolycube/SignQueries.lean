module

public import IsohedralPolycube.PolynomialProbes

@[expose] public section
noncomputable section
local attribute [instance] Classical.propDecidable
namespace IsohedralPolycube.Search.Projection

/-! Univariate sign determination for one lift of the actual feasibility
problem. This identity can be combined with a Sturm–Tarski query evaluator.
The list expansion below does not supply a polynomial clock. -/

def sgn (x : ℝ) : ℚ := if x<0 then -1 else if x=0 then 0 else 1

private theorem sgn_mul (x y : ℝ) : sgn (x*y)=sgn x * sgn y := by
  rcases lt_trichotomy x 0 with hx | rfl | hx <;> rcases lt_trichotomy y 0 with hy | rfl | hy
  all_goals simp_all [sgn,mul_neg_iff,mul_eq_zero,ne_of_gt,ne_of_lt] <;> split_ifs <;> first | norm_num | positivity | linarith

abbrev QueryTerms := List (ℚ × Polynomial ℝ)

def queryValue (x : ℝ) (w : QueryTerms) : ℚ :=
  (w.map fun c => c.1 * sgn (c.2.eval x)).sum

private def constant (q : ℚ) : QueryTerms := [(q,1)]
private def scale (q : ℚ) (a : QueryTerms) : QueryTerms := a.map fun c => (q*c.1,c.2)
private def product (a b : QueryTerms) : QueryTerms :=
  a.flatMap fun c => b.map fun d => (c.1*d.1,c.2*d.2)
private def complement (a : QueryTerms) := constant 1 ++ scale (-1) a

private theorem append_value (a b : QueryTerms) (x : ℝ) :
    queryValue x (a++b)=queryValue x a + queryValue x b := by simp [queryValue]
private theorem constant_value (a : ℚ) (x : ℝ) : queryValue x (constant a)=a := by simp [queryValue,constant,sgn]
private theorem scale_value (a : ℚ) (w : QueryTerms) (x : ℝ) :
    queryValue x (scale a w)=a*queryValue x w := by
  induction w with
  | nil => simp [scale,queryValue]
  | cons c w ih =>
    change (a*c.1)*sgn (c.2.eval x)+queryValue x (scale a w)=a*(c.1*sgn (c.2.eval x)+queryValue x w)
    rw [ih]; ring

private theorem product_value (a b : QueryTerms) (x : ℝ) :
    queryValue x (product a b)=queryValue x a * queryValue x b := by
  have row (c : ℚ × Polynomial ℝ) (l : QueryTerms) :
      queryValue x (l.map fun d => (c.1*d.1,c.2*d.2)) =
        (c.1*sgn (c.2.eval x))*queryValue x l := by
    induction l with
    | nil => simp [queryValue]
    | cons d l ih =>
      change _ * sgn ((c.2*d.2).eval x) + queryValue x (l.map _) = _ * (_ + queryValue x l)
      rw [Polynomial.eval_mul,sgn_mul,ih]; ring
  induction a with
  | nil => simp [product,queryValue]
  | cons c a ih =>
    change queryValue x ((b.map fun d => (c.1*d.1,c.2*d.2))++product a b)=
      (c.1*sgn (c.2.eval x)+queryValue x a)*queryValue x b
    rw [append_value,row,ih]; ring

private theorem complement_value (a : QueryTerms) (x : ℝ) :
    queryValue x (complement a)=1-queryValue x a := by
  rw [complement,append_value,constant_value,scale_value]; ring

/-- Rational linear combinations of sign monomials for the characteristic
functions of equality and weak inequality. -/
def zeroIndicator (p : Polynomial ℝ) : QueryTerms := [(1,1),(-1,p*p)]
def weakIndicator (p : Polynomial ℝ) : QueryTerms := [(1,1),(-1/2,p),(-1/2,p*p)]

private theorem indicators (p : Polynomial ℝ) (x : ℝ) :
    queryValue x (zeroIndicator p) = (if p.eval x=0 then 1 else 0) ∧
    queryValue x (weakIndicator p) = (if p.eval x≤0 then 1 else 0) := by
  rcases lt_trichotomy (p.eval x) 0 with h|h|h <;>
    simp [zeroIndicator,weakIndicator,queryValue,Polynomial.eval_mul,sgn_mul,sgn,h,
      not_lt.mpr,le_of_lt,ne_of_lt,ne_of_gt,not_le.mpr]

def signTerms (i : ℕ) (v : ℕ → ℝ) : Formula → QueryTerms
  | .bot | .ex _ _ => []
  | .eq a b => zeroIndicator (fiberTerm i v a - fiberTerm i v b)
  | .le a b => weakIndicator (fiberTerm i v a - fiberTerm i v b)
  | .neg f => complement (signTerms i v f)
  | .conj f g => product (signTerms i v f) (signTerms i v g)
  | .disj f g => complement (product (complement (signTerms i v f)) (complement (signTerms i v g)))

private theorem indicator_correct (f : Formula) (hf : f.depth=0) (i : ℕ) (v : ℕ → ℝ) (x : ℝ) :
    queryValue x (signTerms i v f) = (if f.TrueAt (Function.update v i x) then 1 else 0) := by
  classical
  induction f with
  | bot => simp [signTerms,queryValue,Formula.TrueAt]
  | eq a b => simpa [signTerms,eval_fiber,Formula.TrueAt,sub_eq_zero] using
      (indicators (fiberTerm i v a-fiberTerm i v b) x).1
  | le a b => simpa [signTerms,eval_fiber,Formula.TrueAt,sub_nonpos] using
      (indicators (fiberTerm i v a-fiberTerm i v b) x).2
  | neg f ih =>
    rw [signTerms,complement_value,ih hf]
    change _ = if ¬ _ then 1 else 0
    split_ifs <;> norm_num <;> tauto
  | conj a b ha hb | disj a b ha hb =>
    change max a.depth b.depth=0 at hf
    have A := ha (by omega); have B := hb (by omega)
    simp only [signTerms,complement_value,product_value,A,B,Formula.TrueAt]
    split_ifs <;> norm_num <;> tauto
  | ex j f _ => simp [Formula.depth] at hf

/-- Tarski query over the distinct real roots of p. -/
def tarskiQuery (p g : Polynomial ℝ) : ℚ := ∑ x ∈ rootsOf p, sgn (g.eval x)

def aggregate (p : Polynomial ℝ) (w : QueryTerms) : ℚ :=
  (w.map fun c => c.1*tarskiQuery p c.2).sum

private theorem aggregate_eq (p : Polynomial ℝ) (w : QueryTerms) :
    aggregate p w = ∑ x ∈ rootsOf p, queryValue x w := by
  classical
  induction w with
  | nil => simp [aggregate,queryValue]
  | cons c w ih =>
    change c.1*tarskiQuery p c.2 + aggregate p w =
      ∑ x ∈ rootsOf p, (c.1*sgn (c.2.eval x)+queryValue x w)
    rw [ih,Finset.sum_add_distrib,tarskiQuery,Finset.mul_sum]

theorem positive_query_iff (f : Formula) (hf : f.depth=0) (i : ℕ) (v : ℕ → ℝ) :
    0 < aggregate (probe (carrier i v f)) (signTerms i v f) ↔
      ∃ x : ℝ, f.TrueAt (Function.update v i x) := by
  classical
  rw [fiber_probe_iff f hf i v,aggregate_eq]
  simp only [indicator_correct f hf]
  let R := rootsOf (probe (carrier i v f))
  let predicate (x : ℝ) := f.TrueAt (Function.update v i x)
  change (0:ℚ)< ∑ x ∈ R, (if predicate x then 1 else 0) ↔ ∃ x ∈ R, predicate x
  have count : (∑ x ∈ R, (if predicate x then 1 else 0) : ℚ) = ((R.filter predicate).card : ℚ) := by
    rw [← Finset.sum_filter]; simp
  rw [count,Nat.cast_pos,Finset.card_pos]
  simp [Finset.Nonempty]

end IsohedralPolycube.Search.Projection
