module

public import IsohedralPolycube.Sentence

@[expose] public section
namespace IsohedralPolycube.Search.Projection.Parametric

/-- Exact rational evaluation after all remaining free coordinates are set
to zero. The geometric encoding uses this initial environment. -/
def rationalValue : Term → ℚ
  | .var _ => 0
  | .const c => c
  | .add a b => rationalValue a+rationalValue b
  | .mul a b => rationalValue a*rationalValue b

def rationalTest : Formula → Bool
  | .bot | .ex _ _ => false
  | .eq a b => decide (rationalValue a=rationalValue b)
  | .le a b => decide (rationalValue a ≤ rationalValue b)
  | .neg a => !rationalTest a
  | .conj a b => rationalTest a && rationalTest b
  | .disj a b => rationalTest a || rationalTest b

private theorem rationalValue_correct (a : Term) : (rationalValue a : ℝ)=a.val (fun _ => 0) := by
  induction a <;> simp [rationalValue,Term.val, *]

theorem rationalTest_correct (g : Formula) (h : g.depth=0) :
    rationalTest g=true ↔ g.TrueAt (fun _ => 0) := by
  induction g with
  | bot => simp [rationalTest,Formula.TrueAt]
  | eq a b => simp [rationalTest,Formula.TrueAt,← rationalValue_correct]
  | le a b => simp [rationalTest,Formula.TrueAt,← rationalValue_correct]
  | neg a ha =>
    cases e : rationalTest a <;> simp [rationalTest, Formula.TrueAt, ← ha h, e]
  | conj a b ha hb | disj a b ha hb =>
    change max a.depth b.depth=0 at h
    simp [rationalTest,Formula.TrueAt,ha (by omega),hb (by omega)]
  | ex _ f _ => simp [Formula.depth] at h

end IsohedralPolycube.Search.Projection.Parametric
