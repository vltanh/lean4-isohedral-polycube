module

public import Mathlib

@[expose] public section
noncomputable section
local attribute [instance] Classical.propDecidable
namespace IsohedralPolycube

abbrev Word := List Bool

namespace Search

inductive Term where
  | var (i : ℕ) | const (c : ℚ) | add (a b : Term) | mul (a b : Term)
  deriving Repr

inductive Formula where
  | bot | eq (a b : Term) | le (a b : Term) | neg (f : Formula)
  | conj (f g : Formula) | disj (f g : Formula) | ex (i : ℕ) (f : Formula)
  deriving Repr

namespace Term

noncomputable def val (v : ℕ → ℝ) : Term → ℝ
  | .var i => v i | .const c => c | .add a b => val v a + val v b
  | .mul a b => val v a * val v b

end Term

def Formula.TrueAt (v : ℕ → ℝ) : Formula → Prop
  | .bot => False | .eq a b => a.val v = b.val v | .le a b => a.val v ≤ b.val v
  | .neg f => ¬ f.TrueAt v | .conj f g => f.TrueAt v ∧ g.TrueAt v
  | .disj f g => f.TrueAt v ∨ g.TrueAt v | .ex i f => ∃ r : ℝ, f.TrueAt (Function.update v i r)

def Term.degree : Term → ℕ
  | .var _ => 1 | .const _ => 0 | .add a b => max a.degree b.degree | .mul a b => a.degree+b.degree

def Formula.degree : Formula → ℕ
  | .bot => 0 | .eq a b | .le a b => max a.degree b.degree
  | .neg a | .ex _ a => a.degree | .conj a b | .disj a b => max a.degree b.degree

def Formula.depth : Formula → ℕ
  | .bot | .eq _ _ | .le _ _ => 0 | .neg a => a.depth
  | .conj a b | .disj a b => max a.depth b.depth | .ex _ a => a.depth+1

def sub (a b : Term) := Term.add a (.mul (.const (-1)) b)

end Search

open Search

def bits (n : ℕ) : Word := if h : n=0 then [] else decide (n%2=1)::bits (n/2)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

def natCode (n : ℕ) : Word := let b := bits n; List.replicate b.length true ++ [false] ++ b

def intCode (z : ℤ) : Word := [decide (z<0)] ++ natCode z.natAbs

def termCode : Term → Word
  | .var i => [false,false] ++ natCode i
  | .const r => [false,true] ++ intCode r.num ++ natCode r.den
  | .add a b => [true,false] ++ termCode a ++ termCode b
  | .mul a b => [true,true] ++ termCode a ++ termCode b

def formulaCode : Formula → Word
  | .bot => natCode 0
  | .eq a b => natCode 1 ++ termCode a ++ termCode b
  | .le a b => natCode 2 ++ termCode a ++ termCode b
  | .neg a => natCode 3 ++ formulaCode a
  | .conj a b => natCode 4 ++ formulaCode a ++ formulaCode b
  | .disj a b => natCode 5 ++ formulaCode a ++ formulaCode b
  | .ex i a => natCode 6 ++ natCode i ++ formulaCode a

end IsohedralPolycube

namespace IsohedralPolycube.Search.Projection

open Polynomial

def fiberTerm (i : ℕ) (v : ℕ → ℝ) : Term → Polynomial ℝ
  | .const c => Polynomial.C (c : ℝ)
  | .var j => if i=j then Polynomial.X else Polynomial.C (v j)
  | .add a b => fiberTerm i v a + fiberTerm i v b
  | .mul a b => fiberTerm i v a * fiberTerm i v b

def rootsOf (p : Polynomial ℝ) : Finset ℝ := p.roots.toFinset

def nonzeroPart (p : Polynomial ℝ) := if p=0 then 1 else p

def carrier (i : ℕ) (v : ℕ → ℝ) : Formula → Polynomial ℝ
  | .bot => 1
  | .eq a b | .le a b => nonzeroPart (fiberTerm i v a - fiberTerm i v b)
  | .neg f | .ex _ f => carrier i v f
  | .conj f g | .disj f g => carrier i v f * carrier i v g

def probe (p : Polynomial ℝ) : Polynomial ℝ :=
  X * p * nonzeroPart p.derivative * p.comp (X+1) * p.comp (X-1)

def sgn (x : ℝ) : ℚ := if x<0 then -1 else if x=0 then 0 else 1

abbrev QueryTerms := List (ℚ × Polynomial ℝ)

def constant (q : ℚ) : QueryTerms := [(q,1)]

def scale (q : ℚ) (a : QueryTerms) : QueryTerms := a.map fun c => (q*c.1,c.2)

def product (a b : QueryTerms) : QueryTerms :=
  a.flatMap fun c => b.map fun d => (c.1*d.1,c.2*d.2)

def complement (a : QueryTerms) := constant 1 ++ scale (-1) a

def zeroIndicator (p : Polynomial ℝ) : QueryTerms := [(1,1),(-1,p*p)]

def weakIndicator (p : Polynomial ℝ) : QueryTerms := [(1,1),(-1/2,p),(-1/2,p*p)]

def signTerms (i : ℕ) (v : ℕ → ℝ) : Formula → QueryTerms
  | .bot | .ex _ _ => []
  | .eq a b => zeroIndicator (fiberTerm i v a - fiberTerm i v b)
  | .le a b => weakIndicator (fiberTerm i v a - fiberTerm i v b)
  | .neg f => complement (signTerms i v f)
  | .conj f g => product (signTerms i v f) (signTerms i v g)
  | .disj f g => complement (product (complement (signTerms i v f)) (complement (signTerms i v g)))

def tarskiQuery (p g : Polynomial ℝ) : ℚ := ∑ x ∈ rootsOf p, sgn (g.eval x)

def aggregate (p : Polynomial ℝ) (w : QueryTerms) : ℚ :=
  (w.map fun c => c.1*tarskiQuery p c.2).sum

abbrev NatPoly (k : ℕ) := MvPolynomial (Fin k) ℕ

structure Expansion (k : ℕ) where
  plus : NatPoly k
  minus : NatPoly k
  den : ℕ

def Expansion.add (a b : Expansion k) : Expansion k :=
  ⟨a.plus * MvPolynomial.C b.den + b.plus * MvPolynomial.C a.den,
    a.minus * MvPolynomial.C b.den + b.minus * MvPolynomial.C a.den,a.den*b.den⟩

def Expansion.mul (a b : Expansion k) : Expansion k :=
  ⟨a.plus*b.plus+a.minus*b.minus,a.plus*b.minus+a.minus*b.plus,a.den*b.den⟩

def unfoldTerm (k : ℕ) : Term → Expansion k
  | .const c => ⟨MvPolynomial.C c.num.toNat,MvPolynomial.C (-c.num).toNat,c.den⟩
  | .var j => ⟨if h : j<k then MvPolynomial.X ⟨j,h⟩ else 0,0,1⟩
  | .add a b => (unfoldTerm k a).add (unfoldTerm k b)
  | .mul a b => (unfoldTerm k a).mul (unfoldTerm k b)

def positiveEval (v : Fin k → ℝ) (a : NatPoly k) :=
  MvPolynomial.eval₂Hom (Nat.castRingHom ℝ) v a

def Expansion.numerator (v : Fin k → ℝ) (a : Expansion k) :=
  positiveEval v a.plus - positiveEval v a.minus

def pad (v : Fin k → ℝ) (j : ℕ) := if h : j<k then v ⟨j,h⟩ else 0

def Expansion.mass (a : Expansion k) : ℕ :=
  MvPolynomial.eval (fun _ => 1) a.plus + MvPolynomial.eval (fun _ => 1) a.minus + a.den

inductive IntegerMatrix (k : ℕ) where
  | bot
  | zero (p q : NatPoly k)
  | le (p q : NatPoly k)
  | neg (f : IntegerMatrix k)
  | conj (f g : IntegerMatrix k)
  | disj (f g : IntegerMatrix k)

def IntegerMatrix.Holds (v : Fin k → ℝ) : IntegerMatrix k → Prop
  | .bot => False
  | .zero a b => positiveEval v a = positiveEval v b
  | .le a b => positiveEval v a ≤ positiveEval v b
  | .neg f => ¬ f.Holds v
  | .conj f g => f.Holds v ∧ g.Holds v
  | .disj f g => f.Holds v ∨ g.Holds v

def integerMatrix (k : ℕ) : Formula → IntegerMatrix k
  | .bot | .ex _ _ => .bot
  | .eq a b => let e := unfoldTerm k (sub a b); .zero e.plus e.minus
  | .le a b => let e := unfoldTerm k (sub a b); .le e.plus e.minus
  | .neg f => .neg (integerMatrix k f)
  | .conj f g => .conj (integerMatrix k f) (integerMatrix k g)
  | .disj f g => .disj (integerMatrix k f) (integerMatrix k g)

theorem fiber_probe_iff (f : Formula) (hf : f.depth=0) (i : ℕ) (v : ℕ → ℝ) :
    (∃ x : ℝ, f.TrueAt (Function.update v i x)) ↔
      ∃ x ∈ rootsOf (probe (carrier i v f)), f.TrueAt (Function.update v i x) := by
  sorry

theorem positive_query_iff (f : Formula) (hf : f.depth=0) (i : ℕ) (v : ℕ → ℝ) :
    0 < aggregate (probe (carrier i v f)) (signTerms i v f) ↔
      ∃ x : ℝ, f.TrueAt (Function.update v i x) := by
  sorry

theorem unfoldTerm_correct (t : Term) (v : Fin k → ℝ) :
    0 < (unfoldTerm k t).den ∧
    (unfoldTerm k t).numerator v = ((unfoldTerm k t).den : ℝ)*t.val (pad v) := by
  sorry

theorem expansion_mass_bound (k : ℕ) (t : Term) :
    (unfoldTerm k t).mass ≤ 2^(termCode t).length := by
  sorry

theorem expansion_degree_bound (k : ℕ) (t : Term) :
    (unfoldTerm k t).plus.totalDegree ≤ t.degree ∧ (unfoldTerm k t).minus.totalDegree ≤ t.degree := by
  sorry

theorem expansion_encoding_bounds (k : ℕ) (t : Term) :
    ∀ p ∈ [(unfoldTerm k t).plus,(unfoldTerm k t).minus],
      p.support.card ≤ ((termCode t).length+1)^k ∧
      ∀ e, (bits (p.coeff e)).length ≤ (termCode t).length+1 := by
  sorry

theorem integerMatrix_correct (f : Formula) (hf : f.depth=0) (v : Fin k → ℝ) :
    (integerMatrix k f).Holds v ↔ f.TrueAt (pad v) := by
  sorry



namespace Parametric

abbrev Env := ℕ → ℝ

theorem eliminate_coordinate (i : ℕ) (f : Formula) (hf : f.depth=0) :
    ∃ g : Formula, g.depth=0 ∧ ∀ v : Env,
      g.TrueAt v ↔ ∃ x : ℝ, f.TrueAt (Function.update v i x) := by
  sorry

theorem quantifier_elimination (f : Formula) :
    ∃ g : Formula, g.depth=0 ∧ ∀ v : ℕ → ℝ, g.TrueAt v ↔ f.TrueAt v := by
  sorry

def rationalValue : Term → ℚ
  | .var _ => 0
  | .const c => c
  | .add a b => rationalValue a+rationalValue b
  | .mul a b => rationalValue a*rationalValue b

def rationalTest : Formula → Bool
  | .bot | .ex _ _ => false
  | .eq a b => decide (rationalValue a=rationalValue b)
  | .le a b => decide (rationalValue a≤rationalValue b)
  | .neg a => !rationalTest a
  | .conj a b => rationalTest a && rationalTest b
  | .disj a b => rationalTest a || rationalTest b

theorem rationalTest_correct (g : Formula) (h : g.depth=0) :
    rationalTest g=true ↔ g.TrueAt (fun _ => 0) := by
  sorry

end Parametric
end IsohedralPolycube.Search.Projection

namespace IsohedralPolycube.Search.Projection.RootTemplates

theorem fixed_depth_polynomial_elimination (h d : ℕ) :
    ∃ (G : Formula → Formula) (C : ℕ), ∀ f : Formula, f.degree≤d → f.depth≤h →
      (G f).depth=0 ∧ (formulaCode (G f)).length≤C*((formulaCode f).length+1)^(5^h) ∧
      ∀ v : ℕ → ℝ, (G f).TrueAt v ↔ f.TrueAt v := by
  sorry

end IsohedralPolycube.Search.Projection.RootTemplates
