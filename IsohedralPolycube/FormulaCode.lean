module

public import IsohedralPolycube.Sentence

@[expose] public section

namespace IsohedralPolycube
open Search

/-- Prefix codes for terms and formulas. Rational constants include a signed
binary numerator and an unsigned, positive, binary denominator. -/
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

/-- This is a time bound on actual Turing computations over encoded inputs. -/
def BinaryPolytime {A : Type} (encode : A → Word) (yes : A → Prop) : Prop :=
  ∃ (m : Machine) (c k : ℕ), ∀ a, ∃ b, answer m (encode a) (c*((encode a).length+1)^k) = some b ∧
    (b=true ↔ yes a)

abbrev BoundedFormula := {f : Formula // f.maxVar ≤ 596 ∧ f.degree ≤ 3 ∧ f.depth ≤ 597}

/-- Quantitative real quantifier elimination in the explicit binary tape model. -/
def BoundedRealDecision : Prop := BinaryPolytime (fun f : BoundedFormula => formulaCode f.val)
    (fun f => f.val.TrueAt (fun _ => 0))

/-- Precomposition with `Search.sentence` preserves polynomial tape running time. -/
def CompilerBound : Prop :=
  ∀ (bound : ∀ s : List Z3, (Search.sentence s).maxVar ≤ 596 ∧
      (Search.sentence s).degree ≤ 3 ∧ (Search.sentence s).depth ≤ 597)
    (test : BoundedFormula → Prop),
    BinaryPolytime (fun f : BoundedFormula => formulaCode f.val) test →
      BinaryPolytime voxelsCode (fun s => test ⟨Search.sentence s, bound s⟩)

namespace Search.Projection

abbrev QuantifierFreeFormula := {f : Formula // f.depth = 0}

end Search.Projection
end IsohedralPolycube
