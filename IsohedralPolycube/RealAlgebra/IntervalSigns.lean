module

public import Mathlib

@[expose] public section
namespace Polynomial

/-- The part of the intermediate value theorem used by the signed-remainder
proof. Its real instance follows from continuity on an ordinary closed interval. -/
class IntervalSigns (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] : Prop where
  mul_pos (p : Polynomial R) {a b : R} (ab : a≤b)
    (noRoot : ∀ x ∈ Set.Icc a b, p.eval x≠0) : 0 < p.eval a * p.eval b

instance : IntervalSigns ℝ where
  mul_pos p {a b} ab h := by
    have ha := h _ (Set.left_mem_Icc.mpr ab)
    have hb := h _ (Set.right_mem_Icc.mpr ab)
    have noCross : (0:ℝ) ∉ Set.uIcc (p.eval a) (p.eval b) := by
      intro e
      obtain ⟨t,ht,eq⟩ := intermediate_value_uIcc p.continuous.continuousOn e
      exact h t (by rwa [Set.uIcc_of_le ab] at ht) eq
    rcases lt_or_gt_of_ne ha with sa|sa <;> rcases lt_or_gt_of_ne hb with sb|sb
    · exact mul_pos_of_neg_of_neg sa sb
    · exact (noCross (Set.mem_uIcc.mpr (Or.inl ⟨sa.le,sb.le⟩))).elim
    · exact (noCross (Set.mem_uIcc.mpr (Or.inr ⟨sb.le,sa.le⟩))).elim
    · exact mul_pos sa sb

end Polynomial
