module

public import IsohedralPolycube.RankProjectionBounds

@[expose] public section
noncomputable section
namespace IsohedralPolycube.Search.Projection.RootTemplates
open Parametric

def pass (d : ℕ) : Formula → Formula
  | .bot => .bot
  | .eq a b => .eq a b
  | .le a b => .le a b
  | .neg f => .neg (pass d f)
  | .conj f g => .conj (pass d f) (pass d g)
  | .disj f g => .disj (pass d f) (pass d g)
  | .ex i f => if f.depth=0 then project d i f else .ex i (pass d f)

theorem pass_true (d : ℕ) (f : Formula) (df : f.degree≤d) (v : ℕ → ℝ) :
    (pass d f).TrueAt v ↔ f.TrueAt v := by
  induction f generalizing v with
  | bot | eq | le => rfl
  | neg f ih => exact not_congr (ih df v)
  | conj a b ha hb | disj a b ha hb =>
    change max a.degree b.degree≤d at df
    first | exact and_congr (ha (le_of_max_le_left df) v) (hb (le_of_max_le_right df) v)
          | exact or_congr (ha (le_of_max_le_left df) v) (hb (le_of_max_le_right df) v)
  | ex i f ih =>
    by_cases zero : f.depth=0
    · simpa only [pass, ite_eq_left zero, Formula.TrueAt] using project_correct d i f zero df v
    · simp only [pass, ite_eq_right zero, Formula.TrueAt]
      exact exists_congr (fun _ => ih df _)

def passFactor (d : ℕ) := 256*(d+1)^2*(cap d)^2

theorem pass_bounds (d : ℕ) (f : Formula) (df : f.degree≤d) :
    (formulaCode (pass d f)).length ≤ passFactor d*((formulaCode f).length+1)^5 ∧
    (pass d f).degree≤nextDegree d ∧ (pass d f).depth≤f.depth-1 := by
  let L := (formulaCode f).length
  let B := passFactor d*(L+1)^4
  have bp : 0 < B := by
    have capPos : 0 < cap d := lt_of_lt_of_le (by decide : 0 < 32) (ge_cap d)
    dsimp [B, passFactor]
    positivity
  have go (t : Formula) (len : (formulaCode t).length≤L) (degree : t.degree≤d) :
      (formulaCode (pass d t)).length≤B*(formulaCode t).length ∧
      (pass d t).degree≤nextDegree d ∧ (pass d t).depth≤t.depth-1 := by
    induction t with
    | bot | eq | le =>
      exact ⟨Nat.le_mul_of_pos_left _ bp, degree.trans (le_max_left _ _), Nat.zero_le _⟩
    | neg a ih =>
      have small : (formulaCode a).length≤L := by simp only [formulaCode,List.length_append] at len; omega
      have h := ih small degree
      have tag := Nat.le_mul_of_pos_left (natCode 3).length bp
      exact ⟨by simp only [pass,formulaCode,List.length_append,Nat.mul_add]; have := h.1; omega,h.2⟩
    | conj a b ha hb | disj a b ha hb =>
      change max a.degree b.degree≤d at degree
      simp only [formulaCode,List.length_append] at len
      obtain ⟨la,da,wa⟩ := ha (by omega) (le_of_max_le_left degree)
      obtain ⟨lb,db,wb⟩ := hb (by omega) (le_of_max_le_right degree)
      have tag4 := Nat.le_mul_of_pos_left (natCode 4).length bp
      have tag5 := Nat.le_mul_of_pos_left (natCode 5).length bp
      exact ⟨by simp only [pass,formulaCode,List.length_append,Nat.mul_add]; omega,max_le da db,
        by simp only [pass,Formula.depth]; omega⟩
    | ex i a ih =>
      simp only [formulaCode,List.length_append] at len
      have small : (formulaCode a).length≤L := by omega
      by_cases z : a.depth=0
      · obtain ⟨code,deg,dep⟩ := project_bounds d i a degree
        have c : (formulaCode (project d i a)).length≤B := code.trans (by dsimp [B,passFactor]; gcongr)
        simp only [pass, ite_eq_left z]
        exact ⟨c.trans (Nat.le_mul_of_pos_right _ (formula_bits_pos _)),deg,by rw [dep]; exact Nat.zero_le _⟩
      · obtain ⟨code,deg,dep⟩ := ih small degree
        have tag := Nat.le_mul_of_pos_left (natCode 6).length bp
        have idx := Nat.le_mul_of_pos_left (natCode i).length bp
        simp only [pass, ite_eq_right z, formulaCode, List.length_append, Nat.mul_add, Formula.depth]
        exact ⟨by omega,deg,by omega⟩
  obtain ⟨l,g,h⟩ := go f le_rfl df
  refine ⟨l.trans ?_, g, h⟩
  change passFactor d * (L + 1) ^ 4 * L ≤ passFactor d * (L + 1) ^ 5
  calc
    _ ≤ passFactor d * (L + 1) ^ 4 * (L + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
    _ = _ := by rw [Nat.mul_assoc, ← pow_succ]

def eliminateBounded : ℕ → ℕ → Formula → Formula
  | 0,_,f => f
  | h+1,d,f => eliminateBounded h (nextDegree d) (pass d f)

theorem eliminateBounded_correct (h d : ℕ) (f : Formula) (deg : f.degree≤d) (dep : f.depth≤h) :
    (eliminateBounded h d f).depth=0 ∧ ∀ v, (eliminateBounded h d f).TrueAt v ↔ f.TrueAt v := by
  induction h generalizing d f with
  | zero => exact ⟨Nat.eq_zero_of_le_zero dep,fun _ => Iff.rfl⟩
  | succ h ih =>
    obtain ⟨_,bound,short⟩ := pass_bounds d f deg
    obtain ⟨hd,hv⟩ := ih _ _ bound (by omega)
    exact ⟨hd,fun v => (hv v).trans (pass_true d f deg v)⟩

/-- A fixed number of rounds has a polynomial bound on the **whole binary
encoding**, including rational constants and every repeated coefficient tree.
All selected templates for a given degree are fixed finite pieces of syntax. -/
theorem eliminateBounded_size (h d : ℕ) :
    ∃ C : ℕ, ∀ f : Formula, f.degree≤d →
      (formulaCode (eliminateBounded h d f)).length≤ C*((formulaCode f).length+1)^(5^h) := by
  induction h generalizing d with
  | zero => exact ⟨1,fun f _ => by simp [eliminateBounded]⟩
  | succ h ih =>
    obtain ⟨C,hC⟩ := ih (nextDegree d)
    refine ⟨C*(passFactor d+1)^(5^h),fun f deg => ?_⟩
    have b := pass_bounds d f deg
    have r := hC (pass d f) b.2.1
    let L := (formulaCode f).length+1
    have lp : 1 ≤ L ^ 5 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have code : (formulaCode (pass d f)).length+1≤(passFactor d+1)*L^5 := by
      have lim := b.1
      change _≤passFactor d*L^5 at lim
      rw [Nat.add_mul,one_mul]; omega
    apply r.trans
    calc
      _ ≤ C*((passFactor d+1)*L^5)^(5^h) := by gcongr
      _ = _ := by rw [mul_pow,← mul_assoc,← pow_mul,show 5^(h+1)=5*(5^h) by rw [pow_succ,Nat.mul_comm]]

/-- All the real algebra needed by the recognition predicate is reduced to
exact rational arithmetic, with fixed-depth polynomial output length. -/
theorem bounded_formula_polynomial_reduction :
    ∃ C : ℕ, ∀ f : BoundedFormula,
      let g := eliminateBounded 597 3 f.val
      g.depth=0 ∧ (formulaCode g).length≤C*((formulaCode f.val).length+1)^(5^597) ∧
      (rationalTest g=true ↔ f.val.TrueAt (fun _ => 0)) := by
  obtain ⟨C,hC⟩ := eliminateBounded_size 597 3
  refine ⟨C,fun f => ?_⟩
  obtain ⟨free,spec⟩ := eliminateBounded_correct 597 3 f.val f.property.2.1 f.property.2.2
  exact ⟨free,hC _ f.property.2.1,(Parametric.rationalTest_correct _ free).trans (spec _)⟩

theorem fixed_depth_polynomial_elimination (h d : ℕ) :
    ∃ (G : Formula → Formula) (C : ℕ), ∀ f : Formula, f.degree≤d → f.depth≤h →
      (G f).depth=0 ∧ (formulaCode (G f)).length≤C*((formulaCode f).length+1)^(5^h) ∧
      ∀ v : ℕ → ℝ, (G f).TrueAt v ↔ f.TrueAt v := by
  obtain ⟨C,bits⟩ := eliminateBounded_size h d
  refine ⟨eliminateBounded h d,C,fun f deg depth => ?_⟩
  obtain ⟨free,truth⟩ := eliminateBounded_correct h d f deg depth
  exact ⟨free,bits f deg,truth⟩

end IsohedralPolycube.Search.Projection.RootTemplates
