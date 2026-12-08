module

public import IsohedralPolycube.SturmQuery

@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
namespace IsohedralPolycube.Search.Projection.Parametric

/-! Finite branching by quantifier-free polynomial tests. A leaf carrying a
rational expression may use division only after the numerator sign has been
tested. All denominators at selected leaves are positive. -/
abbrev Env := ℕ → ℝ
inductive Plan (α : Type) where
  | leaf (a : α)
  | test (f : Formula) (free : f.depth=0) (yes no : Plan α)

def Plan.run (v : Env) : Plan α → α
  | .leaf a => a
  | .test f _ yes no => if f.TrueAt v then yes.run v else no.run v

def Plan.bind (p : Plan α) (g : α → Plan β) : Plan β :=
  match p with
  | .leaf a => g a
  | .test f h y n => .test f h (y.bind g) (n.bind g)

theorem Plan.run_bind (p : Plan α) (g : α → Plan β) (v : Env) :
    (p.bind g).run v=(g (p.run v)).run v := by
  induction p with
  | leaf a => rfl
  | test f free yes no ihYes ihNo =>
    by_cases h : f.TrueAt v <;> simp [Plan.bind, Plan.run, h, ihYes, ihNo]

def Plan.formula : Plan Bool → Formula
  | .leaf true => .neg .bot
  | .leaf false => .bot
  | .test f _ y n => .disj (.conj f y.formula) (.conj (.neg f) n.formula)

theorem Plan.formula_spec (s : Plan Bool) :
    s.formula.depth=0 ∧ ∀ v, s.formula.TrueAt v ↔ s.run v=true := by
  induction s with
  | leaf b => cases b <;> simp [Plan.formula,Plan.run,Formula.depth,Formula.TrueAt]
  | test f h y n iy ino =>
    constructor
    · simp [Plan.formula,Formula.depth,h,iy.1,ino.1]
    · intro v
      simp only [Plan.formula,Formula.TrueAt,Plan.run,iy.2,ino.2]
      split_ifs <;> tauto

def FiniteValue (g : Env → α) := ∃ p : Plan α, ∀ v, p.run v=g v
def Predicate (Q : Env → Prop) := ∃ f : Formula, f.depth=0 ∧ ∀ v, f.TrueAt v ↔ Q v

theorem finite_const (a : α) : FiniteValue (fun _ => a) := ⟨.leaf a,fun _ => rfl⟩

theorem finite_bind {g : Env → α} (hg : FiniteValue g) {f : α → Env → β}
    (h : ∀ a, FiniteValue (f a)) : FiniteValue (fun v => f (g v) v) := by
  obtain ⟨p,hp⟩ := hg
  choose t ht using h
  exact ⟨p.bind t,fun v => by rw [Plan.run_bind,hp,ht]⟩

theorem finite_if {Q : Env → Prop} {a b : Env → α} (h : Predicate Q)
    (ha : FiniteValue a) (hb : FiniteValue b) :
    FiniteValue (fun v => if Q v then a v else b v) := by
  obtain ⟨f,fh,h⟩ := h
  obtain ⟨s,hs⟩ := ha
  obtain ⟨t,ht⟩ := hb
  exact ⟨.test f fh s t,fun v => by simp only [Plan.run,h,hs,ht]⟩

theorem predicate_of_finite {a : Env → α} (h : FiniteValue a) (test : α → Prop) :
    Predicate (fun v => test (a v)) := by
  obtain ⟨p,hp⟩ := h
  let q := p.bind (fun i => Plan.leaf (decide (test i)))
  exact ⟨q.formula,q.formula_spec.1,fun v => by
    rw [q.formula_spec.2]; simp [q,Plan.run_bind,Plan.run,hp]⟩

abbrev Fraction := Term × Term
def Scalar (g : Env → ℝ) : Prop := ∃ p : Plan Fraction, ∀ v,
  let r := p.run v
  0<r.2.val v ∧ r.1.val v/r.2.val v=g v

theorem scalar_term (t : Term) : Scalar (fun v => t.val v) :=
  ⟨.leaf (t,.const 1),fun v => by simp [Plan.run,Term.val]⟩

theorem scalar_rat (q : ℚ) : Scalar (fun _ => (q : ℝ)) := scalar_term (.const q)
theorem scalar_var (j : ℕ) : Scalar (fun v => v j) := scalar_term (.var j)

theorem scalar_if {Q : Env → Prop} (h : Predicate Q) {a b : Env → ℝ}
    (ha : Scalar a) (hb : Scalar b) : Scalar (fun v => if Q v then a v else b v) := by
  obtain ⟨f,fh,h⟩ := h
  obtain ⟨s,hs⟩ := ha
  obtain ⟨t,ht⟩ := hb
  exact ⟨.test f fh s t,fun v => by simp only [Plan.run,h]; split_ifs <;> first | exact hs v | exact ht v⟩

theorem scalar_branch {g : Env → α} (hg : FiniteValue g) {a : α → Env → ℝ}
    (ha : ∀ k, Scalar (a k)) : Scalar (fun v => a (g v) v) := by
  obtain ⟨p,hp⟩ := hg
  choose q hq using ha
  exact ⟨p.bind q,fun v => by rw [Plan.run_bind,hp]; exact hq _ v⟩

private theorem scalar_binary {a b : Env → ℝ} (ha : Scalar a) (hb : Scalar b)
    (op : ℝ → ℝ → ℝ) (emit : Fraction → Fraction → Fraction)
    (law : ∀ (v : Env) (s t : Fraction), 0<s.2.val v → 0<t.2.val v →
      0<(emit s t).2.val v ∧ (emit s t).1.val v/(emit s t).2.val v=
        op (s.1.val v/s.2.val v) (t.1.val v/t.2.val v)) :
    Scalar (fun v => op (a v) (b v)) := by
  obtain ⟨p,hp⟩ := ha
  obtain ⟨q,hq⟩ := hb
  refine ⟨p.bind (fun s => q.bind (fun t => .leaf (emit s t))),fun v => ?_⟩
  simp only [Plan.run_bind,Plan.run]
  rw [← (hp v).2,← (hq v).2]
  exact law _ _ _ (hp v).1 (hq v).1

theorem scalar_add {a b : Env → ℝ} (ha : Scalar a) (hb : Scalar b) :
    Scalar (fun v => a v+b v) := by
  apply scalar_binary ha hb (·+·) (fun s t => (.add (.mul s.1 t.2) (.mul t.1 s.2),.mul s.2 t.2))
  intro v s t h k
  exact ⟨mul_pos h k,by dsimp [Term.val]; field_simp [h.ne',k.ne']⟩

theorem scalar_mul {a b : Env → ℝ} (ha : Scalar a) (hb : Scalar b) :
    Scalar (fun v => a v*b v) := by
  apply scalar_binary ha hb (·*·) (fun s t => (.mul s.1 t.1,.mul s.2 t.2))
  intro v s t h k
  exact ⟨mul_pos h k,by dsimp [Term.val]; ring⟩

theorem scalar_neg {a : Env → ℝ} (ha : Scalar a) : Scalar (fun v => -a v) := by
  simpa using scalar_mul (scalar_rat (-1)) ha

theorem scalar_inv {a : Env → ℝ} (ha : Scalar a) : Scalar (fun v => (a v)⁻¹) := by
  obtain ⟨p,hp⟩ := ha
  let inv (s : Fraction) : Plan Fraction := .test (.eq s.1 (.const 0)) rfl
    (.leaf (.const 0,.const 1)) (.leaf (.mul s.1 s.2,.mul s.1 s.1))
  refine ⟨p.bind inv,fun v => ?_⟩
  rw [Plan.run_bind]
  dsimp only
  rw [← (hp v).2]
  simp only [inv, Plan.run, Formula.TrueAt, Term.val, Rat.cast_zero]
  split_ifs with h
  · norm_num [Term.val, h]
  · refine ⟨mul_self_pos.mpr h, ?_⟩
    simp only [Term.val]
    field_simp [h, (hp v).1.ne']

theorem scalar_zero_test {a : Env → ℝ} (ha : Scalar a) : Predicate (fun v => a v=0) := by
  obtain ⟨p,hp⟩ := ha
  let q := p.bind (fun s => Plan.test (.eq s.1 (.const 0)) rfl (.leaf true) (.leaf false))
  refine ⟨q.formula,q.formula_spec.1,fun v => ?_⟩
  change q.formula.TrueAt v ↔ a v = 0
  rw [q.formula_spec.2,← (hp v).2]
  simp [q,Plan.run_bind,Plan.run,Formula.TrueAt,Term.val,div_eq_zero_iff,(hp v).1.ne']

theorem scalar_le_zero {a : Env → ℝ} (ha : Scalar a) : Predicate (fun v => a v≤0) := by
  obtain ⟨p,hp⟩ := ha
  let q := p.bind (fun s => Plan.test (.le s.1 (.const 0)) rfl (.leaf true) (.leaf false))
  refine ⟨q.formula,q.formula_spec.1,fun v => ?_⟩
  change q.formula.TrueAt v ↔ a v ≤ 0
  rw [q.formula_spec.2,← (hp v).2]
  simp [q, Plan.run_bind, Plan.run, Formula.TrueAt, Term.val, div_le_iff₀ (hp v).1]

theorem scalar_sum {ι : Type} (s : Finset ι) {a : ι → Env → ℝ} (h : ∀ j, Scalar (a j)) :
    Scalar (fun v => ∑ j∈s, a j v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using scalar_rat 0
  | insert j s hj ih => simpa [Finset.sum_insert,hj] using scalar_add (h j) ih

theorem scalar_pow {a : Env → ℝ} (h : Scalar a) (d : ℕ) : Scalar (fun v => a v^d) := by
  induction d with
  | zero => simpa using scalar_rat 1
  | succ d ih => simpa [pow_succ] using scalar_mul ih h

theorem scalar_abs {a : Env → ℝ} (h : Scalar a) : Scalar (fun v => |a v|) := by
  have eq (v : Env) : (if a v≤0 then -a v else a v)=|a v| := by
    split_ifs with hz
    · exact (abs_of_nonpos hz).symm
    · exact (abs_of_pos (lt_of_not_ge hz)).symm
  simpa only [eq] using (scalar_if (scalar_le_zero h) (scalar_neg h) h)

end IsohedralPolycube.Search.Projection.Parametric
