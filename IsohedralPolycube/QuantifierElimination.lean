module

public import IsohedralPolycube.ParametricSturm
public import IsohedralPolycube.GroundFormula

@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
namespace IsohedralPolycube.Search.Projection.Parametric
open Polynomial

theorem poly_fiber (t : Term) (i : ℕ) : Poly (fun v => fiberTerm i v t) := by
  induction t with
  | const q => exact poly_C (scalar_rat q)
  | var j =>
    by_cases h : i=j
    · simpa only [fiberTerm, ite_eq_left h] using poly_X
    · simpa only [fiberTerm, ite_eq_right h] using poly_C (scalar_var j)
  | add a b ha hb => exact poly_add ha hb
  | mul a b ha hb => exact poly_mul ha hb

private theorem poly_part {p : Env → ℝ[X]} (h : Poly p) : Poly (fun v => nonzeroPart (p v)) := by
  have eqn : (fun v => nonzeroPart (p v)) =
      fun v => @ite _ (p v = 0) (Classical.propDecidable _) 1 (p v) := by
    funext v
    by_cases z : p v = 0 <;> simp [nonzeroPart, z]
  rw [eqn]
  exact poly_if (poly_zero_test h) poly_one h

theorem poly_carrier (i : ℕ) (f : Formula) : Poly (fun v => carrier i v f) := by
  induction f with
  | bot => exact poly_one
  | eq a b | le a b => exact poly_part (poly_sub (poly_fiber a i) (poly_fiber b i))
  | neg f ih | ex _ f ih => exact ih
  | conj a b ha hb | disj a b ha hb => exact poly_mul ha hb

theorem poly_probe {p : Env → ℝ[X]} (hp : Poly p) : Poly (fun v => probe (p v)) :=
  poly_mul (poly_mul (poly_mul (poly_mul poly_X hp) (poly_part (poly_derivative hp)))
    (poly_comp hp (poly_add poly_X poly_one))) (poly_comp hp (poly_sub poly_X poly_one))

abbrev Table := List (ℚ × Family)
def Table.atEnv (t : Table) (v : Env) : QueryTerms := t.map (fun e => (e.1,e.2.val v))

def tableScale (q : ℚ) (t : Table) : Table := t.map (fun e => (q * e.1, e.2))
def tableOne : Table := [(1, ⟨_, poly_one⟩)]
def tableFlip (t : Table) : Table := tableOne ++ tableScale (-1) t
def tableMul (a b : Table) : Table := a.flatMap fun s => b.map fun t =>
  (s.1 * t.1, ⟨_, poly_mul (p := s.2.val) (q := t.2.val) s.2.property t.2.property⟩)

private theorem specialize_flip (t : Table) (v : Env) :
    (tableFlip t).atEnv v=complement (t.atEnv v) := by
  simp [tableFlip,tableScale,tableOne,complement,constant,scale,Table.atEnv,List.map_map,Function.comp_def]

private theorem specialize_mul (a b : Table) (v : Env) :
    (tableMul a b).atEnv v=product (a.atEnv v) (b.atEnv v) := by
  induction a with
  | nil => rfl
  | cons h t ih =>
    simp [tableMul,Table.atEnv,product,List.map_map,Function.comp_def] at ih ⊢
    all_goals exact ih

def diffFamily (i : ℕ) (a b : Term) : Family :=
  ⟨fun v => fiberTerm i v a-fiberTerm i v b,poly_sub (poly_fiber a i) (poly_fiber b i)⟩

def square (p : Family) : Family := ⟨_, poly_mul (p := p.val) (q := p.val) p.property p.property⟩

def comparisonTable (i : ℕ) : Formula → Table
  | .bot | .ex _ _ => []
  | .eq a b => let p := diffFamily i a b; [(1,⟨_,poly_one⟩),(-1,square p)]
  | .le a b => let p := diffFamily i a b; [(1,⟨_,poly_one⟩),(-1/2,p),(-1/2,square p)]
  | .neg f => tableFlip (comparisonTable i f)
  | .conj f g => tableMul (comparisonTable i f) (comparisonTable i g)
  | .disj f g => tableFlip (tableMul (tableFlip (comparisonTable i f)) (tableFlip (comparisonTable i g)))

theorem comparisonTable_spec (f : Formula) (i : ℕ) (v : Env) :
    (comparisonTable i f).atEnv v=signTerms i v f := by
  induction f <;> simp only [comparisonTable, signTerms, specialize_flip, specialize_mul, *]
  all_goals rfl

theorem finite_query {p : Env → ℝ[X]} (hp : Poly p) (t : Table) :
    FiniteValue (fun v => sturmAggregate (p v) (t.atEnv v)) := by
  induction t with
  | nil => exact finite_const 0
  | cons a t ih =>
    exact finite_bind (finite_sturm_answer hp a.2.property) (fun z => finite_bind ih
      (fun r => finite_const (a.1*(z:ℚ)+r)))

/-- Specializing a coefficient to zero follows its own finite branch, even
when the degree and the length of several successive remainder chains drop. -/
theorem eliminate_coordinate (i : ℕ) (f : Formula) (hf : f.depth=0) :
    ∃ g : Formula, g.depth=0 ∧ ∀ v : Env,
      g.TrueAt v ↔ ∃ x : ℝ, f.TrueAt (Function.update v i x) := by
  let t := comparisonTable i f
  obtain ⟨g,hg,spec⟩ := predicate_of_finite (finite_query (poly_probe (poly_carrier i f)) t) (fun z => 0<z)
  refine ⟨g,hg,fun v => (spec v).trans ?_⟩
  change 0 < sturmAggregate (probe (carrier i v f)) (t.atEnv v) ↔ _
  rw [show t.atEnv v=signTerms i v f from comparisonTable_spec f i v]
  exact sturmAggregate_iff f hf i v

/-- Eliminate every binder of the project's actual real-polynomial language.
This is a qualitative construction; expanding the sign tables may require
exponential output even before all coordinates have been processed. -/
theorem quantifier_elimination (f : Formula) :
    ∃ g : Formula, g.depth=0 ∧ ∀ v : ℕ → ℝ, g.TrueAt v ↔ f.TrueAt v := by
  induction f with
  | bot => exact ⟨.bot,rfl,fun _ => Iff.rfl⟩
  | eq a b => exact ⟨.eq a b,rfl,fun _ => Iff.rfl⟩
  | le a b => exact ⟨.le a b,rfl,fun _ => Iff.rfl⟩
  | neg f ih =>
    obtain ⟨g,hd,h⟩ := ih
    exact ⟨.neg g,hd,fun v => not_congr (h v)⟩
  | conj a b ha hb =>
    obtain ⟨p,pd,hp⟩ := ha
    obtain ⟨q,qd,hq⟩ := hb
    exact ⟨.conj p q,by simp [Formula.depth,pd,qd],fun v => and_congr (hp v) (hq v)⟩
  | disj a b ha hb =>
    obtain ⟨p,pd,hp⟩ := ha
    obtain ⟨q,qd,hq⟩ := hb
    exact ⟨.disj p q,by simp [Formula.depth,pd,qd],fun v => or_congr (hp v) (hq v)⟩
  | ex i f ih =>
    obtain ⟨q,qd,hq⟩ := ih
    obtain ⟨g,gd,hg⟩ := eliminate_coordinate i q qd
    exact ⟨g,gd,fun v => (hg v).trans (exists_congr fun x => hq (Function.update v i x))⟩

end IsohedralPolycube.Search.Projection.Parametric
