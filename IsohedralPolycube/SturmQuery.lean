module

public import IsohedralPolycube.SignQueries
public import IsohedralPolycube.RealAlgebra.Tarski

@[expose] public section
noncomputable section
namespace IsohedralPolycube.Search.Projection
open Polynomial TauCeti.Sturm

/-- A signed polynomial remainder sequence computes the query from coefficients
and signs. Its endpoints are outside every real root by Cauchy's bound. -/
def sturmAnswer (p g : Polynomial ℝ) : ℤ :=
  let B : ℝ := p.cauchyBound
  let cs := sturmSeq p (g*p.derivative)
  (signVariationsAt cs (-B) : ℤ) - signVariationsAt cs B

private theorem sign_cast (x : ℝ) : ((SignType.sign x : ℤ) : ℚ) = sgn x := by
  rcases lt_trichotomy x 0 with neg|rfl|pos
  · simp [sign_neg neg,sgn,neg]
  · simp [sgn]
  · simp [sign_pos pos, sgn, not_lt_of_gt pos, ne_of_gt pos]

theorem sturmAnswer_correct (p g : Polynomial ℝ) (hp : p≠0) :
    (sturmAnswer p g : ℚ) = tarskiQuery p g := by
  classical
  let B : ℝ := p.cauchyBound
  have pos : 0<B := by
    have h : (1:ℝ) ≤ B := by exact_mod_cast p.one_le_cauchyBound
    linarith
  have small (x : ℝ) (h : p.eval x=0) : -B<x ∧ x<B := by
    have nn := Polynomial.IsRoot.norm_lt_cauchyBound hp (show p.IsRoot x from h)
    have hv : ‖x‖ < B := by exact_mod_cast nn
    exact abs_lt.mp (by simpa only [Real.norm_eq_abs] using hv)
  have neg : p.eval (-B)≠0 := fun e => lt_irrefl _ (small _ e).1
  have plus : p.eval B≠0 := fun e => lt_irrefl _ (small _ e).2
  have eqn := sum_sign_sturmSeq p g (show -B<B by linarith) neg plus
  have drop : p.roots.toFinset.filter (fun r => -B<r ∧ r<B) = p.roots.toFinset :=
    Finset.filter_eq_self.mpr (fun r hr => small r (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hr)))
  rw [drop] at eqn
  change (((signVariationsAt _ (-B) : ℤ) - signVariationsAt _ B : ℤ) : ℚ) = _
  rw [eqn,Int.cast_sum]
  simp only [tarskiQuery,rootsOf,sign_cast]

def sturmAggregate (p : Polynomial ℝ) (w : QueryTerms) : ℚ :=
  (w.map fun c => c.1 * (sturmAnswer p c.2 : ℚ)).sum

theorem sturmAggregate_iff (f : Formula) (hf : f.depth=0) (i : ℕ) (v : ℕ → ℝ) :
    0 < sturmAggregate (probe (carrier i v f)) (signTerms i v f) ↔
      ∃ x : ℝ, f.TrueAt (Function.update v i x) := by
  have nz := probe_ne _ (carrier_ne f i v)
  simpa only [sturmAggregate,aggregate,sturmAnswer_correct _ _ nz] using positive_query_iff f hf i v

end IsohedralPolycube.Search.Projection
