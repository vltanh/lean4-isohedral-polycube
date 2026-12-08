module

public import IsohedralPolycube.RealFibers

@[expose] public section
noncomputable section
local attribute [instance] Classical.propDecidable
namespace IsohedralPolycube.Search.Projection
open Polynomial

/-- Identically zero specialized polynomials contribute no isolated roots. -/
def nonzeroPart (p : Polynomial ℝ) := if p=0 then 1 else p

private theorem part_ne (p : Polynomial ℝ) : nonzeroPart p ≠ 0 := by
  by_cases h : p=0 <;> simp [nonzeroPart,h]

private theorem root_part (p : Polynomial ℝ) (x : ℝ) :
    (nonzeroPart p).eval x=0 ↔ x∈rootsOf p := by
  by_cases h : p=0
  · simp [nonzeroPart,h,rootsOf]
  · simpa [nonzeroPart,h,rootsOf] using (Polynomial.mem_roots h (a := x)).symm

def carrier (i : ℕ) (v : ℕ → ℝ) : Formula → Polynomial ℝ
  | .bot => 1
  | .eq a b | .le a b => nonzeroPart (fiberTerm i v a - fiberTerm i v b)
  | .neg f | .ex _ f => carrier i v f
  | .conj f g | .disj f g => carrier i v f * carrier i v g

theorem carrier_ne (f : Formula) (i : ℕ) (v : ℕ → ℝ) : carrier i v f ≠ 0 := by
  induction f <;> simp_all [carrier,part_ne]

private theorem carrier_root (f : Formula) (i : ℕ) (v : ℕ → ℝ) (x : ℝ) :
    (carrier i v f).eval x=0 ↔ x ∈ fiberRoots i v f := by
  induction f <;> simp_all only [carrier,fiberRoots,root_part,eval_mul,mul_eq_zero,
    Finset.mem_union,eval_one,one_ne_zero,Finset.notMem_empty]

/-- The derivative supplies a sample in every bounded open interval between
consecutive roots. The translates supply both unbounded intervals. -/
def probe (p : Polynomial ℝ) : Polynomial ℝ :=
  X * p * nonzeroPart p.derivative * p.comp (X+1) * p.comp (X-1)

private theorem shifted_ne (p : Polynomial ℝ) (h : p≠0) (a : ℝ) : p.comp (X+C a) ≠ 0 := by
  intro z
  have back := congrArg (fun q : Polynomial ℝ => q.comp (X-C a)) z
  apply h
  simpa [Polynomial.comp_assoc] using back

theorem probe_ne (p : Polynomial ℝ) (hn : p ≠ 0) : probe p ≠ 0 := by
  have plus : p.comp (X+1) ≠ 0 := by simpa using shifted_ne p hn 1
  have minus : p.comp (X-1) ≠ 0 := by simpa [sub_eq_add_neg] using shifted_ne p hn (-1)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero X_ne_zero hn) (part_ne _)) plus) minus

private def betweenRoot (p : Polynomial ℝ) (a b : ℝ) :=
  if h : ∃ x : ℝ, a<x ∧ x<b ∧ p.derivative.eval x=0 then Classical.choose h else a

private theorem derivative_inside (p : Polynomial ℝ) (a b : ℝ) (ab : a<b)
    (ha : p.eval a=0) (hb : p.eval b=0) :
    a<betweenRoot p a b ∧ betweenRoot p a b<b ∧ p.derivative.eval (betweenRoot p a b)=0 := by
  obtain ⟨c,⟨ac,cb⟩,hc⟩ := exists_hasDerivAt_eq_zero ab p.continuous.continuousOn
    (ha.trans hb.symm) (fun x _ => p.hasDerivAt x)
  have h : ∃ x : ℝ, a<x ∧ x<b ∧ p.derivative.eval x=0 := ⟨c,ac,cb,hc⟩
  simpa [betweenRoot,h] using Classical.choose_spec h

private theorem derivative_ne (p : Polynomial ℝ) (hp : p≠0) (a : ℝ) (ha : p.eval a=0) :
    p.derivative ≠ 0 := by
  intro h
  obtain eqn := Polynomial.eq_C_of_derivative_eq_zero h
  have z : p.coeff 0 = 0 := by simpa only [eval_C] using (congrArg (Polynomial.eval a) eqn).symm.trans ha
  exact hp (eqn.trans (by simp [z]))

/-- A finite test at roots of one polynomial, obtained using only ring
operations, differentiation, degree-zero tests and two integer shifts. -/
theorem fiber_probe_iff (f : Formula) (hf : f.depth=0) (i : ℕ) (v : ℕ → ℝ) :
    (∃ x : ℝ, f.TrueAt (Function.update v i x)) ↔
      ∃ x ∈ rootsOf (probe (carrier i v f)), f.TrueAt (Function.update v i x) := by
  classical
  let p := carrier i v f
  let R := fiberRoots i v f
  have nz : p≠0 := carrier_ne f i v
  have hr (a : ℝ) (ha : a∈R) : p.eval a=0 := (carrier_root f i v a).mpr ha
  constructor
  · rintro ⟨x,hx⟩
    have mid (a : ℝ) (ha : a∈R) (b : ℝ) (hb : b∈R) (ab : a<b) :=
      derivative_inside p a b ab (hr a ha) (hr b hb)
    let choose (a b : ℝ) := if a<b then betweenRoot p a b else a
    obtain ⟨y,hy,cut⟩ := cell_witness_for R x choose (by
      intro a ha b hb ab
      obtain ⟨l,u,_⟩ := mid a ha b hb ab
      simp [choose,ab,l,u])
    refine ⟨y,?_,(fiber_constant f hf i v cut).mp hx⟩
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots (probe_ne p nz)).mpr
    change (probe p).eval y=0
    simp only [sampleWith,Finset.mem_union,Finset.mem_singleton,Finset.mem_image] at hy
    rcases hy with ((((rfl | yR) | ⟨a,ha,rfl⟩) | ⟨a,ha,rfl⟩) | ⟨⟨a,b⟩,hab,rfl⟩)
    · simp [probe]
    · simp [probe,hr y yR]
    · simp [probe,eval_comp,hr a ha]
    · simp [probe,eval_comp,hr a ha]
    · obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
      by_cases ab : a<b
      · have rd := (mid a ha b hb ab).2.2
        have dn := derivative_ne p nz a (hr a ha)
        simp [choose,ab,probe,nonzeroPart,dn,rd]
      · simp [choose,ab,probe,hr a ha]
  · rintro ⟨x,_,h⟩; exact ⟨x,h⟩

theorem pooled_probe_iff (P : Polycube) (s : List Z3) (hs : s.Nodup) (hc : s.toFinset=P.cells) :
    HasIsohedralTiling (shape P.cells) ↔ ∃ v : ℕ → ℝ, (∀ k, 593≤k → v k=0) ∧
      ∃ x ∈ rootsOf (probe (carrier 593 v (pooledMatrix s))),
        (pooledMatrix s).TrueAt (Function.update v 593 x) := by
  rw [pooled_fiber_iff P s hs hc]
  apply exists_congr
  intro v
  exact and_congr_right (fun _ => (fiber_samples_iff _ (pooledMatrix_quantifier_free s) _ v).symm.trans
    (fiber_probe_iff _ (pooledMatrix_quantifier_free s) _ v))

end IsohedralPolycube.Search.Projection
