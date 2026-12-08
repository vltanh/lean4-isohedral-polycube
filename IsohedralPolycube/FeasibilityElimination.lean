module

public import IsohedralPolycube.FrameFeasibility
public import IsohedralPolycube.QuantifierElimination

/-! Apply univariate root sampling and real elimination to the geometric feasibility matrix. -/

@[expose] public section
noncomputable section

namespace IsohedralPolycube.Search.Projection

/-- For each assignment to the first 593 coordinates, a finite sample suffices
in the last coordinate. -/
theorem pooled_fiber_iff (P : Polycube) (s : List Z3) (hs : s.Nodup) (hc : s.toFinset=P.cells) :
    HasIsohedralTiling (shape P.cells) ↔ ∃ v : ℕ → ℝ, (∀ k, 593≤k → v k=0) ∧
      ∃ x ∈ cellSamples (fiberRoots 593 v (pooledMatrix s)),
        (pooledMatrix s).TrueAt (Function.update v 593 x) := by
  rw [← pooledMatrix_iff_isohedral P s hs hc]
  constructor
  · rintro ⟨w,hw,hf⟩
    let v := Function.update w 593 0
    refine ⟨v,?_,(fiber_samples_iff _ (pooledMatrix_quantifier_free s) _ v).mp ?_⟩
    · intro k hk
      by_cases h : k=593
      · simp [v,h]
      · simp [v,h,Function.update_of_ne,hw k (by omega)]
    · refine ⟨w 593,?_⟩
      have e : Function.update v 593 (w 593)=w := by
        funext k; by_cases h : k=593 <;> simp [v,h,Function.update_of_ne]
      rwa [e]
  · rintro ⟨v,hv,x,_,h⟩
    exact ⟨_,fun k hk => by
      rw [Function.update_of_ne (show k≠593 by omega)]; exact hv k (by omega),h⟩

theorem pooled_probe_iff (P : Polycube) (s : List Z3) (hs : s.Nodup) (hc : s.toFinset=P.cells) :
    HasIsohedralTiling (shape P.cells) ↔ ∃ v : ℕ → ℝ, (∀ k, 593≤k → v k=0) ∧
      ∃ x ∈ rootsOf (probe (carrier 593 v (pooledMatrix s))),
        (pooledMatrix s).TrueAt (Function.update v 593 x) := by
  rw [pooled_fiber_iff P s hs hc]
  apply exists_congr
  intro v
  exact and_congr_right (fun _ => (fiber_samples_iff _ (pooledMatrix_quantifier_free s) _ v).symm.trans
    (fiber_probe_iff _ (pooledMatrix_quantifier_free s) _ v))

namespace Parametric

theorem recognition_by_elimination (P : Polycube) (s : List Z3) (hs : s.Nodup) (hc : s.toFinset=P.cells) :
    ∃ g : Formula, g.depth=0 ∧
      (∀ v : ℕ → ℝ, g.TrueAt v ↔ (existentialSentence s).TrueAt v) ∧
      (rationalTest g=true ↔ HasIsohedralTiling (shape P.cells)) := by
  obtain ⟨g,hd,h⟩ := quantifier_elimination (existentialSentence s)
  exact ⟨g,hd,h,(rationalTest_correct g hd).trans ((h _).trans (existentialSentence_iff_isohedral P s hs hc))⟩

end Parametric
end IsohedralPolycube.Search.Projection
