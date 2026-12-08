module

public import IsohedralPolycube.FrameFeasibility

@[expose] public section
noncomputable section
namespace IsohedralPolycube.Search.Projection

/-- Specialize every coordinate except i. The resulting genuine univariate
polynomial can have arbitrary degree and may specialize identically to zero. -/
def fiberTerm (i : ℕ) (v : ℕ → ℝ) : Term → Polynomial ℝ
  | .const c => Polynomial.C (c : ℝ)
  | .var j => if i=j then Polynomial.X else Polynomial.C (v j)
  | .add a b => fiberTerm i v a + fiberTerm i v b
  | .mul a b => fiberTerm i v a * fiberTerm i v b

theorem eval_fiber (t : Term) (i : ℕ) (v : ℕ → ℝ) (x : ℝ) :
    (fiberTerm i v t).eval x = t.val (Function.update v i x) := by
  induction t with
  | const => simp [fiberTerm,Term.val]
  | var j => by_cases e : j=i <;> simp [fiberTerm,Term.val,Function.update,e,eq_comm]
  | add a b ha hb => simp [fiberTerm,Term.val,ha,hb]
  | mul a b ha hb => simp [fiberTerm,Term.val,ha,hb]

def rootsOf (p : Polynomial ℝ) : Finset ℝ := p.roots.toFinset

def fiberRoots (i : ℕ) (v : ℕ → ℝ) : Formula → Finset ℝ
  | .bot => ∅
  | .eq a b | .le a b => rootsOf (fiberTerm i v a - fiberTerm i v b)
  | .neg f | .ex _ f => fiberRoots i v f
  | .conj f g | .disj f g => fiberRoots i v f ∪ fiberRoots i v g

/-- All thresholds, both exterior rays, and every potential bounded interval.
The zero sample handles an empty threshold set. -/
def sampleWith (between : ℝ → ℝ → ℝ) (R : Finset ℝ) : Finset ℝ :=
  ((({0} ∪ R) ∪ R.image (·-1)) ∪ R.image (·+1)) ∪ (R ×ˢ R).image (fun z => between z.1 z.2)

def cellSamples := sampleWith (fun a b => (a+b)/2)

def inCell (x y z : ℝ) : Prop := (x≤z ↔ y≤z) ∧ (z≤x ↔ z≤y)

theorem cell_witness_for (R : Finset ℝ) (x : ℝ) (between : ℝ → ℝ → ℝ)
    (inside : ∀ a ∈ R, ∀ b ∈ R, a<b → a < between a b ∧ between a b < b) :
    ∃ y ∈ sampleWith between R, ∀ z ∈ R, inCell x y z := by
  classical
  by_cases hit : x∈R
  · exact ⟨x,by simp [sampleWith,hit],fun _ _ => ⟨Iff.rfl,Iff.rfl⟩⟩
  have distinct (z) (hz : z∈R) : x ≠ z := fun he => hit (by simpa [he] using hz)
  let L := R.filter (·<x)
  let H := R.filter (x<·)
  by_cases hl : L.Nonempty
  · let a := L.max' hl
    have ha : a∈R ∧ a<x := Finset.mem_filter.mp (L.max'_mem hl)
    by_cases hh : H.Nonempty
    · let b := H.min' hh
      have hb : b∈R ∧ x<b := Finset.mem_filter.mp (H.min'_mem hh)
      obtain ⟨lo,up⟩ := inside a ha.1 b hb.1 (ha.2.trans hb.2)
      refine ⟨between a b,?_,?_⟩
      · apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha.1,hb.1⟩,rfl⟩
      · intro z hz
        rcases lt_or_gt_of_ne (distinct z hz) with h|h
        · have bound : b≤z := H.min'_le z (Finset.mem_filter.mpr ⟨hz,h⟩)
          unfold inCell
          constructor <;> constructor <;> intro h' <;> linarith [ha.2,hb.2]
        · have bound : z≤a := L.le_max' z (Finset.mem_filter.mpr ⟨hz,h⟩)
          unfold inCell
          constructor <;> constructor <;> intro h' <;> linarith [ha.2,hb.2]
    · refine ⟨a+1,?_,?_⟩
      · have hm : a+1 ∈ R.image (·+1) := Finset.mem_image.mpr ⟨a,ha.1,rfl⟩
        simp [sampleWith,hm]
      · intro z hz
        have below : z<x := by
          rcases lt_or_gt_of_ne (distinct z hz) with h|h
          · exact False.elim (hh ⟨z,Finset.mem_filter.mpr ⟨hz,h⟩⟩)
          · exact h
        have bound : z≤a := L.le_max' z (Finset.mem_filter.mpr ⟨hz,below⟩)
        unfold inCell
        constructor <;> constructor <;> intro h' <;> linarith
  · by_cases hh : H.Nonempty
    · let b := H.min' hh
      have hb : b∈R ∧ x<b := Finset.mem_filter.mp (H.min'_mem hh)
      refine ⟨b-1,?_,?_⟩
      · have hm : b-1 ∈ R.image (·-1) := Finset.mem_image.mpr ⟨b,hb.1,rfl⟩
        simp [sampleWith,hm]
      · intro z hz
        have above : x<z := by
          rcases lt_or_gt_of_ne (distinct z hz) with h|h
          · exact h
          · exact False.elim (hl ⟨z,Finset.mem_filter.mpr ⟨hz,h⟩⟩)
        have bound : b≤z := H.min'_le z (Finset.mem_filter.mpr ⟨hz,above⟩)
        unfold inCell
        constructor <;> constructor <;> intro h' <;> linarith
    · refine ⟨0,by simp [sampleWith],?_⟩
      intro z hz
      rcases lt_or_gt_of_ne (distinct z hz) with h|h
      · exact False.elim (hh ⟨z,Finset.mem_filter.mpr ⟨hz,h⟩⟩)
      · exact False.elim (hl ⟨z,Finset.mem_filter.mpr ⟨hz,h⟩⟩)

private theorem root_in_cell (p : Polynomial ℝ) (hn : p ≠ 0) {x y z : ℝ}
    (cuts : ∀ r ∈ rootsOf p, inCell x y r) (hz : z∈Set.uIcc x y) (he : p.eval z=0) : x=y := by
  have h := cuts z (by simpa [rootsOf] using (Polynomial.mem_roots hn).mpr he)
  rcases Set.mem_uIcc.mp hz with ⟨xz,zy⟩|⟨yz,zx⟩
  · exact le_antisymm (xz.trans zy) ((h.1.mp xz).trans (h.2.mpr zy))
  · exact le_antisymm ((h.1.mpr yz).trans (h.2.mp zx)) (yz.trans zx)

private theorem signs_constant (p : Polynomial ℝ) {x y : ℝ}
    (cuts : ∀ r ∈ rootsOf p, inCell x y r) :
    (p.eval x = 0 ↔ p.eval y = 0) ∧ (p.eval x ≤ 0 ↔ p.eval y ≤ 0) := by
  by_cases zero : p=0
  · simp [zero]
  by_cases xy : x=y
  · simp [xy]
  have away (z) (hz : z∈Set.uIcc x y) : p.eval z ≠ 0 := fun he => xy (root_in_cell p zero cuts hz he)
  have xz := away x Set.left_mem_uIcc
  have yz := away y Set.right_mem_uIcc
  have noCross : (0:ℝ) ∉ Set.uIcc (p.eval x) (p.eval y) := by
    intro h
    obtain ⟨z,hz,he⟩ := intermediate_value_uIcc p.continuous.continuousOn h
    exact away z hz he
  refine ⟨iff_of_false xz yz,?_⟩
  constructor
  · intro h; by_contra hn
    exact noCross (Set.mem_uIcc.mpr (Or.inl ⟨h,(lt_of_not_ge hn).le⟩))
  · intro h; by_contra hn
    exact noCross (Set.mem_uIcc.mpr (Or.inr ⟨h,(lt_of_not_ge hn).le⟩))

theorem fiber_constant (f : Formula) (hf : f.depth=0) (i : ℕ) (v : ℕ → ℝ) {x y : ℝ}
    (h : ∀ r ∈ fiberRoots i v f, inCell x y r) :
    f.TrueAt (Function.update v i x) ↔ f.TrueAt (Function.update v i y) := by
  induction f with
  | bot => rfl
  | eq a b =>
    have s := (signs_constant (fiberTerm i v a - fiberTerm i v b) h).1
    simpa [Formula.TrueAt,Polynomial.eval_sub,eval_fiber,sub_eq_zero] using s
  | le a b =>
    have s := (signs_constant (fiberTerm i v a - fiberTerm i v b) h).2
    simpa [Formula.TrueAt,Polynomial.eval_sub,eval_fiber,sub_nonpos] using s
  | neg f ih => exact not_congr (ih hf h)
  | conj a b ha hb | disj a b ha hb =>
    change max a.depth b.depth=0 at hf
    have A := ha (by omega) (fun r hr => h r (Finset.mem_union_left _ hr))
    have B := hb (by omega) (fun r hr => h r (Finset.mem_union_right _ hr))
    first | exact and_congr A B | exact or_congr A B
  | ex j f _ => simp [Formula.depth] at hf

/-- Exact lifting over any fixed base tuple for a Boolean combination of
polynomial comparisons. The finite set depends on the base through specialized
real roots. It includes sections, open sectors, and identically zero atoms. -/
theorem fiber_samples_iff (f : Formula) (hf : f.depth=0) (i : ℕ) (v : ℕ → ℝ) :
    (∃ x : ℝ, f.TrueAt (Function.update v i x)) ↔
      ∃ x ∈ cellSamples (fiberRoots i v f), f.TrueAt (Function.update v i x) := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨y,hy,c⟩ := cell_witness_for (fiberRoots i v f) x (fun a b => (a+b)/2) (by intro a _ b _ ab; constructor <;> linarith)
    exact ⟨y,hy,(fiber_constant f hf i v c).mp hx⟩
  · rintro ⟨x,_,hx⟩; exact ⟨x,hx⟩

/-- The remaining real feasibility question can be lifted over 593 base
coordinates by checking a finite fiber in the last coordinate. -/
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

end IsohedralPolycube.Search.Projection
