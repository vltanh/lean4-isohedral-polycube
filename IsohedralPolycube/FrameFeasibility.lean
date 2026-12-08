module

public import IsohedralPolycube.ProjectionEncoding
public import IsohedralPolycube.TapeComposition

@[expose] public section
namespace IsohedralPolycube.Search.Projection

/-- A single pool of 594 unknowns serves all 48 branches. On a shorter branch
the final coordinates are fixed to the zero initial environment of its search. -/
def zeroPadding (q : ℕ) : Formula :=
  allF ((List.range 594).filter fun i => decide (pointStart q ≤ i)) fun i =>
    .eq (.var i) (.const 0)

def pooledMatrix (s : List Z3) : Formula := anyF (List.range 48) fun j =>
  .conj (zeroPadding (j+1)) (frameMatrix s (j+1))

/-- Feasibility of a Boolean combination of rational polynomial comparisons
on 594 real inputs. Identifiers outside the input tuple are read as zero. -/
def feasible (f : Formula) : Prop :=
  ∃ v : ℕ → ℝ, (∀ k, 594 ≤ k → v k = 0) ∧ f.TrueAt v

private theorem padding_iff (q : ℕ) (v : ℕ → ℝ) :
    (zeroPadding q).TrueAt v ↔ ∀ k, pointStart q ≤ k → k < 594 → v k = 0 := by
  simp only [zeroPadding,allF_spec,List.mem_filter,List.mem_range,decide_eq_true_eq,
    Formula.TrueAt,Term.val,Rat.cast_zero]
  constructor
  · intro h k hd hk; exact h k ⟨hk,hd⟩
  · rintro h k ⟨hk,hd⟩; exact h k hd hk

theorem pooledMatrix_quantifier_free (s : List Z3) : (pooledMatrix s).depth = 0 := by
  have pad (xs : List ℕ) : (allF xs (fun i => Formula.eq (.var i) (.const 0))).depth=0 := by
    induction xs with
    | nil => rfl
    | cons x xs ih => exact (congrArg (max 0) ih).trans rfl
  have cols (xs : List ℕ) :
      (anyF xs fun j => .conj (zeroPadding (j+1)) (frameMatrix s (j+1))).depth=0 := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change max (max (zeroPadding (x+1)).depth (frameMatrix s (x+1)).depth)
        (anyF xs fun j => .conj (zeroPadding (j+1)) (frameMatrix s (j+1))).depth = 0
      rw [frameMatrix_quantifier_free, show (zeroPadding (x+1)).depth = 0 from pad _, ih]
      rfl
  exact cols _

theorem pooledMatrix_iff_isohedral (P : Polycube) (s : List Z3) (hs : s.Nodup)
    (hc : s.toFinset = P.cells) : feasible (pooledMatrix s) ↔ HasIsohedralTiling (shape P.cells) := by
  apply Iff.trans _ (existentialSentence_iff_isohedral P s hs hc)
  simp only [feasible,pooledMatrix,existentialSentence,anyF_spec,Formula.TrueAt,padding_iff,
    frameBranch,exists_block,List.mem_range]
  constructor
  · rintro ⟨v,hv,j,hj,hp,hf⟩
    exact ⟨j,hj,v,fun k hk => by
      by_cases h : k < 594
      · exact hp k (by omega) h
      · exact hv k (by omega),hf⟩
  · rintro ⟨j,hj,v,hv,hf⟩
    have bound := frame_variable_bound j (List.mem_range.mpr hj)
    exact ⟨v,fun k hk => hv k (by omega),j,hj,fun k hk _ => hv k (by omega),hf⟩

/-- The complete prefix-word bound also covers the Boolean disjunction and the
zero-padding equalities in the single matrix passed to the feasibility solver. -/
theorem pooledMatrix_encoding_polynomial :
    ∃ C : ℕ, ∀ s : List Z3, (formulaCode (pooledMatrix s)).length ≤
      C*((voxelsCode s).length+1)^78336 := by
  obtain ⟨C,hC⟩ := frameMatrix_polynomial_encoding
  let fixed (j : ℕ) := (natCode 5).length+(natCode 4).length+(formulaCode (zeroPadding (j+1))).length
  let cost := ((List.range 48).map fixed).sum+(formulaCode .bot).length
  refine ⟨48*C+cost, fun s => ?_⟩
  let B := ((voxelsCode s).length+1)^78336
  have fold (xs : List ℕ) (hx : ∀ j ∈ xs, j ∈ List.range 48) :
      (formulaCode (anyF xs fun j => .conj (zeroPadding (j+1)) (frameMatrix s (j+1)))).length ≤
        xs.length*(C*B)+(xs.map fixed).sum+(formulaCode .bot).length := by
    induction xs with
    | nil => simp [anyF]
    | cons j xs ih =>
      have hj := hC s j (hx j (by simp))
      have tail := ih (fun k hk => hx k (by simp [hk]))
      change (formulaCode (.disj (.conj (zeroPadding (j+1)) (frameMatrix s (j+1)))
        (anyF xs fun k => .conj (zeroPadding (k+1)) (frameMatrix s (k+1))))).length ≤ _
      simp only [formulaCode,List.length_append,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,fixed] at *
      dsimp only [B] at *
      omega
  have h := fold (List.range 48) (fun _ hx => hx)
  have pos : 1 ≤ B := Nat.succ_le_of_lt (by dsimp [B]; positivity)
  have fixed_le := Nat.mul_le_mul_left cost pos
  change _ ≤ (48*C+cost)*B
  rw [Nat.add_mul]
  simp only [List.length_range] at h
  change (formulaCode (pooledMatrix s)).length ≤ 48*(C*B)+((List.range 48).map fixed).sum+(formulaCode .bot).length at h
  dsimp only [cost] at fixed_le ⊢
  rw [Nat.mul_assoc]
  omega

def FrameFeasibilityDecision : Prop :=
  BinaryPolytime (fun f : QuantifierFreeFormula => formulaCode f.val) (fun f => feasible f.val)

/-- A route through a single fixed-dimensional real feasibility call, with
the writer and decision machine charged on their actual encoded inputs. -/
theorem recognition_of_frame_feasibility (decision : FrameFeasibilityDecision)
    (writer : PolynomialWriter voxelsCode (fun s => formulaCode (pooledMatrix s))) :
    PolynomialIsohedralRecognition := by
  let F (s : List Z3) : QuantifierFreeFormula := ⟨pooledMatrix s,pooledMatrix_quantifier_free s⟩
  obtain ⟨m,C,k,run⟩ := binaryPolytime_precompose voxelsCode (fun f : QuantifierFreeFormula => formulaCode f.val)
    F (fun f => feasible f.val) writer decision
  refine ⟨m,C,k,?_⟩
  intro P s hs hc
  obtain ⟨b,hb,ans⟩ := run s
  exact ⟨b,hb,ans.trans (pooledMatrix_iff_isohedral P s hs hc)⟩

end IsohedralPolycube.Search.Projection
