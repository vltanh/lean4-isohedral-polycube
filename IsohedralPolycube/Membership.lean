module

public import IsohedralPolycube.Sentence

@[expose] public section

/-! Numerical semantics for the closed coverage and open packing predicates. -/
namespace IsohedralPolycube.Search

noncomputable def numericPoint (v : ℕ → ℝ) (x : Vec) : V :=
  WithLp.toLp 2 (fun k => (x k).val v)

private theorem axes_forall (r : Axis → Prop) : (∀ k ∈ axes, r k) ↔ ∀ k, r k := by
  constructor
  · intro h k
    apply h k
    fin_cases k <;> simp [axes]
  · exact fun h k _ => h k

private theorem list_sum_eq (s : List Z3) (j : Axis) (hs : s.Nodup) :
    ((s.map (fun z => (z j : ℚ))).sum : ℝ) = ∑ z ∈ s.toFinset, (z j : ℝ) := by
  induction s with
  | nil => simp
  | cons z s ih =>
    obtain ⟨hz,ht⟩ := List.nodup_cons.mp hs
    simp [hz, ih ht]

private theorem card_eq_length (s : List Z3) (hs : s.Nodup) :
    s.toFinset.card = s.length := by
  induction s with
  | nil => simp
  | cons z s ih =>
    obtain ⟨hz,ht⟩ := List.nodup_cons.mp hs
    simp [hz, ih ht]

theorem centroidCoordinate_val (s : List Z3) (hs : s.Nodup) (k : Axis) :
    (centroidCoordinate s k : ℝ) = (centre s.toFinset) k := by
  change (((s.map (fun z => (z k : ℚ))).sum / (s.length : ℚ) : ℚ) : ℝ) =
    (∑ z ∈ s.toFinset, (z k : ℝ)) / (s.toFinset.card : ℝ)
  rw [Rat.cast_div, list_sum_eq s k hs, card_eq_length s hs]
  norm_num

/-- A common numerical specification for both values of the open/closed flag. -/
theorem member_numeric (s : List Z3) (v : ℕ → ℝ) (x : Vec) (o : Bool) :
    (member s o x).TrueAt v ↔ ∃ z ∈ s, ∀ k : Axis,
      let y := (x k).val v + (centroidCoordinate s k : ℝ) - (z k : ℝ)
      if o then |y| < 1/2 else |y| ≤ 1/2 := by
  unfold member
  rw [anyF_spec]
  apply exists_congr
  intro z
  apply and_congr_right
  intro _
  rw [allF_spec, axes_forall]
  apply forall_congr'
  intro k
  cases o <;>
    simp [both, ltF, Formula.TrueAt, Term.val, abs_le, abs_lt, sub_eq_add_neg, add_assoc] <;>
    norm_num

/-- The strict test ranges over the union of open constituent cubes. -/
def openVoxels (s : Finset Z3) : Set V :=
  {x | ∃ z ∈ s, ∀ k : Axis, |x k + (centre s) k - (z k : ℝ)| < 1/2}

theorem member_closed (s : List Z3) (hs : s.Nodup) (v : ℕ → ℝ) (x : Vec) :
    (member s false x).TrueAt v ↔ numericPoint v x ∈ shape s.toFinset := by
  rw [member_numeric]
  change (∃ z ∈ s, ∀ k : Axis, |(x k).val v + (centroidCoordinate s k : ℝ) - (z k : ℝ)| ≤ 1/2) ↔
    ∃ z ∈ s.toFinset, ∀ k : Axis, |(x k).val v + (centre s.toFinset) k - (z k : ℝ)| ≤ 1/2
  simp only [List.mem_toFinset, centroidCoordinate_val s hs]

theorem member_open (s : List Z3) (hs : s.Nodup) (v : ℕ → ℝ) (x : Vec) :
    (member s true x).TrueAt v ↔ numericPoint v x ∈ openVoxels s.toFinset := by
  rw [member_numeric]
  change (∃ z ∈ s, ∀ k : Axis, |(x k).val v + (centroidCoordinate s k : ℝ) - (z k : ℝ)| < 1/2) ↔
    ∃ z ∈ s.toFinset, ∀ k : Axis, |(x k).val v + (centre s.toFinset) k - (z k : ℝ)| < 1/2
  simp only [List.mem_toFinset, centroidCoordinate_val s hs]

end IsohedralPolycube.Search
