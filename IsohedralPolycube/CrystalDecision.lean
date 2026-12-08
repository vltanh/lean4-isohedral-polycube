module

public import IsohedralPolycube.MatrixDecoding
public import IsohedralPolycube.MatrixEncoding

@[expose] public section

namespace IsohedralPolycube
open Search

/-- The constructed sentence holds exactly when the polycube admits a bounded
crystallographic presentation with the prescribed determinant and norm bounds.
This equivalence has no geometric extraction or complexity hypothesis. -/
theorem sentence_iff_bounded_crystal (P : Polycube) (s : List Z3) (hs : s.Nodup)
    (hc : s.toFinset = P.cells) :
    (Search.sentence s).TrueAt (fun _ => 0) ↔ Nonempty (Crystal P) := by
  rw [Search.sentence, Search.anyF_spec]
  constructor
  · rintro ⟨j,hj,h⟩
    let q := j+1
    have small : q ≤ 48 := List.mem_range.mp hj
    have pos : 0 < q := Nat.zero_lt_succ _
    obtain ⟨v,F,hm,coords,⟨a⟩,cov,pack,bn,en,tn⟩ :=
      decodeBranchWitness matrixDecoding P s hs hc q pos h
    have len : s.length = P.cells.card := (card_eq_length s hs).symm.trans (congrArg Finset.card hc)
    have det := (detTest_numeric v ((q : ℚ)*(s.length : ℚ))).1 hm.2.2.1
    rw [coords.det_basis] at det
    push_cast at det
    rw [len] at det
    have d : |LinearMap.det F.basis.toLinearMap| = ((q * P.cells.card : ℕ) : ℝ) := by
      push_cast
      rcases det with e|e <;> rw [e] <;> simp [abs_of_nonneg (by positivity : 0 ≤ (q:ℝ)*(P.cells.card:ℝ))]
    exact ⟨⟨q,small,F,a,cov,pack,d,bn,en,tn⟩⟩
  · rintro ⟨C⟩
    have pos : 0 < C.q := Nat.zero_lt_of_lt C.f.base.isLt
    refine ⟨C.q-1,List.mem_range.mpr (by have := C.small; omega),?_⟩
    rw [show C.q-1+1=C.q by omega]
    exact branchCompleteness_of_matrices matrixEncoding P s hs hc C C.localChecks

/-- On arbitrary face-connected polycubes, extraction of a bounded crystal is
the only geometric hypothesis for equivalence with the implemented sentence. -/
theorem sentence_correct_of_extraction (extract : FrameExtraction)
    (P : Polycube) (s : List Z3) (hs : s.Nodup) (hc : s.toFinset = P.cells) :
    (Search.sentence s).TrueAt (fun _ => 0) ↔ HasIsohedralTiling (shape P.cells) :=
  ⟨sentence_sound P s hs hc, fun h => (sentence_iff_bounded_crystal P s hs hc).2 (extract P h)⟩

/-- A single binary Turing machine recognizes unrestricted isohedral tilings
in polynomial time if bounded frame extraction, bounded real decision, and
polynomial-time compilation into the explicit formula all hold. -/
theorem polynomialRecognition_of_extraction (extract : FrameExtraction)
    (decision : BoundedRealDecision) (compiler : CompilerBound) : PolynomialIsohedralRecognition :=
  polynomialRecognition_of_matrices extract matrixDecoding matrixEncoding decision compiler

end IsohedralPolycube
