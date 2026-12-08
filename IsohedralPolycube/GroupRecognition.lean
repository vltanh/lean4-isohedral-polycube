module

public import IsohedralPolycube.Bieberbach
public import IsohedralPolycube.FiniteHolonomy
public import IsohedralPolycube.TranslationOrbits
public import IsohedralPolycube.LatticeCoordinates
public import IsohedralPolycube.PeriodicVolume
public import IsohedralPolycube.CrystalDecision
public import IsohedralPolycube.TapeComposition

@[expose] public section
noncomputable section

namespace IsohedralPolycube

/-- The three-dimensional crystallographic group theorem. Its translation
subgroup has rank three and index at most 48. The statement is independent
of polycubes, choice of a reduced basis and real decision procedures. -/
def CrystallographicLattice3 : Prop :=
  ∀ G : Subgroup Rigid,
    (∀ R : ℝ, {g : Rigid | g ∈ G ∧ ‖g 0‖ ≤ R}.Finite) →
    (∃ R : ℝ, ∀ x : V, ∃ g ∈ G, dist x (g 0) ≤ R) →
    ∃ A : V ≃ₗ[ℝ] V,
      (∀ v : V, slide v ∈ G ↔ ∃ z : Z3, A (zvec z) = v) ∧
      ∃ r : Fin 48 → G, ∀ g : G, ∃ i z, g.val = slide (A (zvec z)) * (r i).val

/-- All tile-specific parts of bounded frame extraction follow from the
rank and index theorem for crystallographic groups. -/
theorem frameExtraction_of_lattice (latticeTheorem : CrystallographicLattice3) :
    FrameExtraction := by
  intro P h
  obtain ⟨G,finite,dense,_,cover,pack⟩ := isohedral_proper_cocompact_action P h
  obtain ⟨A,transA,r,cosetA⟩ := latticeTheorem G finite ⟨_,dense⟩
  obtain ⟨B,same,reduced⟩ := exists_reduced_lattice_columns A
  obtain ⟨H,h₀,h₁,h₂,short₀,short₁⟩ := reduced_coordinates_of_columns B reduced
  have lattice (v : V) : slide v ∈ G ↔ ∃ z : Z3, B (zvec z) = v := by
    change slide v ∈ G ↔ v ∈ latticeVectors B
    rw [same]
    exact transA v
  have cosets : ∃ s : Fin 48 → G, ∀ g : G, ∃ i z, g.val = slide (B (zvec z)) * (s i).val := by
    refine ⟨r,?_⟩
    intro g
    obtain ⟨i,z,hz⟩ := cosetA g
    have hm : A (zvec z) ∈ latticeVectors B := same.symm ▸
      (show A (zvec z) ∈ latticeVectors A from ⟨z,rfl⟩)
    obtain ⟨w,hw⟩ := hm
    change B (zvec w) = A (zvec z) at hw
    exact ⟨i,w,by rw [hw]; exact hz⟩
  obtain ⟨q,F,small,eq,⟨a⟩,covers,packs⟩ :=
    periodic_frame_of_translation_cosets P G B lattice cosets cover pack
  subst B
  exact F.exists_crystal_of_reduced_periodic_tiling P small a covers packs H
    h₀ h₁ h₂ short₀ short₁

/-- Exact recognition of unrestricted isohedral tilings, conditional on the
group-theoretic lattice input. -/
theorem sentence_correct_of_lattice (latticeTheorem : CrystallographicLattice3)
    (P : Polycube) (s : List Z3) (hs : s.Nodup) (hc : s.toFinset = P.cells) :
    (Search.sentence s).TrueAt (fun _ => 0) ↔ HasIsohedralTiling (shape P.cells) :=
  sentence_correct_of_extraction (frameExtraction_of_lattice latticeTheorem) P s hs hc

/-- Single-tape polynomial-time unrestricted recognition from the crystallographic
rank and index theorem, bounded real decision and a writer for the actual sentence. -/
theorem polynomialRecognition_of_lattice_and_writer
    (latticeTheorem : CrystallographicLattice3) (decision : BoundedRealDecision)
    (writer : PolynomialWriter voxelsCode (fun s => formulaCode (Search.sentence s))) :
    PolynomialIsohedralRecognition :=
  polynomialRecognition_of_extraction (frameExtraction_of_lattice latticeTheorem) decision
    (compilerBound_of_writer writer)

/-- Qualitative first Bieberbach theorem in dimension three. For a properly
discontinuous Euclidean group with relatively dense orbit, the set of linear
parts is finite. There is no cardinality or lattice conclusion in the input. -/
def BieberbachFiniteHolonomy3 : Prop :=
  ∀ G : Subgroup Rigid,
    (∀ R : ℝ, {g : Rigid | g ∈ G ∧ ‖g 0‖ ≤ R}.Finite) →
    (∃ R : ℝ, ∀ x : V, ∃ g ∈ G, dist x (g 0) ≤ R) →
    (Set.range (fun g : G => g.val.toRealLinearIsometryEquiv)).Finite

/-- The qualitative first Bieberbach theorem suffices for all basis and
index information used by the finite search. -/
theorem crystallographicLattice_of_finiteHolonomy (h : BieberbachFiniteHolonomy3) :
    CrystallographicLattice3 := by
  intro G proper dense
  exact translation_lattice_of_finite_linear_parts G proper dense (h G proper dense)

/-- For a valid voxel list, qualitative finiteness of the crystallographic
point group suffices for exact geometric recognition by the real sentence. -/
theorem sentence_correct_of_finiteHolonomy (h : BieberbachFiniteHolonomy3)
    (P : Polycube) (s : List Z3) (hs : s.Nodup) (hc : s.toFinset = P.cells) :
    (Search.sentence s).TrueAt (fun _ => 0) ↔ HasIsohedralTiling (shape P.cells) :=
  sentence_correct_of_lattice (crystallographicLattice_of_finiteHolonomy h) P s hs hc

/-- Single-tape recognition from qualitative crystallographic finiteness,
bounded real decision, and a polynomial-time writer for the exact sentence. -/
theorem polynomialRecognition_of_finiteHolonomy
    (h : BieberbachFiniteHolonomy3) (decision : BoundedRealDecision)
    (writer : PolynomialWriter voxelsCode (fun s => formulaCode (Search.sentence s))) :
    PolynomialIsohedralRecognition :=
  polynomialRecognition_of_lattice_and_writer (crystallographicLattice_of_finiteHolonomy h)
    decision writer

/-- Every isohedral polycube tiling admits a bounded frame for the explicit
finite search, including tilings with arbitrary real placements. -/
theorem frameExtraction : FrameExtraction :=
  frameExtraction_of_lattice (crystallographicLattice_of_finiteHolonomy
    crystallographic_linear_parts_finite)

/-- On valid voxel lists, truth of the generated sentence is exactly
existence of an unrestricted isohedral tiling of Euclidean three-space. -/
theorem sentence_iff_isohedral (P : Polycube) (s : List Z3) (hs : s.Nodup)
    (hc : s.toFinset = P.cells) :
    (Search.sentence s).TrueAt (fun _ => 0) ↔ HasIsohedralTiling (shape P.cells) :=
  sentence_correct_of_extraction frameExtraction P s hs hc

/-- A writer for the explicit sentence and a bounded real decision machine
give a polynomial-time recognizer on the original voxel input. -/
theorem polynomialRecognition_of_writer_and_decision (decision : BoundedRealDecision)
    (writer : PolynomialWriter voxelsCode (fun s => formulaCode (Search.sentence s))) :
    PolynomialIsohedralRecognition :=
  polynomialRecognition_of_extraction frameExtraction decision (compilerBound_of_writer writer)

end IsohedralPolycube
