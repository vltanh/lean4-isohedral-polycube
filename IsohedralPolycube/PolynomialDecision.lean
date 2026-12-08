module

public import IsohedralPolycube.BoundedMachine
public import IsohedralPolycube.GroundDecider
public import IsohedralPolycube.PhysicalCorrectness

@[expose] public section
namespace IsohedralPolycube

/-- Truth of the bounded real language on the original binary input tape. -/
theorem bounded_real_decision : BoundedRealDecision :=
  BoundedMachine.decision_of_evaluator GroundDecider.ground_writer

/-- A polynomial-clock binary Turing machine decides whether the explicitly
listed polycube admits a tile-transitive tiling by Euclidean isometries. -/
theorem polynomial_isohedral_recognition : PolynomialIsohedralRecognition :=
  PhysicalCorrectness.recognition_of_bounded_real_decision bounded_real_decision

end IsohedralPolycube
