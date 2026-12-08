module

public import IsohedralPolycube

@[expose] public section
namespace IsohedralPolycubeChallenge

open IsohedralPolycube

/-- The binary encoding determines the ordered list of voxel centres. -/
theorem voxelsCode_injective : Function.Injective voxelsCode :=
  IsohedralPolycube.voxelsCode_injective

/-- Winslow's Open Problem 3 for explicit voxel lists. -/
theorem polynomial_isohedral_recognition : PolynomialIsohedralRecognition :=
  IsohedralPolycube.polynomial_isohedral_recognition

end IsohedralPolycubeChallenge
