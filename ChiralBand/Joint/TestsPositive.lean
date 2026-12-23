-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.TestsCalibration

@[expose] public section

/-! The rational coordinates of the two caps, three for each. -/
noncomputable section
namespace Chiral.Calibration
open LensTower LensTower.Cyclic CapHomology.RealHandle

abbrev Caps := V 3 × V 3

theorem cap_rank : Module.finrank ℚ Caps = 6 := by
  simp [Caps,V,Module.finrank_prod]

end Chiral.Calibration
