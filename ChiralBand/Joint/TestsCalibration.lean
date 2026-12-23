-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.MirrorExterior

@[expose] public section

/-! The rational coordinate spaces: `V` n is the space of functions from Fin n to ℚ. -/
noncomputable section
namespace Chiral.Calibration
open LensTower LensTower.Cyclic QuadraticForm QuadraticMap

abbrev V (n : ℕ) := Fin n → ℚ

end Chiral.Calibration
