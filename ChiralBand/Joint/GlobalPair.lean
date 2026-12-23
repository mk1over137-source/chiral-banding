-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.GlobalSquare

@[expose] public section

/-! The image of the transfer of a fourth class `u` in the coned cap at the end `i` (`piece`).
The six-variable polynomial of the two images is in GlobalPolar.lean. -/
noncomputable section
namespace Chiral.LocalForm
open Pinch Relative FreePlug LensTower Cap
open CapHomology hiding Deck
open LensTower.Cyclic Calibration

variable (R : SmoothData) {b : R.surgery.trace.W}
  (χ : FundamentalGroup R.surgery.trace.W b →* Deck) (hs : Function.Surjective χ)
  (u : H4 (Cap.Base R))

def piece (i : Fin 2) := push4 (topPinch R χ hs i) (transfer4 R χ hs u)

end Chiral.LocalForm
