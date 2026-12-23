-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.CapEstimate
public import ChiralBand.Joint.CylinderTransfer
public import ChiralBand.Joint.CapGlued
public import ChiralBand.Joint.PlaneBound
public import ChiralBand.Joint.PlugTransferIso
public import ChiralBand.Joint.Principal
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-! Rank bounds for the closed manifold and its cover (`capped_ranks`). -/
noncomputable section
namespace Chiral
open CategoryTheory CategoryTheory.Limits HomologicalComplex Module
open CapHomology LensTower LensTower.Cyclic FreePlug Calibration Relative

namespace Cap
variable (R : SmoothData) {b : R.surgery.trace.W}
  (χ : FundamentalGroup R.surgery.trace.W b →* Deck) (hs : Function.Surjective χ)

theorem capped_ranks :
    AtMost (H2 (Base R)) 7 ∧ AtMost (H2 (Top R χ hs)) 9 :=
  spaces R χ hs FreePlug.plug_bounds.1

end Cap

end Chiral
