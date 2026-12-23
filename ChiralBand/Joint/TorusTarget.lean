-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.BordismSequence
public import ChiralBand.Joint.BordismTest
public import ChiralBand.Joint.TorusSolved
public import ChiralBand.Joint.BordismCapExact
public import ChiralBand.Joint.BordismCap
public import ChiralBand.Joint.BordismDual
public import ChiralBand.Joint.BordismRelative
public import ChiralBand.Joint.BordismCapLinear
public import ChiralBand.Joint.BordismCapMap
public import ChiralBand.Joint.BordismCapClass
public import ChiralBand.Joint.BordismCapEval
public import Mathlib

@[expose] public section

/-! A band gives a trace with a connected threefold cover (`order_three`). -/
noncomputable section
namespace Chiral
open Calibration LensTower.Cyclic

/-- If a single smoothing turns T(2,9) into its mirror image, there are smooth data
for the band such that the fundamental group of the trace maps onto a group of
order three. -/
theorem order_three (hm : ChiralBand.ConvertibleBySingleSmoothing (ChiralBand.torusKnot 9) (ChiralBand.torusKnot (-9))) :
    ∃ R : SmoothData, R.surgery.trace.HasCharacter := by
  obtain ⟨R⟩ := smoothData hm
  exact ⟨R,character R⟩

end Chiral
