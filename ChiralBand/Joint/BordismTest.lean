-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.TestsGlue
public import ChiralBand.Joint.CapMeshSpheres
public import ChiralBand.Joint.ActualObstruction
public import ChiralBand.Joint.SingularCycle

@[expose] public section

/-! `ChainInput` is equivalent to `TorusInput` (`chain_iff`). -/
noncomputable section

namespace Chiral
open Calibration Exterior.Singular CapHomology.RealHandle LensTower.Cyclic

def TorusInput : Prop := ∀ R : SmoothData, ∃ r : Path point point,
  Path.Homotopic.Quotient.mk r = Dual.angularTurn.toPath ∧ markedClass R.surgery.j r = 0

theorem chain_iff : ChainInput ↔ TorusInput := by
  unfold ChainInput TorusInput Filled
  simp_rw [marked_bounds_iff]

end Chiral
