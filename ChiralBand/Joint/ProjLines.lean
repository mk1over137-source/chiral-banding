-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PinchLine
public import ChiralBand.Joint.PlaneAction

@[expose] public section

/-! The projective line in the punctured plane where the homogeneous coordinates
sum to zero (`line`), and its inclusion (`first`). -/
noncomputable section
namespace Chiral.Pinch.Proj
open FreePlug FreePlug.Surfaces PlanePatch
open CategoryTheory HomologicalComplex CapHomology

def line : Set Plane := {x | ∃ v : Frame, q v = x ∧ ∑ k, v.val k = 0}

theorem mem_line (v : Frame) : q v ∈ line ↔ ∑ k, v.val k = 0 := by
  refine ⟨?_,fun h => ⟨v,rfl,h⟩⟩
  rintro ⟨w,e,hw⟩
  obtain ⟨a,rfl⟩ := (qeq v w).mp e.symm
  simp only [phase,← Finset.mul_sum,hw,mul_zero]

def first : C(↥line,Plane) := ⟨Subtype.val,continuous_subtypeVal⟩

end Chiral.Pinch.Proj
