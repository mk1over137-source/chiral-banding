-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PlugTransferAverage
public import ChiralBand.Joint.PlugTransferAction

@[expose] public section

/-! The quotient projection of the glued free cap gives a rational H₂
isomorphism. Its inverse comes from the averaged transfer. -/
noncomputable section
namespace FreePlug
open Chiral CapHomology DoubleCyl GlueCover LensTower
open CategoryTheory HomologicalComplex

def plugIso : H2 Upper ≅ H2 Lower := by
  let := Fintype.ofFinite (↥H)
  exact (quotientDeck (quotCover inner_map face_map)).transferIso 2 upper_action_homology

def upperLower : H2 Upper ≃ₗ[ℚ] H2 Lower := plugIso.toLinearEquiv

theorem plug_bounds : AtMost (H2 Upper) 3 ∧ AtMost (H2 Lower) 3 := by
  have h := upperBound PlanePatch.planeBound A2.shellBound
  exact ⟨h,h.transport plugIso.symm⟩

end FreePlug
