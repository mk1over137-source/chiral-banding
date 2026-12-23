-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PinchNest

@[expose] public section

/-! The three seams together have vanishing rational H₁ and H₂ (`seams_vanish`), and so does
the outer boundary `L3` (`Mesh.lens_three` in CapMeshSpheres.lean). Hence coning off the inner
spheres and then the outer boundary of the shell preserves its rational H₂ (`shellIso`). -/
noncomputable section
namespace Chiral.Pinch
open CategoryTheory CategoryTheory.Limits DoubleCyl FreePlug LensTower
open CapHomology Calibration Relative

theorem seams_vanish : EndVanishing (chains (TopCat.of Seams)) := by
  obtain ⟨_,b,c,_,hb,_,_,hc'⟩ := Mesh.smallSpheres_proved
  have : Fact (Module.finrank ℝ LensTower.V = 3 + 1) := ⟨LensTower.dimV⟩
  have : Fact (Module.finrank ℝ (SphereCuts.R 3) = 2 + 1) := ⟨by simp [SphereCuts.R]⟩
  have ie := lowEpi 3 c hc'
  have h₂ : IsZero (H2 S3) := IsZero.of_epi (lowShift 3 c) (smallFirst 2 b (by decide) hb)
  exact ⟨seamH1,CapCover.copies 3 2 h₂⟩

def shellIso : H2 Shell ≃ₗ[ℚ] H2 ShellCone :=
  (includeCapIso (seams inner) seams_vanish).trans (includeCapIso shellOuter Mesh.lens_three)

end Chiral.Pinch
