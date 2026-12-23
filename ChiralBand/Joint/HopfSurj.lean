-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.HopfSurjProbe

@[expose] public section

/-! Every rational fourth class on the Hopf cone is an explicit closed sector. -/
noncomputable section
namespace Chiral.HopfSurj
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology
open Pinch Relative Orient Join LocalLift
open FreePlug FreePlug.Detect
open LensTower Pinch.Hopf

theorem exists_sector (u : H4 (Cone hopf)) :
    ∃ (z : Cn S3 3) (hz : bd z = 0) (a : Cn ↥Proj.line 4) (ha : bd a = send hopf z),
      closedSector hopf z hz a ha = u := by
  obtain ⟨z,hz,h⟩ := rep (seam hopf u)
  obtain ⟨a,ha⟩ := hopf_chain z hz
  exact ⟨z,hz,a,ha,seam_injective hopf line_four ((seam_sector hopf z hz a ha).trans h)⟩

end Chiral.HopfSurj
