-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.LocalLiftUnique
public import ChiralBand.Joint.HopfPDegree

@[expose] public section

/-! A three-sphere class determines a unique sector in the Hopf cone.
In particular scaling it by a degree scales the sector by that degree. -/
noncomputable section
namespace Chiral.LocalLift
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CapHomology Pinch Relative Orient DoubleCyl
open scoped unitInterval
open LensTower Pinch.Hopf

variable (z : Cn S3 3) (hz : bd z = 0) (t : Cn ↥Proj.line 4) (ht : bd t = send hopf z)
  (z' : Cn S3 3) (hz' : bd z' = 0) (t' : Cn ↥Proj.line 4) (ht' : bd t' = send hopf z')

theorem hopf_nsmul (n : ℕ) (e : seamClass z hz = n • seamClass z' hz') :
    closedSector hopf z hz t ht = n • closedSector hopf z' hz' t' ht' := by
  rw [← Nat.cast_smul_eq_nsmul ℚ] at e ⊢
  exact sector_eq_smul hopf z hz t ht z' hz' t' ht' line_four n e

end Chiral.LocalLift
