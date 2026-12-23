-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.VanNatural
public import ChiralBand.Joint.LocalLiftHopf

@[expose] public section

/-! The map `collapse` sends the closed sector on the projective side to the closed sector
of the Hopf map (`collapse_sector`). That two of the three seams contribute zero in degree
three is proved in HopfPDegree.lean. -/
noncomputable section
namespace Chiral.Pinch.Hopf
open FreePlug FreePlug.Surfaces LensTower Proj
open CategoryTheory HomologicalComplex CapHomology
open Relative Orient Detect LocalLift LocalForm

theorem attach_square : hopf.comp bound = retract.comp (seams face) :=
  ContinuousMap.ext fun x => (square x).symm

variable (z : Cn Seams 3) (hz : bd z = 0) (t : Cn Plane 4) (ht : bd t = send (seams face) z)

theorem collapse_sector :
    push4 collapse (closedSector (seams face) z hz t ht) =
      closedSector hopf (send bound z) (pushed_closed bound z hz)
        (send retract t) (Van.change_boundary attach_square z t ht) :=
  Van.natural attach_square z hz t ht

variable (w : Cn S3 3) (hw : bd w = 0) (s : Cn ↥Proj.line 4) (hs : bd s = send hopf w)
  (e : ∀ u : Q, (seamClass z hz).hom u = ∑ i, pushThree (leg i) ((seamClass w hw).hom u))

end Chiral.Pinch.Hopf
