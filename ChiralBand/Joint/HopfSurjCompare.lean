-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.HopfSurjPieces

@[expose] public section

/-! The two half-collars differ from the original collar by a closed chain
in the product. The radial map kills that chain's fourth homology class. -/
noncomputable section
namespace Chiral.HopfSurj
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology
open Pinch Relative Orient Join LocalLift
open FreePlug FreePlug.Detect
open DoubleCyl
open scoped unitInterval

variable {L A : Type} [TopologicalSpace L] [TopologicalSpace A] (g : C(L,A))

variable (z : Cn L 3) (hz : bd z = 0) (a : Cn A 4) (ha : bd a = send g z)

def excess : Cn (L × I) 4 :=
  send (slide L first) (collar z) + send (slide L last) (collar z) - collar z

include hz in
theorem excess_closed : bd (excess z) = 0 := by
  simp only [excess,bd_sub,bd_add,bd_send,bd_collar z hz,send_sub,send_comp,slide_slice,
    first_start,first_end,last_start,last_end]
  abel

theorem split_eq :
    send (incl (up g)) (upperPiece g z a) + send (incl (down g)) (lowerPiece g z a) =
      sector g z a + send (radial g) (excess z) := by
  have e : (incl (up g)).comp (upper g) = (radial g).comp (slide L first) := rfl
  have f : (incl (down g)).comp (lower g) = (radial g).comp (slide L last) := rfl
  have b : (incl (down g)).comp (base g) = includeCap g := rfl
  have c (Y : Type) [TopologicalSpace Y] :
      (incl (up g)).comp (ContinuousMap.const Y (apex g)) =
        ContinuousMap.const Y (vertex g) := rfl
  simp only [upperPiece,lowerPiece,sector,excess,send_add,send_sub,send_comp,e,f,b,c]
  abel

theorem sector_value :
    ev (Cone g) (send (incl (up g)) (upperPiece g z a) +
      send (incl (down g)) (lowerPiece g z a)) = closedSector g z hz a ha := by
  rw [split_eq,map_add,ev_push _ _ (excess_closed z hz),radial_zero,add_zero,
    ev_cycle _ (bd_sector g z hz a ha)]
  rfl

end Chiral.HopfSurj
