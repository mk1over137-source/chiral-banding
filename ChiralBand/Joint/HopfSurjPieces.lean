-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.HopfSurjBand
public import ChiralBand.Joint.HopfSurjOpen

@[expose] public section

/-! Two pieces with opposite boundaries on the equator. -/
noncomputable section
namespace Chiral.HopfSurj
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology
open Pinch Relative Orient Join LocalLift
open FreePlug FreePlug.Detect
open DoubleCyl
open scoped unitInterval

variable {L A : Type} [TopologicalSpace L] [TopologicalSpace A] (g : C(L,A))

theorem upper_start :
    (upper g).comp (slice L 0) = ContinuousMap.const _ (apex g) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  change mid (pt L) g (x,delay (first 0)) = vertex g
  rw [first_start,delay_zero,mid_zero]
  rfl

theorem upper_end :
    (upper g).comp (slice L 1) = (intoLeft (up g) (down g)).comp (equator g) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  change radial g (x,first 1) = radial g (x,cut)
  rw [first_end]

theorem lower_start :
    (lower g).comp (slice L 0) = (intoRight (up g) (down g)).comp (equator g) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  change radial g (x,last 0) = radial g (x,cut)
  rw [last_start]

theorem lower_end : (lower g).comp (slice L 1) = (base g).comp g := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  change mid (pt L) g (x,delay (last 1)) = _
  rw [last_end,delay_one,mid_one]
  rfl

variable (z : Cn L 3) (hz : bd z = 0) (a : Cn A 4) (ha : bd a = send g z)

def upperPiece : Cn ↥(up g) 4 :=
  send (upper g) (collar z) - (send (ContinuousMap.const A (apex g)) a +
    send (ContinuousMap.const (L × I) (apex g)) (collar z))

def lowerPiece : Cn ↥(down g) 4 :=
  send (base g) a + send (lower g) (collar z)

include hz ha in
theorem upper_bd : bd (upperPiece g z a) =
    -send (intoLeft (up g) (down g)) (send (equator g) z) := by
  have h₁ : (ContinuousMap.const A (apex g)).comp g = ContinuousMap.const L (apex g) := rfl
  have h₂ (t : I) : (ContinuousMap.const (L × I) (apex g)).comp (slice L t) =
      ContinuousMap.const L (apex g) := rfl
  simp only [upperPiece,bd_sub,bd_add,bd_send,ha,bd_collar z hz,send_sub,send_comp,
    upper_start,upper_end,h₁,h₂]
  abel

include hz ha in
theorem lower_bd : bd (lowerPiece g z a) =
    send (intoRight (up g) (down g)) (send (equator g) z) := by
  simp only [lowerPiece,bd_add,bd_send,ha,bd_collar z hz,send_sub,send_comp,
    lower_start,lower_end]
  abel

end Chiral.HopfSurj
