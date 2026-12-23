-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.JoinCycle

@[expose] public section

noncomputable section
namespace Chiral.Join
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology
open FreePlug LensTower Pinch Relative Orient DoubleCyl LocalLift Detect
open scoped unitInterval

theorem diff (z : Cn L3 3) (s : Cn Seams 3) (a : Cn Shell 4) (b : Cn Plane 4) :
    send toPlane (sector rim z (glue s a b)) - sector (seams face) s b =
      send (radial (seams face)) (send lag (collar s) - collar s) -
      send (ContinuousMap.const (Seams × I) (vertex (seams face))) (send lag (collar s) - collar s) := by
  let g := seams face
  have e : toPlane.comp (includeCap rim) = turnRight := rfl
  have l : turnRight.comp L = ContinuousMap.const Shell (vertex g) := rfl
  have r : turnRight.comp R = includeCap g := rfl
  have m : turnRight.comp span = (radial g).comp lag := by
    apply ContinuousMap.ext
    rintro ⟨x,t⟩
    change turnRight (mid _ _ (x,t)) = _
    unfold turnRight
    erw [desc_mid]
    rfl
  have p : toPlane.comp (radial rim) = ContinuousMap.const (L3 × I) (vertex g) := by
    apply ContinuousMap.ext
    rintro ⟨x,t⟩
    change toPlane (mid _ _ (x,delay t)) = _
    unfold toPlane
    erw [desc_mid]
    rfl
  have q {X : Type} [TopologicalSpace X] :
      toPlane.comp (ContinuousMap.const X (vertex rim)) = ContinuousMap.const X (vertex g) := rfl
  simp only [sector,send_add,send_sub,send_comp,e,p,q]
  simp only [glue,send_add,send_comp,l,r,m,g,ContinuousMap.const_comp]
  abel

theorem plane (z : Cn L3 3) (hz : bd z = 0) (s : Cn Seams 3) (hs : bd s = 0)
    (a : Cn Shell 4) (ha : bd a = send outer z - send (seams inner) s)
    (b : Cn Plane 4) (hb : bd b = send (seams face) s) :
    push4 toPlane (closedSector rim z hz (glue s a b) (glue_bounds z s hs a ha b hb)) =
      closedSector (seams face) s hs b hb := by
  unfold closedSector
  rw [← ev_cycle,← ev_cycle,← ev_push _ _ (bd_sector _ _ hz _ (glue_bounds z s hs a ha b hb)),
    ← sub_eq_zero,← map_sub,diff,map_sub,ev_push _ _ (lag_closed s hs),
    ev_push _ _ (lag_closed s hs),radial_zero,push4_const,sub_zero]

end Chiral.Join
