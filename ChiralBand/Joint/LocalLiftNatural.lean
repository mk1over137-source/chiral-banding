-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.LocalLiftCycle

@[expose] public section

/-! Naturality of the sector class with respect to a square of attaching maps. -/
noncomputable section
namespace Chiral.LocalLift
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CapHomology Pinch Relative Orient DoubleCyl
open scoped unitInterval
open GlueCover

variable {L L' A A' : Type} [TopologicalSpace L] [TopologicalSpace L']
  [TopologicalSpace A] [TopologicalSpace A'] {g : C(L,A)} {g' : C(L',A')}
  {q : C(L',L)} {r : C(A',A)} (k : Cartesian g' g q r)
  (z : Cn L' 3) (hz : bd z = 0) (t : Cn A' 4) (ht : bd t = send g' z)

theorem pushed_closed (q : C(L',L)) (z : Cn L' 3) (hz : bd z = 0) : bd (send q z) = 0 := by
  rw [bd_send,hz]
  simp [send]

include k ht in
theorem pushed_bounds : bd (send r t) = send g (send q z) := by
  rw [bd_send,ht,send_comp,send_comp,show g.comp q = r.comp g' from ContinuousMap.ext k.comm]

theorem cone_delta :
    send (coneMap k) (sector g' z t) - sector g (send q z) (send r t) =
      send (radial g) (send (along q) (collar z) - collar (send q z)) -
      send (ContinuousMap.const (L × I) (vertex g))
        (send (along q) (collar z) - collar (send q z)) := by
  have h : (coneMap k).comp (radial g') = (radial g).comp (along q) := by
    apply ContinuousMap.ext
    rintro ⟨l,t⟩
    exact coneMap_mid k l (delay t)
  have i : (coneMap k).comp (includeCap g') = (includeCap g).comp r := rfl
  have a : (coneMap k).comp (ContinuousMap.const A' (vertex g')) =
      (ContinuousMap.const A (vertex g)).comp r := rfl
  have b : (coneMap k).comp (ContinuousMap.const (L' × I) (vertex g')) =
      (ContinuousMap.const (L × I) (vertex g)).comp (along q) := rfl
  simp only [sector,send_add,send_sub,send_comp,h,i,a,b]
  abel

theorem sector_natural :
    push4 (coneMap k) (closedSector g' z hz t ht) =
      closedSector g (send q z) (pushed_closed q z hz) (send r t) (pushed_bounds k z t ht) := by
  unfold closedSector
  rw [← ev_cycle,← ev_cycle,← ev_push _ _ (bd_sector _ _ hz _ ht),← sub_eq_zero,
    ← map_sub,cone_delta,map_sub,ev_push _ _ (bd_along q z hz),ev_push _ _ (bd_along q z hz),
    radial_zero,push4_const,sub_zero]
end Chiral.LocalLift
