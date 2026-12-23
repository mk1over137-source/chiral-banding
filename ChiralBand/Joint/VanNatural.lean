-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.LocalLiftNatural

@[expose] public section

/-! Naturality of the sector class with respect to a commuting square of attaching maps,
without the pullback hypothesis of LocalLiftNatural. -/
noncomputable section
namespace FreePlug.Van
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open Chiral Chiral.LocalLift
open CapHomology Pinch Relative Orient DoubleCyl
open scoped unitInterval

variable {L L' A A' : Type} [TopologicalSpace L] [TopologicalSpace L']
  [TopologicalSpace A] [TopologicalSpace A'] {g : C(L,A)} {g' : C(L',A')}
  {q : C(L',L)} {r : C(A',A)} (k : g.comp q = r.comp g')
  (z : Cn L' 3) (hz : bd z = 0) (t : Cn A' 4) (ht : bd t = send g' z)

def inducedCone : C(Cone g',Cone g) :=
  desc (pt L') g' (ContinuousMap.const _ (vertex g))
    ⟨right (pt L) g ∘ r,(right_cont _ _).comp r.continuous⟩
    ⟨fun z => mid (pt L) g (q z.1,z.2),
      (mid_cont _ _).comp ((q.continuous.comp continuous_fst).prodMk continuous_snd)⟩
    (by intro l; rw [ContinuousMap.coe_mk,mid_zero]; rfl)
    (by intro l; have h : g (q l) = r (g' l) := DFunLike.congr_fun k l; simp [h])

@[simp] theorem inducedCone_mid (l : L') (t : I) :
    inducedCone k (mid (pt L') g' (l,t)) = mid (pt L) g (q l,t) := desc_mid _ _ _ _ _ _ _ _

include k ht in
theorem change_boundary : bd (send r t) = send g (send q z) := by
  rw [bd_send,ht,send_comp,send_comp,k]

theorem collar_change :
    send (inducedCone k) (sector g' z t) - sector g (send q z) (send r t) =
      send (radial g) (send (along q) (collar z) - collar (send q z)) -
      send (ContinuousMap.const (L × I) (vertex g))
        (send (along q) (collar z) - collar (send q z)) := by
  have h : (inducedCone k).comp (radial g') = (radial g).comp (along q) := by
    apply ContinuousMap.ext
    rintro ⟨l,t⟩
    exact inducedCone_mid k l (delay t)
  have i : (inducedCone k).comp (includeCap g') = (includeCap g).comp r := rfl
  have a : (inducedCone k).comp (ContinuousMap.const A' (vertex g')) =
      (ContinuousMap.const A (vertex g)).comp r := rfl
  have b : (inducedCone k).comp (ContinuousMap.const (L' × I) (vertex g')) =
      (ContinuousMap.const (L × I) (vertex g)).comp (along q) := rfl
  simp only [sector,send_add,send_sub,send_comp,h,i,a,b]
  abel

theorem natural :
    push4 (inducedCone k) (closedSector g' z hz t ht) =
      closedSector g (send q z) (pushed_closed q z hz) (send r t) (change_boundary k z t ht) := by
  unfold closedSector
  rw [← ev_cycle,← ev_cycle,← ev_push _ _ (bd_sector _ _ hz _ ht),← sub_eq_zero,
    ← map_sub,collar_change,map_sub,ev_push _ _ (bd_along q z hz),ev_push _ _ (bd_along q z hz),
    radial_zero,push4_const,sub_zero]
end FreePlug.Van
