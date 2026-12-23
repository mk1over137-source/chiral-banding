-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.LocalLiftCycle

@[expose] public section

/-! A sector with null seam class vanishes if its cap has vanishing H₄. -/
noncomputable section
namespace Chiral.LocalLift
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CapHomology Pinch Relative Orient DoubleCyl
open scoped unitInterval

variable {L A : Type} [TopologicalSpace L] [TopologicalSpace A] (g : C(L,A))
  (z : Cn L 3) (hz : bd z = 0) (t : Cn A 4) (ht : bd t = send g z)

def residual (z : Cn L 3) (w : Cn L 4) : Cn (L × I) 4 :=
  collar z + send (slice L 1) w - send (slice L 0) w

theorem residual_cycle (w : Cn L 4) (hw : bd w = z) : bd (residual z w) = 0 := by
  have hz : bd z = 0 := by
    rw [← hw,bd,bd,Category.assoc,d_comp_d,Limits.comp_zero]
  rw [residual,bd_sub,bd_add,bd_collar z hz,bd_send,bd_send,hw]
  abel

theorem residual_sector (w : Cn L 4) :
    sector g z t =
      send (includeCap g) (t - send g w) -
      send (ContinuousMap.const A (vertex g)) (t - send g w) +
      send (radial g) (residual z w) -
      send (ContinuousMap.const (L × I) (vertex g)) (residual z w) := by
  have h₀ : (radial g).comp (slice L 0) = ContinuousMap.const L (vertex g) := by
    apply ContinuousMap.ext
    intro x
    change mid (pt L) g (x,delay 0) = vertex g
    rw [delay_zero,mid_zero]; rfl
  have h₁ : (radial g).comp (slice L 1) = (includeCap g).comp g := by
    apply ContinuousMap.ext
    intro x
    change mid (pt L) g (x,delay 1) = _
    rw [delay_one,mid_one]; rfl
  have e (i : I) : (ContinuousMap.const (L × I) (vertex g)).comp (slice L i) =
      ContinuousMap.const L (vertex g) := rfl
  have d : (ContinuousMap.const A (vertex g)).comp g = ContinuousMap.const L (vertex g) := rfl
  simp only [sector,residual,send_sub,send_add,send_comp,h₀,h₁,e,d]
  abel

include ht in
theorem ev_zero (a : IsZero (H4 A)) (e : seamClass z hz = 0) :
    ev (Cone g) (sector g z t) = 0 := by
  obtain ⟨w,hw⟩ := (bounds_iff _ hz).mpr e
  have hc : bd (t - send g w) = 0 := by rw [bd_sub,ht,bd_send,hw,sub_self]
  have h : ev A (t - send g w) = 0 := by
    have m := a.eq_of_src (𝟙 (H4 A)) 0
    exact ConcreteCategory.congr_hom m _
  have hr := residual_cycle z w hw
  rw [residual_sector g z t w,map_sub,map_add,map_sub,ev_push _ _ hc,ev_push _ _ hc,
    ev_push _ _ hr,ev_push _ _ hr,h,map_zero,map_zero,radial_zero,push4_const]
  abel
end Chiral.LocalLift
