-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.LinkShell
public import ChiralBand.Joint.PlaneAction

@[expose] public section

/-! Connectedness of a double mapping cylinder when every component
on the right meets the seam and the left side is connected. -/
noncomputable section
namespace Chiral.Links
open Topology FreePlug LensTower DoubleCyl
open scoped unitInterval

theorem cylinder_connected {L W A : Type} [TopologicalSpace L] [TopologicalSpace W]
    [TopologicalSpace A] [ConnectedSpace W] (f : C(L,W)) (g : C(L,A))
    (meet : ∀ k : A → Bool, Continuous k → ∀ a, ∃ l, k a = k (g l)) :
    ConnectedSpace (D f g) := by
  obtain ⟨w⟩ := (inferInstance : Nonempty W)
  suffices PreconnectedSpace (D f g) by
    exact { toPreconnectedSpace := this, toNonempty := ⟨left f g w⟩ }
  apply preconnectedSpace_of_forall_constant
  intro h hh x y
  have lo : ∀ u, h (left f g u) = h (left f g w) :=
    fun u => ((IsLocallyConstant.iff_continuous _).mpr
      (hh.comp (left_cont f g))).apply_eq_of_preconnectedSpace u w
  have along (l : L) (t : I) : h (mid f g (l,t)) = h (left f g w) := by
    have e : Continuous fun r : I => h (mid f g (l,r)) :=
      hh.comp ((mid_cont f g).comp (continuous_const.prodMk continuous_id))
    have k := ((IsLocallyConstant.iff_continuous _).mpr e).apply_eq_of_preconnectedSpace t 0
    change h (mid f g (l,t)) = h (mid f g (l,0)) at k
    rw [k,mid_zero,lo]
  have hi (a : A) : h (right f g a) = h (left f g w) := by
    obtain ⟨l,hl⟩ := meet _ (hh.comp (right_cont f g)) a
    exact hl.trans (by simpa only [mid_one,Function.comp_apply] using along l 1)
  have full (z : D f g) : h z = h (left f g w) := by
    apply DoubleCyl.cases f g z lo hi
    intro l t
    rw [← mid_center]
    exact along l t.val
  exact (full x).trans (full y).symm

theorem upper_connected : ConnectedSpace Upper := by
  have := shell_connected
  have := PlanePatch.connected
  apply cylinder_connected
  intro k hk a
  obtain ⟨x⟩ := (inferInstance : Nonempty S3)
  exact ⟨(0,x), ((IsLocallyConstant.iff_continuous _).mpr hk).apply_eq_of_preconnectedSpace _ _⟩

open Cap LensTower.Cyclic

theorem top_connected (R : SmoothData) {b : R.surgery.trace.W}
    (χ : FundamentalGroup R.surgery.trace.W b →* Deck) (hs : Function.Surjective χ) :
    ConnectedSpace (Cap.Top R χ hs) := by
  have := upper_connected
  have := Cyclic.pathConnected χ hs
  apply cylinder_connected
  intro k hk
  rintro ⟨j,a⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty L3)
  have e : Continuous fun v : Upper => k (j,v) := hk.comp (continuous_const.prodMk continuous_id)
  exact ⟨(j,x), ((IsLocallyConstant.iff_continuous _).mpr e).apply_eq_of_preconnectedSpace a (rim x)⟩

end Chiral.Links
