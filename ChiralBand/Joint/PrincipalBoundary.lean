-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.CapGlued

@[expose] public section

/-! Extend a relabeling of the trace cover to each of the two boundary
lenses and to the corresponding free plug. Agreement at one point suffices
by uniqueness of lifts on the connected lens. -/
noncomputable section
namespace Chiral.Cap.Principal
open Topology LensTower LensTower.Cyclic FreePlug GlueCover DoubleCyl
variable (R : SmoothData) {b : R.surgery.trace.W}
  (χ : FundamentalGroup R.surgery.trace.W b →* Deck) (hs : Function.Surjective χ)

def shift (k : Deck) : C(Total χ,Total χ) where
  toFun x := ⟨x.point,k * x.tag⟩
  continuous_toFun := by
    apply continuous_def.mpr
    intro S hS
    rw [Cyclic.open_iff] at hS ⊢
    intro z hz
    obtain ⟨U,hU,hu,h⟩ := hS ⟨z.point,k*z.tag⟩ hz
    refine ⟨U,hU,hu,?_⟩
    intro y γ hγ
    change (⟨y,k * (z.tag * wt χ (Path.Homotopic.Quotient.mk γ))⟩ : Total χ) ∈ S
    rw [← mul_assoc]
    exact h y γ hγ

theorem shift_one (x : Total χ) : shift R χ 1 x = x := by simp [shift]
theorem shift_mul (k m : Deck) (x : Total χ) :
    shift R χ (k*m) x = shift R χ k (shift R χ m x) := by simp [shift,mul_assoc]
theorem shift_cancel (x : Total χ) {k m : Deck} (e : shift R χ k x = shift R χ m x) :
    k = m := mul_right_cancel (congrArg Total.tag e)

theorem edge (i : Fin 2) :
    Cartesian (ends R χ hs i) (bottom R.surgery.trace i) lens (drop R.surgery.trace χ) :=
  (liftEnd R.surgery.trace χ hs i).choose_spec

theorem lensChoice (i : Fin 2) (k : Deck) :
    ∃ c : LensTower.C, ∀ z : L3, ends R χ hs i (c • z) = shift R χ k (ends R χ hs i z) := by
  let e := ends R χ hs i
  let z := Classical.arbitrary L3
  obtain ⟨w,⟨h₁,h₂⟩,_⟩ := (edge R χ hs i).fiber (lens z) (shift R χ k (e z))
    ((edge R χ hs i).comm z)
  obtain ⟨c,hc⟩ := lensCover.apply_eq_iff_mem_orbit.mp h₁
  refine ⟨c,?_⟩
  have h : (fun x : L3 => e (c • x)) = (fun x : L3 => shift R χ k (e x)) := by
    apply (HandleChart.cyclicCover (R.surgery.trace.A false) χ).eq_of_comp_eq
      (e.continuous.comp (continuous_const_smul c)) ((shift R χ k).continuous.comp e.continuous)
      _ z ((congrArg e hc).trans h₂)
    funext x
    change drop R.surgery.trace χ (ends R χ hs i (c • x)) = drop R.surgery.trace χ (ends R χ hs i x)
    rw [← (edge R χ hs i).comm,← (edge R χ hs i).comm]
    exact congrArg (bottom R.surgery.trace i) (lensCover.map_smul c)
  exact congrFun h

theorem plugChoice (c : LensTower.C) :
    ∃ h : H, ∀ z : L3, rim (c • z) = h • rim z := by
  have hp : IsQuotientCoveringMap FreePlug.π H := quotCover inner_map face_map
  have same (z : L3) : FreePlug.π (rim (c • z)) = FreePlug.π (rim z) := by
    rw [← capComm,← capComm]
    exact congrArg lowRim (lensCover.map_smul c)
  let z := Classical.arbitrary L3
  obtain ⟨h,hh⟩ := hp.apply_eq_iff_mem_orbit.mp (same z)
  refine ⟨h,?_⟩
  have he : (fun x : L3 => rim (c • x)) = (fun x : L3 => h • rim x) := by
    apply hp.isCoveringMap.eq_of_comp_eq
      (rim.continuous.comp (continuous_const_smul c)) (rim.continuous.const_smul h) _ z hh.symm
    funext x
    exact (same x).trans (hp.map_smul h).symm
  exact congrFun he

end Chiral.Cap.Principal
