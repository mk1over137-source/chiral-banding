-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PrincipalEdges

@[expose] public section

/-! A continuous action by the full cyclic group on the capped space,
with a free orbit on every fiber. -/
noncomputable section
namespace Chiral.Cap.Principal
open Topology LensTower LensTower.Cyclic FreePlug GlueCover DoubleCyl
variable (R : SmoothData) {b : R.surgery.trace.W}
  (χ : FundamentalGroup R.surgery.trace.W b →* Deck) (hs : Function.Surjective χ)

open scoped unitInterval

section
variable {K X : Type} [Group K] [TopologicalSpace X] [MulAction K X] [ContinuousConstSMul K X]
  (a : Fin 2 → Deck →* K)

def patch (k : Deck) : C(Fin 2 × X,Fin 2 × X) :=
  ⟨fun z => (z.1,a z.1 k • z.2),continuous_prod_of_discrete_left.mpr
    fun i => continuous_const.prodMk (continuous_const_smul (a i k))⟩

theorem patch_one (x : Fin 2 × X) : patch a 1 x = x := by simp [patch]

theorem patch_mul (k m : Deck) (x : Fin 2 × X) :
    patch a (k*m) x = patch a k (patch a m x) := by simp [patch,mul_smul]

theorem patch_free [IsCancelSMul K X] (hi : ∀ i, Function.Injective (a i)) (x : Fin 2 × X)
    {k m : Deck} (h : patch a k x = patch a m x) : k = m :=
  hi x.1 (IsCancelSMul.right_cancel _ _ x.2 (congrArg Prod.snd h))
end

abbrev traceSide := both (ends R χ hs)
abbrev capSide := two rim

def step (k : Deck) : C(Top R χ hs, Top R χ hs) :=
  desc (traceSide R χ hs) capSide
    ⟨left _ _ ∘ shift R χ k,(left_cont _ _).comp (shift R χ k).continuous⟩
    ⟨right _ _ ∘ patch (plugHom R χ hs) k,
      (right_cont _ _).comp (patch (plugHom R χ hs) k).continuous⟩
    ⟨fun z => mid _ _ (patch (seamHom R χ hs) k z.1,z.2),
      (mid_cont _ _).comp (((patch (seamHom R χ hs) k).continuous.comp continuous_fst).prodMk
        continuous_snd)⟩
    (by rintro ⟨i,z⟩; simp only [ContinuousMap.coe_mk,mid_zero]; exact congrArg (left _ _) (end_shift R χ hs i k z))
    (by rintro ⟨i,z⟩; simp only [ContinuousMap.coe_mk,mid_one]
        exact congrArg (right _ _) (congrArg (Prod.mk i) (rim_shift R χ hs i k z)))

theorem step_left (k : Deck) (w : Total χ) :
    step R χ hs k (left _ _ w) = left _ _ (shift R χ k w) := rfl
theorem step_right (k : Deck) (y : Fin 2 × Upper) :
    step R χ hs k (right _ _ y) = right _ _ (patch (plugHom R χ hs) k y) := rfl
theorem step_center (k : Deck) (z : Fin 2 × L3) (t : J) :
    step R χ hs k (center _ _ z t) = center _ _ (patch (seamHom R χ hs) k z) t := by
  rw [← mid_center]
  unfold step
  rw [desc_mid]
  exact mid_center _ _ _ _

theorem step_one (x : Top R χ hs) : step R χ hs 1 x = x := by
  apply DoubleCyl.cases _ _ x
  · intro w; rw [step_left,shift_one]
  · intro y; rw [step_right,patch_one]
  · intro z t; rw [step_center,patch_one]

theorem step_mul (k m : Deck) (x : Top R χ hs) :
    step R χ hs (k*m) x = step R χ hs k (step R χ hs m x) := by
  apply DoubleCyl.cases _ _ x
  · intro w; rw [step_left,step_left,step_left,shift_mul]
  · intro y; rw [step_right,step_right,step_right,patch_mul]
  · intro z t; rw [step_center,step_center,step_center,patch_mul]

theorem step_free (x : Top R χ hs) {k m : Deck}
    (e : step R χ hs k x = step R χ hs m x) : k = m := by
  revert e
  apply DoubleCyl.cases _ _ x
  · intro w h
    exact shift_cancel R χ w (Sum.inl.inj h)
  · intro y h
    exact patch_free _ (plug_inj R χ hs) y (Sum.inl.inj (Sum.inr.inj h))
  · intro z t h
    rw [step_center,step_center] at h
    exact patch_free _ (seam_inj R χ hs) z
      (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h))).1

theorem step_preserves (k : Deck) (x : Top R χ hs) :
    projection R χ hs (step R χ hs k x) = projection R χ hs x := by
  unfold projection
  apply DoubleCyl.cases _ _ x
  · intro w; rfl
  · rintro ⟨i,a⟩
    rw [step_right,project_right,project_right]
    exact congrArg (right _ _) (congrArg (Prod.mk i)
      (quot_smul H (seams inner) (seams face) (plugHom R χ hs i k) a))
  · rintro ⟨i,z⟩ t
    rw [step_center,project_center,project_center]
    exact congrArg (fun l => center _ _ (i,l) t)
      (show lens (seamHom R χ hs i k • z) = lens z from lensCover.map_smul _)

end Chiral.Cap.Principal
