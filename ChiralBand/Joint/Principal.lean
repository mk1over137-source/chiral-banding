-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PrincipalStep

@[expose] public section

/-! The degree-three map is a principal cyclic cover. The action on the
trace is translation of the original character labels. -/
noncomputable section
namespace Chiral.Cap.Principal
open Topology LensTower LensTower.Cyclic FreePlug GlueCover DoubleCyl
variable (R : SmoothData) {b : R.surgery.trace.W}
  (χ : FundamentalGroup R.surgery.trace.W b →* Deck) (hs : Function.Surjective χ)

theorem cardDeck : Nat.card Deck = 3 := Nat.card_zmod 3

def generator : Deck := Multiplicative.ofAdd (1 : ZMod 3)
theorem generator_ne : generator ≠ 1 := by
  change (1 : ZMod 3) ≠ 0
  exact one_ne_zero

theorem onto : Function.Surjective (projection R χ hs) := by
  intro x
  have h : Nat.card (projection R χ hs ⁻¹' {x}) ≠ 0 := by rw [Cap.degree]; decide
  obtain ⟨z,hz⟩ := Nat.card_pos_iff.mp (Nat.pos_of_ne_zero h) |>.1
  exact ⟨z,hz⟩

theorem fiber (x y : Top R χ hs) :
    projection R χ hs x = projection R χ hs y ↔ ∃ k, step R χ hs k y = x := by
  refine ⟨fun eq => ?_,by rintro ⟨k,rfl⟩; exact step_preserves R χ hs k y⟩
  let F := ↥(projection R χ hs ⁻¹' {projection R χ hs y})
  let f : Deck → F := fun k => ⟨step R χ hs k y,step_preserves R χ hs k y⟩
  have h : Nat.card F = 3 := Cap.degree R χ hs _
  have : Finite F := Nat.finite_of_card_ne_zero (by rw [h]; decide)
  have hf := (Nat.bijective_iff_injective_and_card f).mpr
    ⟨fun _ _ e => step_free R χ hs y (congrArg Subtype.val e),cardDeck.trans h.symm⟩
  obtain ⟨k,he⟩ := hf.surjective ⟨x,eq⟩
  exact ⟨k,congrArg Subtype.val he⟩

@[instance_reducible] def action : MulAction Deck (Top R χ hs) where
  smul k := step R χ hs k
  one_smul := step_one R χ hs
  mul_smul := step_mul R χ hs

theorem principal :
    letI := action R χ hs
    IsQuotientCoveringMap (projection R χ hs) Deck := by
  let _ := action R χ hs
  have := totalCompact R χ hs
  have := totalHaus R χ hs
  have : IsCancelSMul Deck (Top R χ hs) := ⟨fun _ _ x h => step_free R χ hs x h⟩
  have : ContinuousConstSMul Deck (Top R χ hs) := ⟨fun k => (step R χ hs k).continuous⟩
  exact ((Cap.covering R χ hs).isQuotientMap
    (onto R χ hs)).isQuotientCoveringMap_of_properlyDiscontinuousSMul (fiber R χ hs _ _)

end Chiral.Cap.Principal
