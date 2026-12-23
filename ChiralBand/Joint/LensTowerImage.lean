module

public import ChiralBand.Joint.LensTowerCyclic

@[expose] public section

-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045

namespace LensTower
noncomputable section

def piProject (x : L3) : FundamentalGroup L3 x →* FundamentalGroup L9 (project x) :=
  FundamentalGroup.map ⟨project, quotientProject.continuous⟩ x

theorem piProject_injective (x : L3) : Function.Injective (piProject x) :=
  fun _ _ h => CategoryTheory.End.ext
    (lensCover.isCoveringMap.injective_path_homotopic_map x x
      (congrArg FundamentalGroup.toPath h))

theorem card_piProject_range (x : L3) : Nat.card (piProject x).range = 3 :=
  (Nat.card_congr (MonoidHom.ofInjective (piProject_injective x)).symm.toEquiv).trans
    (cardPiL3 x)

theorem uniquePiSubgroup (x : L9) (K : Subgroup (FundamentalGroup L9 x))
    (hk : Nat.card K = 3) : K = H.comap (piL9Roots x).toMonoidHom := by
  let f := (piL9Roots x).toMonoidHom
  have hi : Function.Injective f := (piL9Roots x).injective
  have he : K.map f = H := uniqueThirdSubgroup _ ((Subgroup.card_map_of_injective hi).trans hk)
  rw [← he]
  ext γ
  exact ⟨fun h => ⟨γ, h, rfl⟩, fun ⟨_, h, he'⟩ => hi he' ▸ h⟩

/-- Under the root-of-unity identification the subgroup induced by the
lens covering is precisely μ₃ inside μ₉. -/
theorem piProject_range (x : L3) :
    (piProject x).range = H.comap (piL9Roots (project x)).toMonoidHom :=
  uniquePiSubgroup _ _ (card_piProject_range x)

theorem piProject_range_iff (x : L3) (γ : FundamentalGroup L9 (project x)) :
    γ ∈ (piProject x).range ↔ γ ^ 3 = 1 := by
  rw [piProject_range]
  change (piL9Roots (project x) γ).val ∈ rootsOfUnity 3 ℂ ↔ γ ^ 3 = 1
  rw [mem_rootsOfUnity]
  let e := piL9Roots (project x)
  have h : (e γ).val ^ 3 = 1 ↔ (e γ) ^ 3 = 1 :=
    ⟨fun h' => Subtype.ext h', fun h' => congrArg Subtype.val h'⟩
  rw [h, ← map_pow, map_eq_one_iff e e.injective]

/-- Every surjective order-three character has this same kernel. -/
theorem piProject_range_eq_kernel {D : Type*} [Group D] (x : L3)
    (χ : FundamentalGroup L9 (project x) →* D)
    (hχ : Function.Surjective χ) (hD : Nat.card D = 3) :
    (piProject x).range = χ.ker := by
  have he := χ.ker.card_eq_card_quotient_mul_card_subgroup
  rw [cardPiL9, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective χ hχ).toEquiv,
    hD] at he
  rw [piProject_range, uniquePiSubgroup _ χ.ker (by omega)]

theorem connectedLensCharacter (x : L9) :
    ∃ χ : FundamentalGroup L9 x →* Cyclic.Deck, Function.Surjective χ := by
  obtain ⟨f, hf⟩ := lensMonodromy x
  let e : C ≃* Cyclic.Deck :=
    mulEquivOfCyclicCardEq (cardC.trans (Nat.card_zmod 3).symm)
  let s : Cᵐᵒᵖ ≃* C := MulOpposite.opMulEquiv.symm
  exact ⟨e.toMonoidHom.comp
    (s.toMonoidHom.comp f),
    e.surjective.comp (s.surjective.comp hf)⟩

end
end LensTower
