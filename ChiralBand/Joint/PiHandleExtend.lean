module

public import ChiralBand.Joint.PiHandleGlue

@[expose] public section

-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045

noncomputable section
namespace PiHandle
open Set Topology LensTower.Cyclic Path.Homotopic.Quotient

variable {W : Type*} [TopologicalSpace W] {U V : Set W} [PathConnectedSpace ↥U]
  {b : U} {χ : FundamentalGroup ↥U b →* Deck}

namespace Coordinates

variable (c : Coordinates χ V)

def rightHomeo (hv : IsOpen V) : V × Deck ≃ₜ proj c ⁻¹' V :=
  (rightEquiv c).toHomeomorphOfContinuousOpen
    ((continuous_right c).subtype_mk _) ((open_right c hv).subtype_mk _)

def leftHomeo [LocallyPathConnectedSpace ↥U] (hu : IsOpen U) (hv : IsOpen V) :
    Total χ ≃ₜ proj c ⁻¹' U :=
  (leftEquiv c).toHomeomorphOfContinuousOpen
    ((continuous_left c).subtype_mk _) ((open_left c hu hv).subtype_mk _)

theorem isCovering [LocallyPathConnectedSpace ↥U] (hu : IsOpen U) (hv : IsOpen V)
    (hcov : ∀ x, x ∈ U ∨ x ∈ V) (hχ : IsCoveringMap (pr χ)) :
    IsCoveringMap (proj c) := by
  intro x
  rcases hcov x with hx | hx
  · have h : IsCoveringMap (U.restrictPreimage (proj c)) := by
      rw [← IsCoveringMap.comp_homeomorph_iff (leftHomeo c hu hv)]
      exact hχ
    exact IsCoveringMapOn.of_isCoveringMap_restrictPreimage _ hu
      (hu.preimage (continuous_proj c)) h x hx
  · apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Deck)
    exact ⟨inferInstance, V, hx, hv, hv.preimage (continuous_proj c),
      (rightHomeo c hv).symm, fun _ => rfl⟩

theorem ker (hp : IsCoveringMap (proj c)) :
    (FundamentalGroup.map (incl U) b).ker ≤ χ.ker := by
  intro γ e
  obtain ⟨p, hp'⟩ := mk_surjective (FundamentalGroup.toPath γ)
  let q := (lift χ 1 p).map (continuous_left c)
  have he : (Path.Homotopic.Quotient.mk q).map ⟨proj c, hp.continuous⟩ = refl b.val := by
    change (Path.Homotopic.Quotient.mk p).map (incl U) = refl b.val
    rw [hp']
    exact congrArg FundamentalGroup.toPath (MonoidHom.mem_ker.mp e)
  have h := hp.monodromy_map (Path.Homotopic.Quotient.mk q)
  erw [he, hp.monodromy_refl] at h
  have ht := congrArg (fun z : proj c ⁻¹' {b.val} => z.val.tag) h
  change 1 / c.off b = 1 * wt χ (Path.Homotopic.Quotient.mk p) / c.off b at ht
  rw [one_mul, hp', wt_loop] at ht
  exact (div_left_inj.mp ht).symm

end Coordinates

theorem extend_of_cover [LocallyPathConnectedSpace ↥U] (hu : IsOpen U) (hv : IsOpen V)
    (hcov : ∀ x, x ∈ U ∨ x ∈ V) (hV : IsSimplyConnected V)
    (hUV : IsPathConnected (U ∩ V)) (hb : b.val ∈ V)
    (χ : FundamentalGroup ↥U b →* Deck) (hχ : IsCoveringMap (pr χ))
    (hk : ∀ p : Path b b, (∀ t, (p t).val ∈ V) → χ (.fromPath (Path.Homotopic.Quotient.mk p)) = 1) :
    ∃ ψ : FundamentalGroup W b.val →* Deck, ψ.comp (FundamentalGroup.map (incl U) b) = χ := by
  obtain ⟨c⟩ := coordinates χ hUV hb hk
  have h := c.ker (c.isCovering hu hv hcov hχ)
  have hs := incl_surjective U V hu hv hcov hV hUV b
  exact ⟨MonoidHom.liftOfSurjective _ hs ⟨χ, h⟩, MonoidHom.liftOfRightInverse_comp ..⟩

end PiHandle
