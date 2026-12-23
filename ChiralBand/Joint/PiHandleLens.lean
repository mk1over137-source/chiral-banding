module

public import ChiralBand.Joint.PiHandleExtend
public import ChiralBand.Joint.LensTowerImage

@[expose] public section

-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045

noncomputable section
namespace PiHandle
open Set LensTower.Cyclic LensTower Path.Homotopic.Quotient
open scoped ContinuousMap

variable {W : Type*} [TopologicalSpace W]

abbrev overlap (U V : Set W) : C(↥(U ∩ V), ↥U) :=
  ⟨fun x => ⟨x.val, x.prop.1⟩, continuous_subtypeVal.subtype_mk _⟩

theorem connected_of_equiv {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    (e : W ≃ₕ X) : PathConnectedSpace W := by
  have r (x : W) := e.left_inv.some.evalAt x
  exact ⟨⟨e.invFun (Classical.arbitrary X)⟩, fun x y =>
    ⟨((r x).symm.trans ((PathConnectedSpace.somePath (e x) (e y)).map
      e.invFun.continuous)).trans (r y)⟩⟩

theorem lens_kernel (x : L9) (χ : FundamentalGroup L9 x →* Deck)
    (h : Function.Surjective χ) (γ : FundamentalGroup L9 x) (hγ : γ ^ 3 = 1) : χ γ = 1 := by
  obtain ⟨y, rfl⟩ := quotientProject.surjective x
  have hm := (piProject_range_iff y γ).mpr hγ
  rw [piProject_range_eq_kernel y χ h (Nat.card_zmod 3)] at hm
  exact hm

theorem lens_character_cover [LocallyPathConnectedSpace W] (U V : Set W) [PathConnectedSpace ↥U]
    (hu : IsOpen U) (hv : IsOpen V) (hcov : ∀ x, x ∈ U ∨ x ∈ V)
    (hV : IsSimplyConnected V) (hUV : IsPathConnected (U ∩ V))
    (hU : ∀ b : U, ∀ χ : FundamentalGroup ↥U b →* Deck, IsCoveringMap (pr χ))
    (e : ↥U ≃ₕ L9) (x : ↥(U ∩ V))
    (δ : FundamentalGroup ↥(U ∩ V) x) (hδ : ∀ γ, ∃ n : ℤ, δ ^ n = γ)
    (hk : (FundamentalGroup.map (e.toFun.comp (overlap U V)) x δ) ^ 3 = 1) :
    ∃ (b : W) (χ : FundamentalGroup W b →* Deck), Function.Surjective χ := by
  let b := overlap U V x
  let := hu.locallyPathConnectedSpace
  obtain ⟨χ, hχ⟩ := connectedLensCharacter (e b)
  let φ := χ.comp (FundamentalGroup.map e.toFun b)
  have hφ : Function.Surjective φ := hχ.comp (equiv_bijective e b).2
  have hd : φ (FundamentalGroup.map (overlap U V) x δ) = 1 := by
    apply lens_kernel _ _ hχ
    have h : FundamentalGroup.map (e.toFun.comp (overlap U V)) x δ =
        FundamentalGroup.map e.toFun b (FundamentalGroup.map (overlap U V) x δ) :=
      congrArg FundamentalGroup.fromPath Path.Homotopic.Quotient.map_comp
    rw [← h]
    exact hk
  have hk' (p : Path b b) (hp : ∀ t, (p t).val ∈ V) : φ (.fromPath (mk p)) = 1 := by
    let q : Path x x :=
      { toFun := fun t => ⟨(p t).val, (p t).prop, hp t⟩
        source' := Subtype.ext (congrArg (Subtype.val : U → W) p.source)
        target' := Subtype.ext (congrArg (Subtype.val : U → W) p.target) }
    obtain ⟨n, hn⟩ := hδ (.fromPath (mk q))
    change φ (FundamentalGroup.map (overlap U V) x (.fromPath (mk q))) = 1
    rw [← hn, map_zpow, map_zpow, hd, one_zpow]
  obtain ⟨ψ, hψ⟩ := extend_of_cover hu hv hcov hV hUV x.prop.2 φ (hU _ _) hk'
  refine ⟨_, ψ, fun y => ?_⟩
  obtain ⟨γ, hγ⟩ := hφ y
  exact ⟨_, (DFunLike.congr_fun hψ γ).trans hγ⟩

theorem lens_character [LocallyPathConnectedSpace W] (U V : Set W)
    (hu : IsOpen U) (hv : IsOpen V) (hcov : ∀ x, x ∈ U ∨ x ∈ V)
    (hV : IsSimplyConnected V) (hUV : IsPathConnected (U ∩ V))
    (hU : ChartCondition ↥U) (e : ↥U ≃ₕ L9) (x : ↥(U ∩ V))
    (δ : FundamentalGroup ↥(U ∩ V) x) (hδ : ∀ γ, ∃ n : ℤ, δ ^ n = γ)
    (hk : (FundamentalGroup.map (e.toFun.comp (overlap U V)) x δ) ^ 3 = 1) :
    ∃ (b : W) (χ : FundamentalGroup W b →* Deck), Function.Surjective χ := by
  let := connected_of_equiv e
  let := hu.locallyPathConnectedSpace
  exact lens_character_cover U V hu hv hcov hV hUV (fun _ χ => covering χ hU) e x δ hδ hk

end PiHandle
