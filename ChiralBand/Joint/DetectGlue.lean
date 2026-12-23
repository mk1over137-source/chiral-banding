module

public import ChiralBand.Joint.PiHandle
public import ChiralBand.Joint.DetectCover

@[expose] public section

-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045

/-! Gluing to a trivial cover over a union of tubes, adapted from PiHandleGlue.
The intersection can have any number of path components. -/
noncomputable section
namespace DetectCover
open Set Topology Filter PiHandle Path.Homotopic.Quotient

variable {W : Type*} [TopologicalSpace W] {U V : Set W} [PathConnectedSpace ↥U]
  {b : U} (χ : FundamentalGroup ↥U b →* Deck)

/-- Compatible coordinates over the second chart. -/
structure Coordinates (χ : FundamentalGroup ↥U b →* Deck) (V : Set W) where
  off : U → Deck
  transport : ∀ {x y : U} (p : Path x y), (∀ t, (p t).val ∈ V) →
    off y = off x * wt χ (Path.Homotopic.Quotient.mk p)

namespace Coordinates

structure Space (c : Coordinates χ V) where
  point : W
  tag : Deck

variable {χ} (c : Coordinates χ V)

def left (z : Total χ) : Space χ c := ⟨z.point.val, z.tag / c.off z.point⟩
def right (z : V × Deck) : Space χ c := ⟨z.1.val, z.2⟩
def proj (z : Space χ c) : W := z.point

instance : TopologicalSpace (Space χ c) :=
  TopologicalSpace.coinduced (left c) inferInstance ⊔
  TopologicalSpace.coinduced (right c) inferInstance

theorem continuous_left : Continuous (left c) := ⟨fun _ h => h.1⟩
theorem continuous_right : Continuous (right c) := ⟨fun _ h => h.2⟩
theorem continuous_proj : Continuous (proj c) := by
  constructor
  intro S hS
  exact ⟨hS.preimage (continuous_subtypeVal.comp (continuous_pr χ)),
    hS.preimage (continuous_subtypeVal.comp continuous_fst)⟩

def leftEquiv : Total χ ≃ proj c ⁻¹' U where
  toFun z := ⟨left c z, z.point.prop⟩
  invFun z := ⟨⟨z.val.point, z.prop⟩, z.val.tag * c.off ⟨z.val.point, z.prop⟩⟩
  left_inv := by rintro ⟨⟨x,hx⟩,a⟩; simp [left]
  right_inv := by rintro ⟨⟨x,a⟩,hx⟩; simp [left]

def rightEquiv : V × Deck ≃ proj c ⁻¹' V where
  toFun z := ⟨right c z, z.1.prop⟩
  invFun z := (⟨z.val.point,z.prop⟩, z.val.tag)
  left_inv _ := rfl
  right_inv _ := rfl

theorem open_right (hv : IsOpen V) : IsOpenMap (right c) := by
  intro S hS
  change IsOpen (left c ⁻¹' (right c '' S)) ∧ IsOpen (right c ⁻¹' (right c '' S))
  refine ⟨?_, ?_⟩
  · rw [open_iff]
    rintro z ⟨⟨v,a⟩, hs, he⟩
    have ex : v.val = z.point.val := congrArg Space.point he
    have ea : a = z.tag / c.off z.point := congrArg Space.tag he
    let f : V → V × Deck := fun y => (y, a)
    have hf : Continuous f := continuous_id.prodMk continuous_const
    let D := Subtype.val '' (f ⁻¹' S)
    have ho : IsOpen D := hv.isOpenMap_subtypeVal _ (hS.preimage hf)
    refine ⟨Subtype.val ⁻¹' D, ho.preimage continuous_subtypeVal,
      ⟨v, hs, ex⟩, fun y p hp => ?_⟩
    have hp' : ∀ t, (p t).val ∈ V := by
      intro t
      obtain ⟨w, _, hw⟩ := hp t
      exact hw ▸ w.prop
    have hy : y.val ∈ D := by simpa using hp 1
    obtain ⟨w, hw, ew⟩ := hy
    refine ⟨(w, a), hw, ?_⟩
    change Space.mk w.val a = Space.mk y.val (z.tag * wt χ (Path.Homotopic.Quotient.mk p) / c.off y)
    rw [ew, ea, c.transport p hp', mul_div_mul_right_eq_div]
  · have hi : Function.Injective (right c) := by
      rintro ⟨⟨x,hx⟩,a⟩ ⟨⟨y,hy⟩,b⟩ e
      exact Prod.ext (Subtype.ext (congrArg Space.point e)) (congrArg Space.tag e)
    rwa [preimage_image_eq _ hi]

theorem open_left [LocallyPathConnectedSpace ↥U] (hu : IsOpen U) (hv : IsOpen V) :
    IsOpenMap (left c) := by
  intro S hS
  change IsOpen (left c ⁻¹' (left c '' S)) ∧ IsOpen (right c ⁻¹' (left c '' S))
  refine ⟨?_, ?_⟩
  · have hi : Function.Injective (left c) := by
      intro x y e
      exact (leftEquiv c).injective (Subtype.ext e)
    rwa [preimage_image_eq _ hi]
  · rw [isOpen_iff_mem_nhds]
    rintro z ⟨w, hw, he⟩
    have ex : w.point.val = z.1.val := congrArg Space.point he
    have ea : w.tag / c.off w.point = z.2 := congrArg Space.tag he
    obtain ⟨D, hd, hx, hs⟩ := (open_iff χ _).mp hS w hw
    let B := pathComponentIn (D ∩ (Subtype.val : U → W) ⁻¹' V) w.point
    have hop : IsOpen B := (hd.inter (hv.preimage continuous_subtypeVal)).pathComponentIn _
    have hm : w.point ∈ B := mem_pathComponentIn_self ⟨hx, show w.point.val ∈ V from ex.symm ▸ z.1.prop⟩
    have h₁ : (fun y : V × Deck => y.1.val) ⁻¹' (Subtype.val '' B) ∈ 𝓝 z :=
      ((hu.isOpenMap_subtypeVal _ hop).preimage
        (continuous_subtypeVal.comp continuous_fst)).mem_nhds ⟨w.point, hm, ex⟩
    have h₂ : (Prod.snd : V × Deck → Deck) ⁻¹' {z.2} ∈ 𝓝 z :=
      ((isOpen_discrete _).preimage continuous_snd).mem_nhds rfl
    filter_upwards [h₁, h₂] with u hux hua
    obtain ⟨y, hy, ey⟩ := hux
    have j : JoinedIn (D ∩ (Subtype.val : U → W) ⁻¹' V) w.point y := hy
    refine ⟨_, hs y j.somePath (fun t => (j.somePath_mem t).1), ?_⟩
    change u.2 = z.2 at hua
    change y.val = u.1.val at ey
    change Space.mk y.val (w.tag * wt χ (Path.Homotopic.Quotient.mk j.somePath) / c.off y) = Space.mk u.1.val u.2
    rw [c.transport j.somePath (fun t => (j.somePath_mem t).2), mul_div_mul_right_eq_div,
      ey, ea, hua]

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

end DetectCover
