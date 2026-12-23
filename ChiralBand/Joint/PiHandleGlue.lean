module

public import ChiralBand.Joint.PiHandle
public import ChiralBand.Joint.LensTowerCyclic

@[expose] public section

-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045

/-! Extension of a cyclic character over an attached handle by gluing covers. -/
noncomputable section
namespace PiHandle
open Set Topology Filter LensTower.Cyclic Path.Homotopic.Quotient
open scoped unitInterval

variable {W : Type*} [TopologicalSpace W] {U V : Set W} [PathConnectedSpace ↥U]
  {b : U} (χ : FundamentalGroup ↥U b →* Deck)

/-- Compatible coordinates over the second chart. -/
structure Coordinates (χ : FundamentalGroup ↥U b →* Deck) (V : Set W) where
  off : U → Deck
  transport : ∀ {x y : U} (p : Path x y), (∀ t, (p t).val ∈ V) →
    off y = off x * wt χ (Path.Homotopic.Quotient.mk p)

/-- A trivialization on the overlap exists if the character kills the
image of the overlap fundamental group. -/
theorem coordinates (hUV : IsPathConnected (U ∩ V)) (hb : b.val ∈ V)
    (hk : ∀ p : Path b b, (∀ t, (p t).val ∈ V) → χ (.fromPath (Path.Homotopic.Quotient.mk p)) = 1) :
    Nonempty (Coordinates χ V) := by
  classical
  let D := (Subtype.val : U → W) ⁻¹' V
  have hD : IsPathConnected D := by
    rw [show D = (Subtype.val : U → W) ⁻¹' (U ∩ V) by
      ext x; exact ⟨fun h => ⟨x.prop, h⟩, fun h => h.2⟩]
    exact hUV.preimage_coe inter_subset_left
  let r (x : U) (hx : x ∈ D) := hD.joinedIn b hb x hx
  let off : U → Deck := fun x => if h : x ∈ D then wt χ (Path.Homotopic.Quotient.mk (r x h).somePath) else 1
  refine ⟨off, ?_⟩
  intro x y p hp
  have hx : x ∈ D := by simpa [D] using hp 0
  have hy : y ∈ D := by simpa [D] using hp 1
  let q := (r x hx).somePath
  let s := (r y hy).somePath
  have he : wt χ (Path.Homotopic.Quotient.mk ((q.trans p).trans s.symm)) = 1 := by
    rw [wt_loop]
    apply hk
    intro t
    rw [Path.trans_apply]
    split
    · rw [Path.trans_apply]
      split
      · exact (r x hx).somePath_mem _
      · apply hp
    · exact (r y hy).somePath_mem _
  rw [mk_trans, mk_trans, wt_trans, wt_trans, mk_symm] at he
  simp only [off, dite_eq_left hx, dite_eq_left hy]
  apply mul_right_cancel (b := wt χ (symm (Path.Homotopic.Quotient.mk s)))
  rw [he, ← wt_trans, trans_symm, wt_refl]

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

end Coordinates
end PiHandle
