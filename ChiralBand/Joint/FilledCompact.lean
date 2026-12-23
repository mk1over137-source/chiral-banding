module

public import ChiralBand.Joint.TraceBridge

@[expose] public section

-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045

noncomputable section
open LensTower DiskCaps
open Topology Set

namespace Filling
section Covering

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {p : X → Y}

/-- A finite-sheeted covering is a closed map. Work in a covering chart
about each point outside the image of a closed set. The local projection
is closed since its fiber is compact. -/
theorem closedMapFiniteCover (hp : IsCoveringMap p)
    (hf : ∀ y, (p ⁻¹' {y}).Finite) : IsClosedMap p := by
  intro S hS
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro y hy
  obtain ⟨_,U,hyU,hu,_,e,he⟩ := hp y
  have : Finite (p ⁻¹' {y}) := hf y
  let R := (fun a : U × (p ⁻¹' {y}) => (e.symm a).val) ⁻¹' S
  have hr : IsClosed R := hS.preimage (continuous_subtypeVal.comp e.symm.continuous)
  have hc : IsClosed (Prod.fst '' R) := isClosedMap_fst_of_compactSpace _ hr
  have hiff (w : U) : w ∈ Prod.fst '' R ↔ w.val ∈ p '' S := by
    constructor
    · rintro ⟨a,ha,rfl⟩
      refine ⟨(e.symm a).val,ha,?_⟩
      rw [← he,e.apply_symm_apply]
    · rintro ⟨x,hx,hpx⟩
      let z : p ⁻¹' U := ⟨x,by rw [mem_preimage,hpx]; exact w.prop⟩
      refine ⟨e z,?_,Subtype.ext ((he z).trans hpx)⟩
      change (e.symm (e z)).val ∈ S
      rw [e.symm_apply_apply]
      exact hx
  refine ⟨Subtype.val '' (Prod.fst '' R)ᶜ,?_,
    hu.isOpenMap_subtypeVal _ hc.isOpen_compl,
    ⟨⟨y,hyU⟩,fun h => hy ((hiff _).mp h),rfl⟩⟩
  rintro _ ⟨w,hw,rfl⟩ h
  exact hw ((hiff w).mpr h)

theorem properFiniteCover (hp : IsCoveringMap p) (hf : ∀ y, (p ⁻¹' {y}).Finite) :
    IsProperMap p :=
  isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨hp.continuous, closedMapFiniteCover hp hf, fun y => (hf y).isCompact⟩

theorem compactFiniteCover [CompactSpace Y] (hp : IsCoveringMap p)
    (hf : ∀ y, (p ⁻¹' {y}).Finite) : CompactSpace X :=
  ⟨by simpa using (properFiniteCover hp hf).isCompact_preimage isCompact_univ⟩

end Covering

variable {W L A : Type} [TopologicalSpace W] [TopologicalSpace L] [TopologicalSpace A]
    (i : Bool → C(L,W)) (j : L → A)

end Filling

