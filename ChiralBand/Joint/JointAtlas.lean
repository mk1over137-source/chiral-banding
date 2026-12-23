-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.JointOpen
public import ChiralBand.Joint.CapCompatibility

@[expose] public section

/-! Transfer charts from the two interiors and the open product over the seam. -/
noncomputable section
namespace Chiral.Joint
open Topology Set DoubleCyl
open scoped unitInterval

variable {L W A : Type} [TopologicalSpace L] [TopologicalSpace W] [TopologicalSpace A]
  {f : C(L,W)} {g : C(L,A)}

abbrev Model3 := EuclideanSpace ℝ (Fin 3)

def HasChart {X : Type} [TopologicalSpace X] (x : X) : Prop :=
  ∃ e : OpenPartialHomeomorph X Cap.Model, x ∈ e.source

theorem chart_down {j : W → A} (hj : IsLocalHomeomorph j)
    {w : W} (hw : HasChart w) : HasChart (j w) := by
  obtain ⟨e,hs,eq⟩ := hj w
  obtain ⟨b,h⟩ := hw
  rw [eq]
  refine ⟨e.symm.trans b,e.map_source hs,?_⟩
  exact show e.symm (e w) ∈ b.source from (e.left_inv hs).symm ▸ h

theorem chart_up {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B} (hf : IsOpenEmbedding f) (a : A) (h : HasChart (f a)) : HasChart a := by
  let : Nonempty A := ⟨a⟩
  obtain ⟨e,he⟩ := h
  exact ⟨(hf.toOpenPartialHomeomorph _).trans e,mem_univ _,he⟩

theorem chart_part {s : Set W} (hs : IsOpen s) {w : W} (hw : w ∈ s) (h : HasChart w) :
    HasChart (⟨w,hw⟩ : ↥s) := by
  exact chart_up hs.isOpenEmbedding_subtypeVal ⟨w,hw⟩ h

theorem charts_of_local (h : ∀ w : W, HasChart w) : Nonempty (ChartedSpace Cap.Model W) :=
  ⟨{ atlas := univ
     chartAt := fun w => (h w).choose
     mem_chart_source := fun w => (h w).choose_spec
     chart_mem_atlas := fun _ => Set.mem_univ _ }⟩

theorem product_charts [ChartedSpace Model3 L] {j : W → ℝ} (inc : IsOpenEmbedding j)
    (z : L × W) : HasChart z := by
  let e : Cap.Model ≃L[ℝ] (Model3 × ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Model3,Cap.Model,Module.finrank_prod])
  let : ChartedSpace Cap.Model (Model3 × ℝ) := e.toHomeomorph.chartedSpace
  let charts : ChartedSpace (Model3 × ℝ) (L × ℝ) := prodChartedSpace Model3 L ℝ ℝ
  let atlas4 := ChartedSpace.comp Cap.Model (Model3 × ℝ) (L × ℝ)
  let local4 := Cap.liftCharts ((IsOpenEmbedding.id (X := L)).prodMap inc).isLocalHomeomorph
  exact ⟨chartAt Cap.Model z,mem_chart_source _ _⟩

def away (f : C(L,W)) := (range f)ᶜ

theorem left_open (g : C(L,A)) (s : Set W) (hs : IsOpen s) (h : s ⊆ away f) :
    IsOpen (left f g '' s) := by
  rw [open_iff]
  have he : mid f g ⁻¹' (left f g '' s) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro ⟨l,t⟩ ⟨w,hw,e⟩
    by_cases h0 : t = 0
    · subst t
      rw [mid_zero] at e
      exact h hw ⟨l,(Sum.inl.inj e).symm⟩
    by_cases h1 : t = 1
    · subst t
      rw [mid_one] at e
      exact nomatch e
    simp only [mid,dite_eq_right h0,dite_eq_right h1] at e
    exact nomatch e
  rw [he,preimage_image_eq _ (show Function.Injective (left f g) from fun _ _ e => Sum.inl.inj e)]
  refine ⟨hs,?_,isOpen_empty⟩
  rw [show right f g ⁻¹' (left f g '' s) = ∅ from
    eq_empty_of_forall_notMem (by rintro a ⟨w,_,e⟩; exact nomatch e)]
  exact isOpen_empty

theorem right_open (f : C(L,W)) (s : Set A) (hs : IsOpen s) (h : s ⊆ away g) :
    IsOpen (right f g '' s) := by
  rw [open_iff]
  have he : mid f g ⁻¹' (right f g '' s) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro ⟨l,t⟩ ⟨a,ha,e⟩
    by_cases h0 : t = 0
    · subst t
      rw [mid_zero] at e
      exact nomatch e
    by_cases h1 : t = 1
    · subst t
      rw [mid_one] at e
      exact h ha ⟨l,(Sum.inl.inj (Sum.inr.inj e)).symm⟩
    simp only [mid,dite_eq_right h0,dite_eq_right h1] at e
    exact nomatch Sum.inr.inj e
  have hi : Function.Injective (right f g) := fun _ _ e => Sum.inl.inj (Sum.inr.inj e)
  rw [he,preimage_image_eq _ hi]
  refine ⟨?_,hs,isOpen_empty⟩
  rw [show left f g ⁻¹' (right f g '' s) = ∅ from
    eq_empty_of_forall_notMem (by rintro w ⟨a,_,e⟩; exact nomatch e)]
  exact isOpen_empty

theorem pieces [CompactSpace L] [T2Space W] [T2Space A] [ChartedSpace Model3 L]
    (c : Sleeve f) (d : Sleeve g)
    (P : D f g → Prop)
    (hw : ∀ w ∈ away f, P (left f g w) → HasChart w)
    (ha : ∀ a ∈ away g, P (right f g a) → HasChart a)
    (p : D f g) : P p → HasChart p := by
  have ow : IsOpen (away f) := (isCompact_range f.continuous).isClosed.isOpen_compl
  have oa : IsOpen (away g) := (isCompact_range g.continuous).isClosed.isOpen_compl
  have le : IsOpenEmbedding (left f g ∘ (Subtype.val : ↥(away f) → W)) := by
    apply IsOpenEmbedding.of_continuous_injective_isOpenMap
      ((left_cont f g).comp continuous_subtypeVal) (fun _ _ e => Subtype.ext (Sum.inl.inj e))
    intro s hs
    rw [image_comp]
    exact left_open g _ (ow.isOpenMap_subtypeVal _ hs) (by rintro _ ⟨w,_,rfl⟩; exact w.prop)
  have re : IsOpenEmbedding (right f g ∘ (Subtype.val : ↥(away g) → A)) := by
    apply IsOpenEmbedding.of_continuous_injective_isOpenMap
      ((right_cont f g).comp continuous_subtypeVal)
      (fun _ _ e => Subtype.ext (Sum.inl.inj (Sum.inr.inj e)))
    intro s hs
    rw [image_comp]
    exact right_open f _ (oa.isOpenMap_subtypeVal _ hs) (by rintro _ ⟨a,_,rfl⟩; exact a.prop)
  have seam (l : L) (t : I) : HasChart (mid f g (l,t)) := by
    obtain ⟨z,hz⟩ := bridge_mid c d l t
    rw [← hz]
    exact chart_down (bridge_embedding c d).isLocalHomeomorph (product_charts
      (show IsOpenEmbedding (Subtype.val : Depth → ℝ) from isOpen_Ioo.isOpenEmbedding_subtypeVal) z)
  apply DoubleCyl.cases f g p
  · intro w hp
    by_cases h : w ∈ range f
    · obtain ⟨l,rfl⟩ := h
      simpa only [mid_zero] using seam l 0
    exact chart_down le.isLocalHomeomorph (chart_part ow h (hw w h hp))
  · intro a hp
    by_cases h : a ∈ range g
    · obtain ⟨l,rfl⟩ := h
      simpa only [mid_one] using seam l 1
    exact chart_down re.isLocalHomeomorph (chart_part oa h (ha a h hp))
  · exact fun l t _ => (mid_center f g l t) ▸ seam l t.val

end Chiral.Joint
