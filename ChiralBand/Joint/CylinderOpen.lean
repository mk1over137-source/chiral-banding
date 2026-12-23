-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.Cylinder

@[expose] public section

/-! The two complementary open mapping cylinders and the test for
continuity on an open part of the double cylinder. -/
noncomputable section
namespace DoubleCyl
open Topology Set
open scoped unitInterval
variable {L W A : Type} [TopologicalSpace L] [TopologicalSpace W] [TopologicalSpace A]
    (f : C(L,W)) (g : C(L,A))

def level : D f g → I :=
  desc f g (ContinuousMap.const _ 0) (ContinuousMap.const _ 1)
    ⟨Prod.snd,continuous_snd⟩ (fun _ => rfl) (fun _ => rfl)
theorem level_cont : Continuous (level f g) := ContinuousMap.continuous _
@[simp] theorem level_left (w : W) : level f g (left f g w) = 0 := rfl
@[simp] theorem level_right (a : A) : level f g (right f g a) = 1 := rfl
@[simp] theorem level_mid (z : L × I) : level f g (mid f g z) = z.2 := desc_mid _ _ _ _ _ _ _ _
@[simp] theorem level_center (l : L) (t : J) : level f g (center f g l t) = t.val := rfl

def U := {x | level f g x ≠ 1}
def V := {x | level f g x ≠ 0}
theorem openU : IsOpen (U f g) := isOpen_ne_fun (level_cont f g) continuous_const
theorem openV : IsOpen (V f g) := isOpen_ne_fun (level_cont f g) continuous_const
theorem union : U f g ∪ V f g = univ := by
  ext x
  simp only [U,V,mem_union,mem_ofPred_eq,mem_univ,iff_true]
  by_cases h : level f g x = 0
  · exact Or.inl (by rw [h]; exact zero_ne_one)
  · exact Or.inr h

@[simp] theorem left_mem (w : W) : left f g w ∈ U f g := zero_ne_one
@[simp] theorem right_mem (a : A) : right f g a ∈ V f g := one_ne_zero
@[simp] theorem right_not_mem (a : A) : right f g a ∉ U f g := fun h => h rfl
@[simp] theorem left_not_mem (w : W) : left f g w ∉ V f g := fun h => h rfl
@[simp] theorem mid_mem_U (z : L × I) : mid f g z ∈ U f g ↔ z.2 ≠ 1 := by simp [U]
@[simp] theorem mid_mem_V (z : L × I) : mid f g z ∈ V f g ↔ z.2 ≠ 0 := by simp [V]

theorem open_iff (s : Set (D f g)) : IsOpen s ↔ IsOpen (left f g ⁻¹' s) ∧
    IsOpen (right f g ⁻¹' s) ∧ IsOpen (mid f g ⁻¹' s) := by
  rw [← (quotient f g).isOpen_preimage,isOpen_sum_iff,isOpen_sum_iff]
  rfl

theorem preimage_sub {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set Y} (hs : IsOpen S) {j : X → Y} (hj : Continuous j) {T : Set ↥S}
    (ht : IsOpen (S.restrictPreimage j ⁻¹' T)) : IsOpen (j ⁻¹' (Subtype.val '' T)) := by
  rw [← image_val_preimage_restrictPreimage]
  exact (hs.preimage hj).isOpenMap_subtypeVal _ ht

theorem continuous_part {Z : Type} [TopologicalSpace Z] {S : Set (D f g)}
    (hs : IsOpen S) (a : ↥S → Z)
    (hl : Continuous (a ∘ S.restrictPreimage (left f g)))
    (hr : Continuous (a ∘ S.restrictPreimage (right f g)))
    (hm : Continuous (a ∘ S.restrictPreimage (mid f g))) :
    Continuous a := by
  apply continuous_def.mpr
  intro s h
  apply hs.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen.mpr
  exact (open_iff f g _).mpr ⟨preimage_sub hs (left_cont f g) (h.preimage hl),
    preimage_sub hs (right_cont f g) (h.preimage hr),
    preimage_sub hs (mid_cont f g) (h.preimage hm)⟩

end DoubleCyl
