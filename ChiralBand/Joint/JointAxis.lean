-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.JointPlane

@[expose] public section

/-! Radial motion near a projective face. The squared axial coordinate is 4−t.
The sum on the other two coordinates is 1+t, so the three closed strips are disjoint. -/
noncomputable section
namespace Chiral.Joint
open Topology Set LensTower FreePlug PlanePatch
open scoped unitInterval

def weight (i : Fin 3) (t : I) (j : Fin 3) : ℝ :=
  if j = i then Real.sqrt (4 - t.val) / 2 else Real.sqrt (1 + t.val)

theorem weight_pos (i : Fin 3) (t : I) (j : Fin 3) : 0 < weight i t j := by
  have : 0 < 4 - t.val := by linarith [t.prop.2]
  have : 0 < 1 + t.val := by linarith [t.prop.1]
  unfold weight
  split <;> positivity

theorem axial (i : Fin 3) (t : I) : weight i t i ^ 2 = (4 - t.val) / 4 := by
  rw [weight,ite_eq_left rfl,div_pow,Real.sq_sqrt (by linarith [t.prop.2])]
  norm_num

theorem off_axis (i j : Fin 3) (h : j ≠ i) (t : I) : weight i t j ^ 2 = 1 + t.val := by
  rw [weight,ite_eq_right h,Real.sq_sqrt (by linarith [t.prop.1])]

theorem frame_sum (v : Frame) (i : Fin 3) :
    ‖v.val i‖ ^ 2 + ∑ j ∈ Finset.univ.erase i, ‖v.val j‖ ^ 2 = 5 := by
  rw [Finset.add_sum_erase _ (fun j => ‖v.val j‖ ^ 2) (Finset.mem_univ i)]
  exact ((frame_iff _).mp v.prop).2

theorem frame_bound (v : Frame) (i j : Fin 3) (h : j ≠ i) :
    ‖v.val i‖ ^ 2 + ‖v.val j‖ ^ 2 ≤ 5 := by
  rw [← frame_sum v i]
  exact add_le_add le_rfl (Finset.single_le_sum (f := fun k => ‖v.val k‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_erase.mpr ⟨h,Finset.mem_univ j⟩))

def stretch (i : Fin 3) (t : I) (v : F) : F := fun j => (weight i t j : ℂ) * v j

theorem stretch_sq (i : Fin 3) (t : I) (v : F) (j : Fin 3) :
    ‖stretch i t v j‖ ^ 2 = weight i t j ^ 2 * ‖v j‖ ^ 2 := by
  rw [stretch,norm_mul,Complex.norm_real,Real.norm_of_nonneg (weight_pos i t j).le,mul_pow]

theorem stretched (i : Fin 3) (t : I) (v : Frame) (hv : ‖v.val i‖ ^ 2 = 4) :
    stretch i t v.val ∈ FrameSet := by
  apply (frame_iff _).mpr
  constructor
  · intro j
    suffices h : ‖stretch i t v.val j‖ ^ 2 ≤ 4 by nlinarith
    rw [stretch_sq]
    by_cases h : j = i
    · subst j
      rw [axial,hv]
      linarith [t.prop.1]
    rw [off_axis i j h]
    have r := frame_bound v i j h
    nlinarith [t.prop.2,t.prop.1]
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),stretch_sq,axial,hv]
    have e : ∑ j ∈ Finset.univ.erase i, ‖stretch i t v.val j‖ ^ 2 =
        (1 + t.val) * ∑ j ∈ Finset.univ.erase i, ‖v.val j‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj => by
        rw [stretch_sq,off_axis i j (Finset.mem_erase.mp hj).1]
    rw [e,show ∑ j ∈ Finset.univ.erase i, ‖v.val j‖ ^ 2 = 1 by linarith [frame_sum v i]]
    ring

theorem face_sq (i : Fin 3) (x : S3) : ‖(faceRep i x).val i‖ ^ 2 = 4 := by
  change ‖faceVec i x i‖ ^ 2 = 4
  rw [face_main]
  norm_num

def moved (i : Fin 3) (x : S3) (t : I) : Frame :=
  ⟨_,stretched i t (faceRep i x) (face_sq i x)⟩

theorem moved_mag (i : Fin 3) (x : S3) (t : I) :
    mag i (q (moved i x t)) ^ 2 = 4 - t.val := by
  change ‖stretch i t (faceRep i x).val i‖ ^ 2 = _
  rw [stretch_sq,axial,face_sq]
  ring

def shrink (i : Fin 3) (t : I) (v : Frame) : F := fun j => v.val j / (weight i t j : ℂ)

theorem shrink_sq (i : Fin 3) (t : I) (v : Frame) (j : Fin 3) :
    ‖shrink i t v j‖ ^ 2 = ‖v.val j‖ ^ 2 / weight i t j ^ 2 := by
  rw [shrink,norm_div,Complex.norm_real,Real.norm_of_nonneg (weight_pos i t j).le,div_pow]

theorem shrink_axial (i : Fin 3) (t : I) (v : Frame) (h : ‖v.val i‖ ^ 2 = 4 - t.val) :
    ‖shrink i t v i‖ = 2 := by
  have s : ‖shrink i t v i‖ ^ 2 = 4 := by
    rw [shrink_sq,axial,h,div_eq_iff (by linarith [t.prop.2])]
    ring
  nlinarith [norm_nonneg (shrink i t v i)]

theorem shrunk (i : Fin 3) (t : I) (v : Frame) (h : ‖v.val i‖ ^ 2 = 4 - t.val) :
    shrink i t v ∈ FrameSet := by
  have d : 0 < 1 + t.val := by linarith [t.prop.1]
  apply (frame_iff _).mpr
  constructor
  · intro j
    by_cases e : j = i
    · subst j
      exact (shrink_axial i t v h).le
    suffices k : ‖shrink i t v j‖ ^ 2 ≤ 1 by nlinarith
    rw [shrink_sq,off_axis i j e,div_le_iff₀ d]
    linarith [frame_bound v i j e]
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),shrink_axial i t v h]
    have eq : ∑ j ∈ Finset.univ.erase i, ‖shrink i t v j‖ ^ 2 =
        (∑ j ∈ Finset.univ.erase i, ‖v.val j‖ ^ 2) / (1 + t.val) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j hj => by
        rw [shrink_sq,off_axis i j (Finset.mem_erase.mp hj).1]
    rw [eq,show ∑ j ∈ Finset.univ.erase i, ‖v.val j‖ ^ 2 = 1 + t.val by
      linarith [frame_sum v i],div_self d.ne']
    norm_num

end Chiral.Joint
