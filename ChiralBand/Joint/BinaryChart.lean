-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.HopfPDisk

@[expose] public section

/-! Homogeneous coordinates [u₀:u₁:w] for a continuous map to the Hopf cone.
On the closed part ‖u‖ ≤ ‖w‖ use the characteristic disk with coordinate w⁻¹ • u.
On the other closed part use the line at infinity [u₀:u₁]. -/
noncomputable section
namespace Chiral.Pinch.Hopf.Binary
open FreePlug LensTower Topology
open Metric

variable {u : V} {w : ℂ}

theorem near_ne (h : u ≠ 0 ∨ w ≠ 0) (le : ‖u‖ ≤ ‖w‖) : w ≠ 0 := by
  intro e
  have a := h.resolve_right (not_not.mpr e)
  exact (norm_pos_iff.mpr a).not_ge (le.trans_eq (e ▸ norm_zero))

theorem far_ne (h : u ≠ 0 ∨ w ≠ 0) (le : ‖w‖ ≤ ‖u‖) : u ≠ 0 := by
  intro e
  have b := h.resolve_left (not_not.mpr e)
  exact (norm_pos_iff.mpr b).not_ge (le.trans_eq (e ▸ norm_zero))

def affine (h : u ≠ 0 ∨ w ≠ 0) (le : ‖u‖ ≤ ‖w‖) : Ball4 :=
  ⟨w⁻¹ • u,mem_closedBall_zero_iff.mpr (by
    rw [norm_smul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr (near_ne h le)),mul_one]
    exact le)⟩

def infinity (u : V) (hu : u ≠ 0) : ↥Proj.line :=
  point (u 0) (u 1) (pair_ne ⟨u,hu⟩)

theorem infinity_smul (c : ℂ) (hu : u ≠ 0) (hc : c • u ≠ 0) :
    infinity (c • u) hc = infinity u hu := by
  apply point_eq_iff.mpr
  change (c * u 0) * u 1 = u 0 * (c * u 1)
  ring

theorem tie (h : u ≠ 0 ∨ w ≠ 0) (e : ‖u‖ = ‖w‖) :
    disk (affine h e.le) = includeCap hopf (infinity u (far_ne h e.ge)) := by
  have hc : ‖w⁻¹ • u‖ = 1 := by
    rw [norm_smul,norm_inv,e,inv_mul_cancel₀ (norm_ne_zero_iff.mpr (near_ne h e.le))]
  let x : S3 := ⟨w⁻¹ • u,mem_sphere_zero_iff_norm.mpr hc⟩
  exact (disk_edge x).trans
    (congrArg (includeCap hopf) (infinity_smul _ (far_ne h e.ge) (Detect.unitIn x).prop))

def coord (u : V) (w : ℂ) (h : u ≠ 0 ∨ w ≠ 0) : Cone hopf :=
  if le : ‖u‖ ≤ ‖w‖ then disk (affine h le)
  else includeCap hopf (infinity u (far_ne h (le_of_not_ge le)))

theorem coord_near (h : u ≠ 0 ∨ w ≠ 0) (le : ‖u‖ ≤ ‖w‖) :
    coord u w h = disk (affine h le) := dite_eq_left le

theorem coord_far (h : u ≠ 0 ∨ w ≠ 0) (le : ‖w‖ ≤ ‖u‖) :
    coord u w h = includeCap hopf (infinity u (far_ne h le)) := by
  by_cases g : ‖u‖ ≤ ‖w‖
  · exact (coord_near h g).trans (tie h (le_antisymm g le))
  exact dite_eq_right g

theorem coord_smul (c : ℂ) (h : u ≠ 0 ∨ w ≠ 0)
    (h' : c • u ≠ 0 ∨ c*w ≠ 0) : coord (c • u) (c*w) h' = coord u w h := by
  have hc : c ≠ 0 := by
    rintro rfl
    simp at h'
  rcases le_total ‖u‖ ‖w‖ with le | le
  · have ge : ‖c • u‖ ≤ ‖c*w‖ := by
      rw [norm_smul,norm_mul]
      exact mul_le_mul_of_nonneg_left le (norm_nonneg _)
    rw [coord_near h' ge,coord_near h le]
    congr 1
    apply Subtype.ext
    change (c*w)⁻¹ • (c • u) = w⁻¹ • u
    rw [mul_inv_rev,← smul_smul,inv_smul_smul₀ hc]
  have ge : ‖c*w‖ ≤ ‖c • u‖ := by
    rw [norm_smul,norm_mul]
    exact mul_le_mul_of_nonneg_left le (norm_nonneg _)
  rw [coord_far h' ge,coord_far h le,infinity_smul c (far_ne h le)]

variable {X : Type} [TopologicalSpace X] {a : X → V} {b : X → ℂ}
  (ha : Continuous a) (hb : Continuous b) (h : ∀ x, a x ≠ 0 ∨ b x ≠ 0)

include ha hb in
theorem continuous_near :
    ContinuousOn (fun x => coord (a x) (b x) (h x)) {x | ‖a x‖ ≤ ‖b x‖} := by
  let S := {x | ‖a x‖ ≤ ‖b x‖}
  rw [continuousOn_iff_continuous_domRestrict]
  have e : S.domRestrict (fun x => coord (a x) (b x) (h x)) =
      fun x => disk (affine (h x.val) x.prop) :=
    funext fun x => coord_near _ x.prop
  rw [e]
  refine disk.continuous.comp (f := fun x : S => affine (h x.val) x.prop) ?_
  exact (((hb.comp continuous_subtypeVal).inv₀
    (fun x : S => near_ne (h x.val) x.prop)).smul
    (ha.comp continuous_subtypeVal)).subtype_mk _

include ha in
theorem continuous_far :
    ContinuousOn (fun x => coord (a x) (b x) (h x)) {x | ‖b x‖ ≤ ‖a x‖} := by
  let S := {x | ‖b x‖ ≤ ‖a x‖}
  rw [continuousOn_iff_continuous_domRestrict]
  have e : S.domRestrict (fun x => coord (a x) (b x) (h x)) =
      fun x => includeCap hopf (infinity (a x.val) (far_ne (h x.val) x.prop)) :=
    funext fun x => coord_far _ x.prop
  rw [e]
  refine (includeCap hopf).continuous.comp (f := fun x : S =>
    infinity (a x.val) (far_ne (h x.val) x.prop)) ?_
  exact point_cont (x := fun x : S => a x.val 0) (y := fun x : S => a x.val 1)
    (by fun_prop) (by fun_prop) _

include ha hb in
theorem coord_cont : Continuous (fun x => coord (a x) (b x) (h x)) := by
  have e : {x | ‖a x‖ ≤ ‖b x‖} ∪ {x | ‖b x‖ ≤ ‖a x‖} = Set.univ :=
    Set.eq_univ_of_forall fun x => le_total ‖a x‖ ‖b x‖
  rw [← continuousOn_univ,← e]
  exact (continuous_near ha hb h).union_of_isClosed (continuous_far ha h)
    (isClosed_le ha.norm hb.norm) (isClosed_le hb.norm ha.norm)

end Chiral.Pinch.Hopf.Binary
