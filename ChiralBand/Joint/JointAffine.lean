-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.JointMiddle

@[expose] public section

/-! Inverse coordinates on the middle part of the shell. -/
noncomputable section
namespace Chiral.Joint
open Topology Set LensTower FreePlug FreePlug.A2
open scoped unitInterval

theorem vector_ne (x : X) : (‖x.val.1‖ : ℂ) ≠ 0 := by
  exact_mod_cast (norm_pos_iff.mpr x.prop.1).ne'

def unitDir (x : X) : S3 :=
  ⟨(‖x.val.1‖ : ℂ)⁻¹ • x.val.1,mem_sphere_zero_iff_norm.mpr (by
    have h := norm_pos_iff.mpr x.prop.1
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h,inv_mul_cancel₀ h.ne'])⟩

theorem unit_recover (x : X) :
    (affineRadius (affineWeight x).val : ℂ) • (unitDir x).val = x.val.1 := by
  rw [affineRadius_affineWeight]
  exact smul_inv_smul₀ (vector_ne x) _

def fromAffine (x : X) : ↥middle := by
  let t := sectionTime (affineWeight x)
  let z := x.val.2 * cbrt (1 - (affineWeight x).val)
  have he : cutoff t = (affineWeight x).val := section_cutoff _
  refine ⟨⟨(unitDir x,t,z),?_⟩,show cutoff t ∈ Ioo (0 : ℝ) 1 by rw [he]; exact affineWeight_range x⟩
  change z ^ 3 = rhs (unitDir x) t
  rw [rhs,he,← affineRadius_eq (affineWeight_range x)]
  change ((affineRadius (affineWeight x).val : ℂ) • (unitDir x).val : LensTower.V) 0 *
    ((affineRadius (affineWeight x).val : ℂ) • (unitDir x).val : LensTower.V) 1 = _
  rw [unit_recover,show z / cbrt (1 - (affineWeight x).val) = x.val.2 from
    mul_div_cancel_right₀ _ (cbrt_ne (sub_pos.mpr (affineWeight_range x).2))]
  exact x.prop.2

theorem fromAffine_cont : Continuous fromAffine := by
  have ha : Continuous unitDir := Continuous.subtype_mk
    ((Continuous.inv₀ (by fun_prop) vector_ne).smul (by fun_prop)) _
  have hb : Continuous sectionTime := by unfold sectionTime; fun_prop
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact ha.prodMk ((hb.comp affineWeight_cont).prodMk
    ((continuous_subtypeVal.snd).mul (cbrt_cont.comp
      (continuous_const.sub affineWeight_cont.subtypeVal))))

theorem affine_left (p : ↥middle) : fromAffine (toAffine p) = p := by
  let s := cutoff (height p.val)
  have h : s ∈ Ioo (0 : ℝ) 1 := p.prop
  refine Subtype.ext (Subtype.ext (Prod.ext (Subtype.ext ?_) (Prod.ext (section_time p) ?_)))
  · have e := unit_recover (toAffine p)
    rw [affineWeight_toAffine] at e
    exact smul_right_injective LensTower.V (show (affineRadius s : ℂ) ≠ 0 by
      exact_mod_cast (affineRadius_pos h).ne') e
  · change (p.val.val.2.2 / cbrt (1-s)) * cbrt (1-(affineWeight (toAffine p)).val) = _
    rw [affineWeight_toAffine]
    exact div_mul_cancel₀ _ (cbrt_ne (sub_pos.mpr h.2))

def middleHomeo : ↥middle ≃ₜ X where
  toFun := toAffine
  invFun := fromAffine
  left_inv := affine_left
  right_inv x := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change (affineRadius (cutoff (sectionTime (affineWeight x))) : ℂ) • (unitDir x).val = _
      rw [section_cutoff,unit_recover]
    · change x.val.2 * cbrt (1-(affineWeight x).val) /
        cbrt (1-cutoff (sectionTime (affineWeight x))) = _
      rw [section_cutoff,mul_div_cancel_right₀ _ (cbrt_ne (sub_pos.mpr (affineWeight_range x).2))]
  continuous_toFun := toAffine_cont
  continuous_invFun := fromAffine_cont

theorem middle_chart (p : Shell) (h : p ∈ middle) : HasChart p :=
  chart_down middle_open.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    (chart_up middleHomeo.isOpenEmbedding ⟨p,h⟩ (affine_chart _))

end Chiral.Joint
