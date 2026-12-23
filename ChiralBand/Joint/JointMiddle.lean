-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.JointRegular
public import ChiralBand.Joint.FreePlugShellHomology

@[expose] public section

/-! On the strictly increasing part of the cutoff, use the punctured affine smoothing.
The norm of the rescaled vector recovers the original time. -/
noncomputable section
namespace Chiral.Joint
open Topology Set LensTower FreePlug FreePlug.A2
open scoped unitInterval

theorem affine_chart (x : X) : HasChart x := by
  let e : Cap.Model ≃L[ℝ] LensTower.V :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Cap.Model,dimV])
  let : ChartedSpace Cap.Model LensTower.V := e.toHomeomorph.chartedSpace
  have hp (y : P) : HasChart y :=
    chart_part isClosed_singleton.isOpen_compl y.prop ⟨chartAt Cap.Model y.val,mem_chart_source _ _⟩
  have ha (r : H) (h : x ∈ panel r) : HasChart x :=
    chart_down (panel_open r).isOpenEmbedding_subtypeVal.isLocalHomeomorph
      (chart_up (A2.chart r).isOpenEmbedding ⟨x,h⟩ (hp _))
  have h : x ∈ (panel (label 0) ∪ panel (label 1)) ∪ panel (label 2) := by
    rw [panels_cover]; exact mem_univ _
  rcases h with (h|h)|h <;> exact ha _ h

def middle : Set Shell := {p | cutoff (height p) ∈ Ioo (0 : ℝ) 1}

theorem middle_open : IsOpen middle := isOpen_Ioo.preimage (cutoff_continuous.comp height_cont)

def affineRadius (s : ℝ) := Real.sqrt (s / (1-s))

theorem affineRadius_pos {s : ℝ} (h : s ∈ Ioo (0 : ℝ) 1) : 0 < affineRadius s :=
  Real.sqrt_pos.mpr (div_pos h.1 (sub_pos.mpr h.2))

theorem affineRadius_eq {s : ℝ} (h : s ∈ Ioo (0 : ℝ) 1) (x y z : ℂ) :
    (affineRadius s : ℂ) * x * ((affineRadius s : ℂ) * y) = (z / cbrt (1-s))^3 - 1 ↔
    z^3 = 1 - (s : ℂ) + (s : ℂ) * (x*y) := by
  have a := sub_pos.mpr h.2
  have b : 1 - (s : ℂ) ≠ 0 := by exact_mod_cast a.ne'
  rw [mul_mul_mul_comm,← sq,affineRadius,sqrt_pow (div_pos h.1 a).le,div_pow,cbrt_pow a.le,
    Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one]
  field_simp
  constructor <;> intro e <;> linear_combination -e

def toAffine (p : ↥middle) : X := by
  let s := cutoff (height p.val)
  have a : (affineRadius s : ℂ) ≠ 0 := by exact_mod_cast (affineRadius_pos p.prop).ne'
  have b : p.val.val.1.val ≠ 0 := norm_ne_zero_iff.mp (by
    rw [mem_sphere_zero_iff_norm.mp p.val.val.1.prop]; exact one_ne_zero)
  exact ⟨((affineRadius s : ℂ) • p.val.val.1.val,p.val.val.2.2 / cbrt (1-s)),
    smul_ne_zero a b,(affineRadius_eq p.prop _ _ _).mpr p.val.prop⟩

theorem toAffine_cont : Continuous toAffine := by
  have h : Continuous (fun p : ↥middle => affineRadius (cutoff (height p.val))) :=
    (Continuous.div (by fun_prop) (by fun_prop)
      (fun p => (sub_pos.mpr p.prop.2).ne')).sqrt
  apply Continuous.subtype_mk
  exact ((Complex.continuous_ofReal.comp h).smul (by fun_prop)).prodMk
    (Continuous.div (by fun_prop) (by fun_prop) (fun p => cbrt_ne (sub_pos.mpr p.prop.2)))

def affineWeight (x : X) : I := ⟨‖x.val.1‖^2 / (1 + ‖x.val.1‖^2),by
  constructor
  · positivity
  · exact (div_le_one (by positivity)).mpr (by linarith)⟩

theorem affineWeight_range (x : X) : (affineWeight x).val ∈ Ioo (0 : ℝ) 1 := by
  have h := norm_pos_iff.mpr x.prop.1
  exact ⟨div_pos (pow_pos h _) (by positivity),(div_lt_one (by positivity)).mpr (by linarith)⟩

theorem affineWeight_cont : Continuous affineWeight := by
  apply Continuous.subtype_mk
  exact Continuous.div (by fun_prop) (by fun_prop) (fun _ => by positivity)

theorem affineRadius_affineWeight (x : X) : affineRadius (affineWeight x).val = ‖x.val.1‖ := by
  have a : 1 + ‖x.val.1‖ ^ 2 ≠ 0 := by positivity
  have b := (sub_pos.mpr (affineWeight_range x).2).ne'
  have e : (affineWeight x).val / (1 - (affineWeight x).val) = ‖x.val.1‖ ^ 2 := by
    rw [div_eq_iff b]
    simp only [affineWeight]
    field_simp
    ring
  rw [affineRadius,e,Real.sqrt_sq (norm_nonneg _)]

theorem affineWeight_toAffine (p : ↥middle) : (affineWeight (toAffine p)).val = cutoff (height p.val) := by
  let s := cutoff (height p.val)
  have h : s ∈ Ioo (0 : ℝ) 1 := p.prop
  have hn : ‖(toAffine p).val.1‖ = affineRadius s := by
    change ‖(affineRadius s : ℂ) • p.val.val.1.val‖ = _
    rw [norm_smul,mem_sphere_zero_iff_norm.mp p.val.val.1.prop,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (affineRadius_pos h)]
  have a := sub_pos.mpr h.2
  change ‖(toAffine p).val.1‖ ^ 2 / (1 + ‖(toAffine p).val.1‖ ^ 2) = s
  rw [hn,div_eq_iff (by positivity),affineRadius,Real.sq_sqrt (div_pos h.1 a).le]
  field_simp
  ring

theorem section_time (p : ↥middle) : sectionTime (affineWeight (toAffine p)) = height p.val := by
  apply Subtype.ext
  change ((affineWeight (toAffine p)).val + 1)/3 = _
  rw [affineWeight_toAffine]
  generalize he : height p.val = t
  have h : cutoff t ∈ Ioo (0 : ℝ) 1 := he ▸ p.prop
  have a := lt_of_lt_of_le h.1 (min_le_right _ _)
  have b := h.2
  unfold cutoff at a b ⊢
  simp only [lt_max_iff,lt_self_iff_false,false_or] at a
  rw [max_eq_right a.le] at b ⊢
  rw [min_eq_right (lt_of_not_ge (fun e => b.ne (min_eq_left e))).le]
  ring

end Chiral.Joint
