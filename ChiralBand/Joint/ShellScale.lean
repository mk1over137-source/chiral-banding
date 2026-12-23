-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.ShellTurn

@[expose] public section

/-! The weighted normalization is inverse up to homotopy, in the direction
needed to retain the two chart classes. -/
noncomputable section
namespace FreePlug.A2
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology
open Chiral Chiral.Calibration DoubleCyl LensTower

open scoped unitInterval

def renorm (x : Cone) (a : ℝ) (ha : 0 < a) : Cone :=
  ⟨(((Real.sqrt a : ℂ)⁻¹) • x.val.1,x.val.2.1 / a,x.val.2.2 / cbrt a),
    smul_ne_zero (inv_ne_zero (sqrt_ne ha)) x.prop.1,div_nonneg x.prop.2.1 ha.le,by
    change (x.val.2.2 / cbrt a)^3 = ((x.val.2.1 / a : ℝ):ℂ) +
      ((Real.sqrt a : ℂ)⁻¹ * x.val.1 0) * ((Real.sqrt a : ℂ)⁻¹ * x.val.1 1)
    rw [div_pow,cbrt_pow ha.le,x.prop.2.2,Complex.ofReal_div,
      mul_mul_mul_comm _ (x.val.1 0),← sq,inv_pow,sqrt_pow ha.le]
    ring⟩

theorem renorm_one (x : Cone) : renorm x 1 one_pos = x := by
  apply Subtype.ext
  simp [renorm,cbrt]

theorem renorm_end (x : Cone) :
    renorm x (total x) (total_pos x) = liftPoint (radial x) := by
  apply Subtype.ext
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · change _ = (Real.sqrt (‖x.val.1‖ ^ 2 / total x) : ℂ) •
      ((‖x.val.1‖ : ℂ)⁻¹ • x.val.1)
    rw [smul_smul,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (norm_nonneg _),Complex.ofReal_div,
      div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ (cone_norm_ne x),one_mul]
    rfl
  · change x.val.2.1 / total x = 1 - ‖x.val.1‖ ^ 2 / total x
    rw [eq_sub_iff_add_eq,← add_div,add_comm,show ‖x.val.1‖^2 + x.val.2.1 = total x from rfl,
      div_self (total_pos x).ne']

def factorAlong (p : I × Cone) := (1-p.1.val) + p.1.val * total p.2

theorem along_pos (p : I × Cone) : 0 < factorAlong p := by
  rcases p.1.prop.1.eq_or_lt with h|h
  · simp [factorAlong,← h]
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr p.1.prop.2) (mul_pos h (total_pos _))

def normalize : C(Cone,Lower) := ⟨radial,radial_cont⟩

theorem normalize_homotopy :
    ((⟨liftPoint,lift_cont⟩ : C(Lower,Cone)).comp normalize).Homotopic (ContinuousMap.id Cone) := by
  have hc : Continuous factorAlong := by unfold factorAlong; fun_prop
  refine ContinuousMap.Homotopic.symm ⟨{
    toFun := fun p => renorm p.2 (factorAlong p) (along_pos p)
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_ }⟩
  · apply Continuous.subtype_mk
    exact ((Continuous.inv₀ (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hc))
      (fun p => sqrt_ne (along_pos p))).smul (by fun_prop)).prodMk
      ((Continuous.div (by fun_prop) hc (fun p => (along_pos p).ne')).prodMk
        (Continuous.div (by fun_prop) (cbrt_cont.comp hc) (fun p => cbrt_ne (along_pos p))))
  · intro x
    simpa [factorAlong] using renorm_one x
  · intro x
    simpa [factorAlong,normalize] using renorm_end x

end FreePlug.A2
