-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PlaneBag
public import ChiralBand.Joint.PunctureMove

@[expose] public section

/-! Radial retraction of either chart onto the unit three-sphere. -/
noncomputable section
namespace PlanePatch
open FreePlug Topology Metric LensTower
open scoped ComplexConjugate unitInterval

abbrev Shell := ↥(Bag false)

def rho (w : Shell) := Real.sqrt (‖w.val.1‖ ^ 2 + ‖w.val.2‖ ^ 2)

theorem rho_sq (w : Shell) :
    rho w ^ 2 = ‖w.val.1‖ ^ 2 + ‖w.val.2‖ ^ 2 :=
  Real.sq_sqrt (zero_le_one.trans w.prop.1)

theorem rho_ge (w : Shell) : 1 ≤ rho w := by
  simpa [rho] using Real.sqrt_le_sqrt w.prop.1

theorem rho_pos (w : Shell) : 0 < rho w := lt_of_lt_of_le zero_lt_one (rho_ge w)

theorem rho_cont : Continuous rho := by unfold rho; fun_prop

def scale (w : Pair) (a : ℝ) : Pair := (a • w.1,a • w.2)

theorem norm_scale (w : Pair) (a : ℝ) :
    ‖(scale w a).1‖ ^ 2 + ‖(scale w a).2‖ ^ 2 =
      a ^ 2 * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) := by
  simp [scale,mul_pow,mul_add]

theorem unit_scale (w : Shell) :
    ‖(scale w.val (rho w)⁻¹).1‖ ^ 2 + ‖(scale w.val (rho w)⁻¹).2‖ ^ 2 = 1 := by
  rw [norm_scale,← rho_sq,← mul_pow,inv_mul_cancel₀ (rho_pos w).ne',one_pow]

def toSphere : C(Shell,S3) where
  toFun w := ⟨!₂[(scale w.val (rho w)⁻¹).1,(scale w.val (rho w)⁻¹).2],
    (Puncture.sphere_iff _).mpr (unit_scale w)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
    apply continuous_pi
    intro i
    have c := rho_cont.inv₀ (fun w => (rho_pos w).ne')
    fin_cases i
    · exact c.smul (continuous_fst.comp continuous_subtypeVal)
    · exact c.smul (continuous_snd.comp continuous_subtypeVal)

theorem sphere_mem (x : S3) : (x.val 0,x.val 1) ∈ Bag false := by
  have h := (Puncture.sphere_iff x.val).mp x.prop
  change 1 ≤ ‖x.val 0‖ ^ 2 + ‖x.val 1‖ ^ 2 ∧ ‖x.val 0‖ ≤ 2 ∧
    2 * ‖x.val 0‖ ^ 2 + 3 * ‖x.val 1‖ ^ 2 < 10 ∧ _
  exact ⟨h.ge,by nlinarith [sq_nonneg ‖x.val 1‖],by nlinarith [sq_nonneg ‖x.val 0‖],
    fun f => nomatch f⟩

def fromSphere : C(S3,Shell) where
  toFun x := ⟨(x.val 0,x.val 1),sphere_mem x⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ((PiLp.continuous_apply 2 _ 0).comp continuous_subtypeVal).prodMk
      ((PiLp.continuous_apply 2 _ 1).comp continuous_subtypeVal)

theorem right_id (x : S3) : toSphere (fromSphere x) = x := by
  have h : rho (fromSphere x) = 1 := by
    change Real.sqrt (‖x.val 0‖ ^ 2 + ‖x.val 1‖ ^ 2) = 1
    rw [(Puncture.sphere_iff x.val).mp x.prop,Real.sqrt_one]
  apply Subtype.ext
  apply PiLp.ext
  intro i
  fin_cases i
  · change (rho (fromSphere x))⁻¹ • x.val 0 = _
    rw [h,inv_one,one_smul]; rfl
  · change (rho (fromSphere x))⁻¹ • x.val 1 = _
    rw [h,inv_one,one_smul]; rfl

end PlanePatch
