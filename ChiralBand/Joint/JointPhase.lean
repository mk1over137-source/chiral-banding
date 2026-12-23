-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.JointRegular

@[expose] public section

/-! Continuous phase coordinates on the side with larger first modulus.
The parameters include time, so the chart crosses the corner of the cutoff. -/
noncomputable section
namespace Chiral.Joint
open Topology Set DoubleCyl LensTower FreePlug
open scoped unitInterval

abbrev Params := (Circle × ℂ) × J

theorem param_chart (p : Params) : HasChart p := by
  let line := EuclideanSpace ℝ (Fin 1)
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  let : ChartedSpace line Circle := EuclideanSpace.instChartedSpaceSphere
  let e : Model3 ≃L[ℝ] (line × ℂ) := ContinuousLinearEquiv.ofFinrankEq
    (by simp [Model3,line,Module.finrank_prod,Complex.finrank_real_complex])
  let : ChartedSpace Model3 (line × ℂ) := e.toHomeomorph.chartedSpace
  let charts : ChartedSpace (line × ℂ) (Circle × ℂ) := prodChartedSpace line Circle ℂ ℂ
  let : ChartedSpace Model3 (Circle × ℂ) := ChartedSpace.comp Model3 (line × ℂ) _
  exact product_charts time_open p

def active : Set Params := {p | 0 < cutoff p.2.val}

theorem active_open : IsOpen active := isOpen_lt continuous_const (by fun_prop)

def desired (p : ↥active) : ℂ :=
  (p.val.1.2^3 - 1 + (cutoff p.val.2.val : ℂ)) / (cutoff p.val.2.val : ℂ)

theorem active_ne (p : ↥active) : (cutoff p.val.2.val : ℂ) ≠ 0 := by
  exact_mod_cast (show 0 < cutoff p.val.2.val from p.prop).ne'

theorem desired_cont : Continuous desired := Continuous.div (by fun_prop) (by fun_prop) active_ne

theorem desired_eq (p : ↥active) (x y : ℂ) :
    desired p = x * y ↔ p.val.1.2^3 =
      1 - (cutoff p.val.2.val : ℂ) + (cutoff p.val.2.val : ℂ) * (x*y) := by
  rw [desired,div_eq_iff (active_ne p)]
  constructor <;> intro h <;> linear_combination h

def window : Set ↥active := {p | 4 * ‖desired p‖ ^ 2 < 1}

theorem window_open : IsOpen window :=
  isOpen_lt (continuous_const.mul (desired_cont.norm.pow 2)) continuous_const

theorem window_chart (p : ↥window) : HasChart p :=
  chart_part window_open p.prop (chart_part active_open p.val.prop (param_chart p.val.val))

def radius (w : ℂ) := Real.sqrt ((1 + Real.sqrt (1 - 4 * ‖w‖ ^ 2))/2)

theorem radius_cont : Continuous radius := by unfold radius; fun_prop

theorem radius_pos (w : ℂ) : 0 < radius w := by unfold radius; positivity

theorem radius_sq (w : ℂ) : radius w ^ 2 = (1 + Real.sqrt (1 - 4 * ‖w‖ ^ 2))/2 :=
  Real.sq_sqrt (by positivity)

theorem radius_ident {w : ℂ} (h : 4 * ‖w‖ ^ 2 < 1) :
    radius w ^ 2 + (‖w‖ / radius w)^2 = 1 ∧ 1 < 2 * radius w ^ 2 := by
  have a := sub_pos.mpr h
  constructor
  · rw [div_pow,← eq_sub_iff_add_eq',div_eq_iff (pow_ne_zero _ (radius_pos w).ne'),radius_sq]
    nlinarith [Real.sq_sqrt a.le]
  · rw [radius_sq]
    linarith [Real.sqrt_pos.mpr a]

theorem radius_recover (x : S3) (h : 1 < 2 * ‖x.val 0‖ ^ 2) :
    4 * ‖x.val 0 * x.val 1‖ ^ 2 < 1 ∧ radius (x.val 0 * x.val 1) = ‖x.val 0‖ := by
  have a := (Puncture.sphere_iff _).mp x.prop
  have b : 1 - 4 * ‖x.val 0 * x.val 1‖ ^ 2 = (2 * ‖x.val 0‖ ^ 2 - 1)^2 := by
    rw [norm_mul,mul_pow,show ‖x.val 1‖ ^ 2 = 1 - ‖x.val 0‖ ^ 2 by linarith]
    ring
  have c := sub_pos.mpr h
  refine ⟨sub_pos.mp (b.symm ▸ sq_pos_of_pos c),?_⟩
  rw [radius,b,Real.sqrt_sq c.le,show (1 + (2 * ‖x.val 0‖ ^ 2 - 1))/2 = ‖x.val 0‖ ^ 2 by ring,
    Real.sqrt_sq (norm_nonneg _)]

end Chiral.Joint
