-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.DiskCaps

@[expose] public section

/-!
# A disk coordinate change for the torus chart

The radial map rescales the two intervals at a marked radius. On rays the
angular change is a disk Möbius map restricted to the unit circle. No polar
angle or branch of the argument is used.
-/

noncomputable section
namespace TorusChart
open DiskCaps Metric ComplexConjugate

def r : ℝ := 2 - Real.sqrt 3
def R : ℝ := Real.sqrt (1/2)

theorem r_pos : 0 < r := by
  unfold r
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
theorem r_lt_one : r < 1 := by
  unfold r
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
theorem R_pos : 0 < R := by unfold R; positivity
theorem R_lt_one : R < 1 := by
  unfold R
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 1/2 by norm_num)]

namespace Radial
variable {a b t : ℝ}

def changeRadius (a b t : ℝ) : ℝ :=
  if t ≤ a then t * b / a else b + (t - a) * (1 - b) / (1 - a)

theorem at_mark (ha : 0 < a) : changeRadius a b a = b := by
  rw [changeRadius, ite_eq_left le_rfl]
  field_simp

theorem at_zero (ha : 0 < a) : changeRadius a b 0 = 0 := by
  rw [changeRadius, ite_eq_left ha.le, zero_mul, zero_div]

theorem at_one (ha : a < 1) : changeRadius a b 1 = 1 := by
  rw [changeRadius, ite_eq_right ha.not_ge]
  have : 1 - a ≠ 0 := sub_ne_zero.mpr ha.ne'
  field_simp
  ring

theorem change_continuous (ha : 0 < a) (b : ℝ) : Continuous (changeRadius a b) := by
  unfold changeRadius
  apply continuous_if_le continuous_id continuous_const
  · fun_prop
  · fun_prop
  · intro t ht
    change t = a at ht
    rw [ht, sub_self, zero_mul, zero_div, add_zero]
    field_simp

theorem low (ha : 0 < a) (hb : 0 < b) (ht : t ≤ a) : t * b / a ≤ b :=
  (div_le_iff₀ ha).mpr (by rw [mul_comm b]; exact mul_le_mul_of_nonneg_right ht hb.le)

theorem positive (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1) (ht : 0 < t) :
    0 < changeRadius a b t := by
  rw [changeRadius]
  split
  · positivity
  · rename_i h
    have := sub_pos.mpr (lt_of_not_ge h)
    have := sub_pos.mpr ha'
    have := sub_pos.mpr hb'
    positivity

theorem le_one (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1) (ht : t ≤ 1) :
    changeRadius a b t ≤ 1 := by
  rw [changeRadius]
  split
  · rename_i h
    exact (low ha hb h).trans hb'.le
  · rw [← le_sub_iff_add_le', div_le_iff₀ (sub_pos.mpr ha')]
    rw [mul_comm (1 - b)]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_right ht _) (sub_nonneg.mpr hb'.le)

theorem undo (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1) (t : ℝ) :
    changeRadius b a (changeRadius a b t) = t := by
  by_cases h : t ≤ a
  · rw [changeRadius, changeRadius, ite_eq_left h, ite_eq_left (low ha hb h)]
    field_simp
  · have hu := sub_pos.mpr (lt_of_not_ge h)
    have hv := sub_pos.mpr ha'
    have hw := sub_pos.mpr hb'
    have hl : b < b + (t - a) * (1 - b) / (1 - a) := by
      exact lt_add_of_pos_right _ (by positivity)
    rw [changeRadius, changeRadius, ite_eq_right h, ite_eq_right hl.not_ge, add_sub_cancel_left]
    field_simp
    ring

/-- The angular fractional linear transformation. -/
def turn (q : ℝ) (z : ℂ) := (z + q) / (1 + q * z)

variable {q : ℝ} {z : ℂ}

theorem denom (hq : |q| < 1) (hz : ‖z‖ = 1) : 1 + (q : ℂ) * z ≠ 0 := by
  intro h
  have e : (q : ℂ) * z = -1 := eq_neg_of_add_eq_zero_right h
  have hh := congrArg norm e
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hz, mul_one, norm_neg, norm_one] at hh
  exact hq.ne hh

theorem turn_unit (hq : |q| < 1) (hz : ‖z‖ = 1) : ‖turn q z‖ = 1 := by
  have he : 1 + (q : ℂ) * z = z * conj (z + q) := by
    rw [map_add, Complex.conj_ofReal, mul_add, Complex.mul_conj', hz]
    simp [mul_comm]
  rw [turn, norm_div, div_eq_iff (norm_ne_zero_iff.mpr (denom hq hz)), one_mul, he,
    norm_mul, hz, one_mul, Complex.norm_conj]

theorem turn_undo (hq : |q| < 1) (hz : ‖z‖ = 1) : turn (-q) (turn q z) = z := by
  have hu := turn_unit hq hz
  have hq' : |-q| < 1 := by rwa [abs_neg]
  rw [turn, div_eq_iff (denom hq' hu), Complex.ofReal_neg]
  have h : turn q z * (1 + (q : ℂ) * z) = z + q :=
    div_mul_cancel₀ _ (denom hq hz)
  linear_combination h

/-- The radial factor forces continuity at the origin even though there is
no continuous choice of angle there. -/
def move (a b q : ℝ) (z : ℂ) : ℂ :=
  (changeRadius a b ‖z‖ : ℂ) * turn q (z / (‖z‖ : ℂ))

theorem move_zero (ha : 0 < a) (b q : ℝ) : move a b q 0 = 0 := by
  rw [move, norm_zero, at_zero ha, Complex.ofReal_zero, zero_mul]

theorem normalized (hz : z ≠ 0) : ‖z / (‖z‖ : ℂ)‖ = 1 := by
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr hz)]

theorem move_norm (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1)
    (hq : |q| < 1) (z : ℂ) :
    ‖move a b q z‖ = changeRadius a b ‖z‖ := by
  by_cases hz : z = 0
  · subst z
    rw [move_zero ha, norm_zero, at_zero ha]
  have hl := positive ha ha' hb hb' (norm_pos_iff.mpr hz)
  rw [move, norm_mul, turn_unit hq (normalized hz), mul_one, Complex.norm_real,
    Real.norm_of_nonneg hl.le]

theorem move_continuous (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1)
    (hq : |q| < 1) : Continuous (move a b q) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z = 0
  · subst z
    rw [ContinuousAt, move_zero ha, tendsto_zero_iff_norm_tendsto_zero]
    simp only [move_norm ha ha' hb hb' hq]
    simpa only [Function.comp_apply, norm_zero, at_zero ha] using!
      (((change_continuous ha b).comp (continuous_norm (E := ℂ))).tendsto 0)
  · have hd : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    have hw := denom hq (normalized hz)
    have hc := change_continuous ha b
    unfold move turn
    fun_prop

theorem move_undo (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1)
    (hq : |q| < 1) (z : ℂ) : move b a (-q) (move a b q z) = z := by
  by_cases hz : z = 0
  · subst z
    rw [move_zero ha, move_zero hb]
  have hl := positive ha ha' hb hb' (norm_pos_iff.mpr hz)
  have hc := Complex.ofReal_ne_zero.mpr hl.ne'
  rw [move, move_norm ha ha' hb hb' hq, undo ha ha' hb hb', move,
    mul_div_cancel_left₀ _ hc, turn_undo hq (normalized hz),
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]

def disk (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1)
    (hq : |q| < 1) (z : D) : D := ⟨move a b q z.val, by
  rw [mem_closedBall_zero_iff, move_norm ha ha' hb hb' hq]
  exact le_one ha ha' hb hb' (mem_closedBall_zero_iff.mp z.prop)⟩

def homeo (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1)
    (hq : |q| < 1) : D ≃ₜ D where
  toFun := disk ha ha' hb hb' hq
  invFun := disk hb hb' ha ha' (show |-q| < 1 by rwa [abs_neg])
  left_inv z := Subtype.ext (move_undo ha ha' hb hb' hq z.val)
  right_inv z := Subtype.ext (by
    have e := move_undo hb hb' ha ha' (show |-q| < 1 by rwa [abs_neg]) z.val
    rw [neg_neg] at e
    exact e)
  continuous_toFun :=
    ((move_continuous ha ha' hb hb' hq).comp continuous_subtypeVal).subtype_mk _
  continuous_invFun :=
    ((move_continuous hb hb' ha ha' (show |-q| < 1 by rwa [abs_neg])).comp
      continuous_subtypeVal).subtype_mk _

end Radial
open Radial

theorem abs_r : |r| < 1 := by rw [abs_of_pos r_pos]; exact r_lt_one
theorem abs_neg_r : |-r| < 1 := by rw [abs_neg]; exact abs_r

theorem R_sq : R ^ 2 = 1/2 := Real.sq_sqrt (by norm_num)

/-- Disk reparametrization carrying the marked circle to radius 1 / √2. -/
def adjust : D ≃ₜ D := homeo r_pos r_lt_one R_pos R_lt_one abs_neg_r

theorem adjust_norm (x : D) :
    ‖(adjust x).val‖ = changeRadius r R ‖x.val‖ :=
  move_norm r_pos r_lt_one R_pos R_lt_one abs_neg_r x.val

theorem adjust_boundary (x : D) :
    ‖(adjust x).val‖ = 1 ↔ ‖x.val‖ = 1 := by
  rw [adjust_norm]
  constructor
  · intro h
    rw [← undo r_pos r_lt_one R_pos R_lt_one ‖x.val‖, h, at_one R_lt_one]
  · intro h
    rw [h, at_one r_lt_one]

theorem adjust_one : adjust oneD = oneD := by
  apply Subtype.ext
  change move r R (-r) 1 = 1
  rw [move, norm_one, at_one r_lt_one, Complex.ofReal_one, div_one, one_mul, turn]
  exact (div_eq_iff (denom abs_neg_r norm_one)).mpr (by ring)

/-- Explicit action on the original marked curve. -/
theorem adjust_on (x : D) (v : ℂ) (hv : ‖v‖ = 1)
    (hx : x.val = (r : ℂ) * ((v + r) / (1 + r * v))) :
    (adjust x).val = (R : ℂ) * v := by
  change x.val = (r : ℂ) * turn r v at hx
  have hw : ‖x.val‖ = r := by
    rw [hx, norm_mul, turn_unit abs_r hv, mul_one, Complex.norm_real,
      Real.norm_of_nonneg r_pos.le]
  change move r R (-r) x.val = _
  rw [move, hw, at_mark r_pos, hx,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr r_pos.ne'), turn_undo abs_r hv]

end TorusChart
