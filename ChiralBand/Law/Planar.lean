-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import Mathlib
public import ChiralBand.Law.Turn

@[expose] public section

/-! A planar map with three sheets at infinity.

`pant a` maps the plane without `1` and `-1` to the plane. Where its value is
larger than three in size, the point lies on exactly one of three sheets: near
infinity, near `1`, or near `-1`, and there the map has a simple formula. -/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Chiral.Carrier

open TopologicalSpace Topology ComplexConjugate

/-- Truncation to the unit interval. -/
def trunc (r : ℝ) : ℝ := max 0 (min 1 r)

theorem trunc_cont : Continuous trunc := by
  unfold trunc
  fun_prop

theorem trunc_zero {r : ℝ} (h : r ≤ 0) : trunc r = 0 := by
  rw [trunc, min_eq_right (h.trans zero_le_one), max_eq_left h]

theorem trunc_one {r : ℝ} (h : 1 ≤ r) : trunc r = 1 := by
  rw [trunc, min_eq_left h, max_eq_right zero_le_one]

theorem trunc_nonneg (r : ℝ) : 0 ≤ trunc r := le_max_left _ _

theorem trunc_le (r : ℝ) : trunc r ≤ 1 := max_le zero_le_one (min_le_left _ _)

/-- The part of the planar map near a finite puncture. -/
def bud (w : ℂ) : ℂ := (trunc (2 - 4 * ‖w‖) : ℂ) * w⁻¹

/-- The part of the planar map near infinity. -/
def far (q : ℂ) : ℂ := (trunc (‖q‖ - 2) : ℂ) * q

/-- The planar map. -/
def pant (a : Circle) (q : ℂ) : ℂ := far q + (3 / 4 : ℝ) * a * (bud (q - 1) + bud (q + 1))

/-- Its size, which does not depend on `a`. -/
def size (q : ℂ) : ℝ := ‖far q‖ + 3 / 4 * (‖bud (q - 1)‖ + ‖bud (q + 1)‖)

theorem bud_zero {w : ℂ} (h : 1 / 2 ≤ ‖w‖) : bud w = 0 := by
  rw [bud, trunc_zero (by linarith), Complex.ofReal_zero, zero_mul]

theorem bud_one {w : ℂ} (h : ‖w‖ ≤ 1 / 4) : bud w = w⁻¹ := by
  rw [bud, trunc_one (by linarith), Complex.ofReal_one, one_mul]

theorem bud_le (w : ℂ) : ‖bud w‖ ≤ ‖w‖⁻¹ := by
  rw [bud, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (trunc_nonneg _)]
  exact mul_le_of_le_one_left (by positivity) (trunc_le _)

theorem far_zero {q : ℂ} (h : ‖q‖ ≤ 2) : far q = 0 := by
  rw [far, trunc_zero (by linarith), Complex.ofReal_zero, zero_mul]

theorem far_one {q : ℂ} (h : 3 ≤ ‖q‖) : far q = q := by
  rw [far, trunc_one (by linarith), Complex.ofReal_one, one_mul]

theorem far_le (q : ℂ) : ‖far q‖ ≤ ‖q‖ := by
  rw [far, norm_mul, Complex.norm_real, Real.norm_of_nonneg (trunc_nonneg _)]
  exact mul_le_of_le_one_left (by positivity) (trunc_le _)

theorem gap (q : ℂ) : 2 ≤ ‖q - 1‖ + ‖q + 1‖ := by
  have := norm_sub_le (q + 1) (q - 1)
  rw [show q + 1 - (q - 1) = 2 by ring] at this
  simp at this
  linarith

theorem near_one (q : ℂ) : ‖q‖ ≤ ‖q - 1‖ + 1 := by
  have := norm_add_le (q - 1) 1
  simpa using this

theorem near_neg (q : ℂ) : ‖q‖ ≤ ‖q + 1‖ + 1 := by
  have := norm_sub_le (q + 1) 1
  simpa using this

/-- At most one of the three parts is nonzero. -/
theorem parts (q : ℂ) :
    (bud (q - 1) = 0 ∧ bud (q + 1) = 0) ∨ (far q = 0 ∧ bud (q + 1) = 0) ∨
      (far q = 0 ∧ bud (q - 1) = 0) := by
  by_cases h : 1 / 2 ≤ ‖q - 1‖
  · by_cases k : 1 / 2 ≤ ‖q + 1‖
    · exact Or.inl ⟨bud_zero h, bud_zero k⟩
    · exact Or.inr (Or.inr ⟨far_zero (by linarith [near_neg q]), bud_zero h⟩)
  · exact Or.inr (Or.inl ⟨far_zero (by linarith [near_one q]), bud_zero (by linarith [gap q])⟩)

theorem pant_norm (a : Circle) (q : ℂ) : ‖pant a q‖ = size q := by
  have e (w : ℂ) : ‖(3 / 4 : ℝ) * (a : ℂ) * w‖ = 3 / 4 * ‖w‖ := by
    rw [norm_mul, norm_mul, Circle.norm_coe, Complex.norm_real]
    norm_num
  rw [pant, size]
  rcases parts q with ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩ <;> rw [h, k] <;> simp only [zero_add, add_zero, norm_zero, mul_zero, e]

theorem size_conj (q : ℂ) : size (conj q) = size q := by
  have a (w : ℂ) : ‖bud (conj w)‖ = ‖bud w‖ := by
    rw [bud, bud, norm_mul, norm_mul, norm_inv, norm_inv, Complex.norm_conj]
  have b : ‖far (conj q)‖ = ‖far q‖ := by
    rw [far, far, norm_mul, norm_mul, Complex.norm_conj]
  rw [size, size, b, show conj q - 1 = conj (q - 1) by simp, show conj q + 1 = conj (q + 1) by simp,
    a, a]

/-- The three sheets. -/
def leaf (a : Circle) (r : Fin 3) (v : ℂ) : ℂ :=
  match r with
  | 0 => v
  | 1 => 1 + (3 / 4 : ℝ) * a * v⁻¹
  | 2 => -1 + (3 / 4 : ℝ) * a * v⁻¹

theorem small_inv (a : Circle) {v : ℂ} (h : 3 ≤ ‖v‖) : ‖((3 / 4 : ℝ) * a * v⁻¹ : ℂ)‖ ≤ 1 / 4 := by
  rw [norm_mul, norm_mul, Circle.norm_coe, Complex.norm_real, norm_inv,
    Real.norm_of_nonneg (by norm_num)]
  have : ‖v‖⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) h
  linarith

theorem pant_one (a : Circle) {q : ℂ} (h : ‖q - 1‖ ≤ 1 / 4) :
    pant a q = (3 / 4 : ℝ) * a * (q - 1)⁻¹ := by
  rw [pant, far_zero (by linarith [near_one q]), bud_one h, bud_zero (by linarith [gap q]),
    zero_add, add_zero]

theorem pant_neg (a : Circle) {q : ℂ} (h : ‖q + 1‖ ≤ 1 / 4) :
    pant a q = (3 / 4 : ℝ) * a * (q + 1)⁻¹ := by
  rw [pant, far_zero (by linarith [near_neg q]), bud_one h, bud_zero (by linarith [gap q]),
    zero_add, zero_add]

theorem pant_far (a : Circle) {q : ℂ} (h : 3 ≤ ‖q‖) : pant a q = q := by
  rw [pant, far_one h, bud_zero (by linarith [near_one q]), bud_zero (by linarith [near_neg q])]
  simp

theorem twice (a : Circle) (v : ℂ) :
    ((3 / 4 : ℝ) : ℂ) * (a : ℂ) * (((3 / 4 : ℝ) : ℂ) * (a : ℂ) * v⁻¹)⁻¹ = v := by
  have ha : (a : ℂ) ≠ 0 := a.coe_ne_zero
  by_cases hv : v = 0
  · simp [hv]
  · push_cast
    field_simp

/-- On each sheet the planar map undoes the parametrisation. -/
theorem pant_leaf (a : Circle) (r : Fin 3) {v : ℂ} (h : 3 ≤ ‖v‖) : pant a (leaf a r v) = v := by
  have k := small_inv a h
  match r with
  | 0 => exact pant_far a h
  | 1 =>
    have e : leaf a 1 v - 1 = (3 / 4 : ℝ) * a * v⁻¹ := add_sub_cancel_left _ _
    rw [pant_one a (e ▸ k), e, twice]
  | 2 =>
    have e : leaf a 2 v + 1 = (3 / 4 : ℝ) * a * v⁻¹ := by
      rw [leaf]
      ring
    rw [pant_neg a (e ▸ k), e, twice]

/-- Where the planar map is large, the point is on one of the sheets. -/
theorem sheet (a : Circle) {q : ℂ} (h : 3 < ‖pant a q‖) : ∃ r, leaf a r (pant a q) = q := by
  rw [pant_norm, size] at h
  have half {w : ℂ} (h : 3 < 3 / 4 * ‖bud w‖) : ‖w‖ ≤ 1 / 4 := by
    by_contra c
    have c := not_le.1 c
    have := (bud_le w).trans (inv_anti₀ (by norm_num) c.le)
    norm_num at this
    linarith
  rcases parts q with ⟨k, l⟩ | ⟨k, l⟩ | ⟨k, l⟩ <;> rw [k, l] at h <;> simp only [zero_add, add_zero, norm_zero, mul_zero] at h
  · have : 3 ≤ ‖q‖ := (h.trans_le (far_le q)).le
    exact ⟨0, pant_far a this⟩
  · refine ⟨1, ?_⟩
    rw [leaf, pant_one a (half h), twice]
    ring
  · refine ⟨2, ?_⟩
    rw [leaf, pant_neg a (half h), twice]
    ring

/-- The plane without the two punctures. -/
def Holes : Set ℂ := {q | q ≠ 1 ∧ q ≠ -1}

theorem holes_open : IsOpen Holes := isOpen_ne.inter isOpen_ne

theorem leaf_holes (a : Circle) (r : Fin 3) {v : ℂ} (h : 3 ≤ ‖v‖) : leaf a r v ∈ Holes := by
  have hv : v ≠ 0 := by
    rintro rfl
    norm_num at h
  have k := small_inv a h
  have nz : ((3 / 4 : ℝ) * a * v⁻¹ : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) a.coe_ne_zero) (inv_ne_zero hv)
  match r with
  | 0 =>
    constructor <;> rintro rfl <;> norm_num [leaf] at h
  | 1 =>
    refine ⟨fun e ↦ nz ?_, fun e ↦ ?_⟩
    · rw [leaf] at e
      exact add_eq_left.1 e
    · rw [leaf] at e
      rw [show ((3 / 4 : ℝ) * a * v⁻¹ : ℂ) = -2 by linear_combination e] at k
      norm_num at k
  | 2 =>
    refine ⟨fun e ↦ ?_, fun e ↦ nz ?_⟩
    · rw [leaf] at e
      rw [show ((3 / 4 : ℝ) * a * v⁻¹ : ℂ) = 2 by linear_combination e] at k
      norm_num at k
    · rw [leaf] at e
      exact add_eq_left.1 e

theorem far_cont : Continuous far :=
  (Complex.continuous_ofReal.comp (trunc_cont.comp (continuous_norm.sub continuous_const))).mul
    continuous_id

theorem bud_cont : ContinuousOn bud {w | w ≠ 0} :=
  (Complex.continuous_ofReal.comp (trunc_cont.comp (continuous_const.sub
    (continuous_const.mul continuous_norm)))).continuousOn.mul (continuousOn_id.inv₀ fun _ h ↦ h)

theorem pant_cont : ContinuousOn (fun p : Circle × ℂ ↦ pant p.1 p.2) {p | p.2 ∈ Holes} := by
  have a : ContinuousOn (fun p : Circle × ℂ ↦ bud (p.2 - 1)) {p | p.2 ∈ Holes} :=
    bud_cont.comp (by fun_prop) fun p hp ↦ sub_ne_zero.2 hp.1
  have b : ContinuousOn (fun p : Circle × ℂ ↦ bud (p.2 + 1)) {p | p.2 ∈ Holes} :=
    bud_cont.comp (by fun_prop) fun p hp e ↦ hp.2 (eq_neg_of_add_eq_zero_left e)
  have c : Continuous fun p : Circle × ℂ ↦ ((3 / 4 : ℝ) : ℂ) * (p.1 : ℂ) := by fun_prop
  exact (far_cont.comp continuous_snd).continuousOn.add (c.continuousOn.mul (a.add b))

/-- The part of the plane where the planar map is not too large is bounded away
from the punctures. -/
theorem core {q : ℂ} (h : size q ≤ 4) (hq : q ∈ Holes) :
    ‖q‖ ≤ 4 ∧ 1 / 8 ≤ ‖q - 1‖ ∧ 1 / 8 ≤ ‖q + 1‖ := by
  have f := norm_nonneg (far q)
  have g := norm_nonneg (bud (q - 1))
  have k := norm_nonneg (bud (q + 1))
  rw [size] at h
  have half {w : ℂ} (nz : w ≠ 0) (h : 3 / 4 * ‖bud w‖ ≤ 4) : 1 / 8 ≤ ‖w‖ := by
    by_contra c
    have c := not_le.1 c
    rw [bud_one (by linarith), norm_inv] at h
    have := inv_anti₀ (norm_pos_iff.2 nz) c.le
    norm_num at this
    linarith
  refine ⟨?_, half (sub_ne_zero.2 hq.1) (by linarith),
    half (fun e ↦ hq.2 (eq_neg_of_add_eq_zero_left e)) (by linarith)⟩
  by_contra c
  rw [far_one (by linarith)] at h
  linarith

end Chiral.Carrier
