-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Law.Glob

@[expose] public section

/-! Regularity of the two sections in the charts near the caps. -/

noncomputable section

namespace Chiral.Generic

open Topology LensTower FreePlug DoubleCyl CapForm GlueCover Chiral.Cap Chiral.Carrier
open scoped unitInterval ComplexConjugate

theorem phasing_smooth (η : ℂ) (i : Fin 3) : ContDiff ℝ 2 (phasing η i) := by
  unfold phasing
  exact contDiff_const.add ((Complex.ofRealCLM.contDiff.comp
    Real.smoothTransition.contDiff).mul contDiff_const)

/-- The phase is smooth in the chart. -/
theorem phase_near {η : ℂ} {p : Pl} (hp : p ∈ Dom) :
    ContDiffAt ℝ 1 (fun x ↦ phasing η (sheet x) ((4 * clock x - 1) / 3)) p := by
  have s (i : Fin 3) : ContDiffAt ℝ 1 (fun x ↦ phasing η i ((4 * clock x - 1) / 3)) p :=
    (((phasing_smooth η i).of_le (by norm_num)).contDiffAt).comp p
      (((contDiffAt_const.mul (clock_smooth.of_le (by norm_num)).contDiffAt).sub contDiffAt_const).div_const _)
  rcases hp.2.1 with l | l
  · refine (s 0).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt clock_cont continuous_const).mem_nhds
      (show clock p < 1 / 4 by linarith)] with x hx
    have hx' : clock x < 1 / 4 := hx
    rw [phasing_zero _ _ (by linarith), phasing_zero _ _ (by linarith)]
  · refine (s (sheet p)).congr_of_eventuallyEq ?_
    filter_upwards [sheet_near l] with x hx
    rw [hx]

theorem gain_near {p : Pl} (h : clock p ≠ 1) : ContDiffAt ℝ 1 (fun x ↦ (gain x : ℂ)) p := by
  rcases lt_or_gt_of_ne h with l | l
  · refine (contDiffAt_const (c := ((1 : ℝ) : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt clock_cont continuous_const).mem_nhds l] with x hx
    rw [gain, ite_eq_left (le_of_lt hx)]
  · have a : 4 + clock p ≠ 0 := by linarith
    have : ContDiffAt ℝ 1 (fun x ↦ ((5 / (4 + clock x) : ℝ) : ℂ)) p :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp p
        (contDiffAt_const.div (contDiffAt_const.add (clock_smooth.of_le (by norm_num)).contDiffAt) a)
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const clock_cont).mem_nhds l] with x hx
    rw [gain, ite_eq_right (not_le.2 hx)]

/-- Common zeros of the two sections on the cap do not lie on the level `clock p = 1`. -/
theorem twin_level {ω : ℂ} (h : IsPrimitiveRoot ω 3) {p : Pl} (hp : p ≠ 0) (a : cap ω p = 0)
    (b : cap (ω ^ 2) p = 0) : clock p ≠ 1 := by
  obtain ⟨e, f⟩ := twin_iff h a b
  intro c
  have q := quad_cub p
  rw [quad_eq, e, Complex.norm_conj, c] at q
  have n := congrArg norm f
  rw [norm_pow, Complex.norm_conj, norm_mul, Complex.norm_ofNat] at n
  have k := cub_ne' hp
  have l : ‖(cub p).1‖ ≠ 0 := by
    intro z
    have z1 := norm_eq_zero.1 z
    exact k (Prod.ext z1 (by rw [e, z1]; simp))
  have m : ‖(cub p).1‖ = 2 := mul_right_cancel₀ l (by rw [← n]; ring)
  rw [m] at q
  norm_num at q

theorem deriv_mul_zero {a f : Pl → ℂ} {p : Pl} (ha : DifferentiableAt ℝ a p) (hf : DifferentiableAt ℝ f p)
    (z : f p = 0) (d : Pl) : fderiv ℝ (fun x ↦ a x * f x) p d = a p * fderiv ℝ f p d := by
  rw [fderiv_fun_mul ha hf]
  simp [z]

section Data

variable {ω : ℂ} (h : IsPrimitiveRoot ω 3) {g : Pl → ℂ} {ε : ℝ} {z w f k : Pl → ℂ}
  (N : Neck ω g ε z w f k)

include N in
theorem Neck.lip_z : Lip ω f z where
  cont_f := fun p hp ↦ (N.smooth_f p hp).continuousAt.continuousWithinAt
  cont_Z := fun p hp ↦ (N.smooth_z p hp).continuousAt.continuousWithinAt
  weight_f := N.weight_f
  weight_Z := N.weight_z
  hom := N.hom_f
  low := N.low_z
  high := N.high_z

include N in
theorem Neck.lip_w : Lip (ω ^ 2) k w where
  cont_f := fun p hp ↦ (N.smooth_k p hp).continuousAt.continuousWithinAt
  cont_Z := fun p hp ↦ (N.smooth_w p hp).continuousAt.continuousWithinAt
  weight_f := N.weight_k
  weight_Z := N.weight_w
  hom := N.hom_k
  low := N.low_w
  high := N.high_w

/-- The quotient of the two sections in the chart. -/
def rate (ω : ℂ) (z w : Pl → ℂ) (p : Pl) : ℂ :=
  phasing ω (sheet p) ((4 * clock p - 1) / 3) / phasing (ω ^ 2) (sheet p) ((4 * clock p - 1) / 3) *
    (z p / w p)

theorem rate_eq (z w : Pl → ℂ) (p : Pl) :
    phasing ω (sheet p) ((4 * clock p - 1) / 3) * (gain p * z p) /
      (phasing (ω ^ 2) (sheet p) ((4 * clock p - 1) / 3) * (gain p * w p)) = rate ω z w p := by
  have : (gain p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (gain_pos p).ne'
  rw [rate, mul_div_mul_comm, mul_div_mul_left _ _ this]

include h N in
/-- The quotient is regular at its zeros in the chart. -/
theorem rate_reg {p : Pl} (hp : p ∈ Dom) (a : z p = 0) (b : w p ≠ 0) :
    ContDiffAt ℝ 1 (rate ω z w) p ∧ Function.Surjective (fderiv ℝ (rate ω z w) p) := by
  have h2 : (ω ^ 2) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, h.pow_eq_one, one_pow]
  have c1 := coef_ne h.pow_eq_one (sheet p) ((4 * clock p - 1) / 3)
  have c2 := coef_ne h2 (sheet p) ((4 * clock p - 1) / 3)
  have sz := (N.smooth_z p hp.1).of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  have sw := (N.smooth_w p hp.1).of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  let m : Pl → ℂ := fun x ↦ phasing ω (sheet x) ((4 * clock x - 1) / 3) *
    (phasing (ω ^ 2) (sheet x) ((4 * clock x - 1) / 3))⁻¹ * (w x)⁻¹
  have sm : ContDiffAt ℝ 1 m p := ((phase_near hp).mul ((phase_near hp).inv c2)).mul (sw.inv b)
  have e : rate ω z w = fun x ↦ m x * z x := by
    funext x
    simp only [rate, m]
    ring
  have m0 : m p ≠ 0 := mul_ne_zero (mul_ne_zero c1 (inv_ne_zero c2)) (inv_ne_zero b)
  rw [e]
  refine ⟨sm.mul sz, fun y ↦ ?_⟩
  obtain ⟨d, hd⟩ := N.onto p hp.1 a b ((m p)⁻¹ * y)
  refine ⟨d, ?_⟩
  rw [deriv_mul_zero (sm.differentiableAt one_ne_zero) (sz.differentiableAt one_ne_zero) a, hd,
    mul_inv_cancel_left₀ m0]

/-- One of the sections in the chart. -/
def full (η : ℂ) (z : Pl → ℂ) (p : Pl) : ℂ := phasing η (sheet p) ((4 * clock p - 1) / 3) * (gain p * z p)

include h N in
/-- The common zeros are nondegenerate in the chart. -/
theorem full_twin {p : Pl} (hp : p ∈ Dom) (a : z p = 0) (b : w p = 0) :
    ContDiffAt ℝ 1 (full ω z) p ∧ ContDiffAt ℝ 1 (full (ω ^ 2) w) p ∧
      ∀ d, fderiv ℝ (full ω z) p d = 0 → fderiv ℝ (full (ω ^ 2) w) p d = 0 → d = 0 := by
  have h2 : (ω ^ 2) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, h.pow_eq_one, one_pow]
  have c1 := coef_ne h.pow_eq_one (sheet p) ((4 * clock p - 1) / 3)
  have c2 := coef_ne h2 (sheet p) ((4 * clock p - 1) / 3)
  have g0 : (gain p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (gain_pos p).ne'
  have sz := (N.smooth_z p hp.1).of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  have sw := (N.smooth_w p hp.1).of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  have c : clock p ≠ 1 := by
    intro c
    have l : 1 / 16 ≤ clock p := by rw [c]; norm_num
    rw [N.high_z p l] at a
    rw [N.high_w p l] at b
    exact twin_level h hp.1 a b c
  have s1 : ContDiffAt ℝ 1 (fun x ↦ phasing ω (sheet x) ((4 * clock x - 1) / 3) * (gain x : ℂ)) p :=
    (phase_near hp).mul (gain_near c)
  have s2 : ContDiffAt ℝ 1 (fun x ↦ phasing (ω ^ 2) (sheet x) ((4 * clock x - 1) / 3) * (gain x : ℂ)) p :=
    (phase_near hp).mul (gain_near c)
  have e1 : full ω z = fun x ↦ phasing ω (sheet x) ((4 * clock x - 1) / 3) * (gain x : ℂ) * z x := by
    funext x; simp only [full]; ring
  have e2 : full (ω ^ 2) w =
      fun x ↦ phasing (ω ^ 2) (sheet x) ((4 * clock x - 1) / 3) * (gain x : ℂ) * w x := by
    funext x; simp only [full]; ring
  rw [e1, e2]
  refine ⟨s1.mul sz, s2.mul sw, fun d hd hd' ↦ ?_⟩
  rw [deriv_mul_zero (s1.differentiableAt one_ne_zero) (sz.differentiableAt one_ne_zero) a] at hd
  rw [deriv_mul_zero (s2.differentiableAt one_ne_zero) (sw.differentiableAt one_ne_zero) b] at hd'
  exact N.twin p hp.1 a b d ((mul_eq_zero.1 hd).resolve_left (mul_ne_zero c1 g0))
    ((mul_eq_zero.1 hd').resolve_left (mul_ne_zero c2 g0))

end Data

end Chiral.Generic
