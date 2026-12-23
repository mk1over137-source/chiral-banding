-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.TorusChartBase
public import ChiralBand.Joint.CircleAdjust
public import ChiralBand.Joint.LensBranchSphere

@[expose] public section

/-!
# Image of the given torus parametrization in the sphere chart

The cylindrical radius is strictly positive. The Cayley coordinate is already
on a circle of radius 2 − √3, but has a nonuniform angular parameter. The disk
homeomorphism removes that angular distortion as well as changing the radius.
-/
noncomputable section
namespace TorusChart
open ChiralBand LensBranch

def exactAdjust : Adjust := ⟨adjust,adjust_one,adjust_boundary⟩

lemma phase_trig (u : ℝ) :
    phase u = (Real.cos u : ℂ) + Real.sin u * Complex.I := by
  rw [phase, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

lemma torus_xy (m : ℤ) (t : ℝ) :
    xy (torusKnotPoint m t) =
      ((2 + Real.cos (m * t) : ℝ) : ℂ) * phase (2 * t) := by
  change (((2 + Real.cos (m * t)) * Real.cos (2 * t) : ℝ) : ℂ) +
    (((2 + Real.cos (m * t)) * Real.sin (2 * t) : ℝ) : ℂ) * Complex.I = _
  rw [phase_trig, Complex.ofReal_mul, Complex.ofReal_mul, mul_add, mul_assoc]

lemma torus_radius_pos (u : ℝ) : 0 < 2 + Real.cos u := by
  linarith [Real.neg_one_le_cos u]

lemma torus_radius (m : ℤ) (t : ℝ) :
    ‖xy (torusKnotPoint m t)‖ = 2 + Real.cos (m * t) := by
  rw [torus_xy, norm_mul, norm_phase, mul_one, Complex.norm_of_nonneg
    (torus_radius_pos _).le]

lemma torus_w (m : ℤ) (t : ℝ) : w (torusKnotPoint m t) = 2 + phase (m * t) := by
  rw [w, torus_radius, phase_trig, Complex.ofReal_add, Complex.ofReal_ofNat, add_assoc]
  rfl

lemma r_cay : (r : ℂ) * (2 + a) = 1 := by
  have h : r * (2 + a) = 1 := by
    change (2 - a) * (2 + a) = 1
    nlinarith [asq]
  exact_mod_cast h

lemma torus_raw (m : ℤ) (t : ℝ) :
    (raw (torusKnotPoint m t)).val = (r : ℂ) *
      ((phase (m * t) + r) / (1 + r * phase (m * t))) := by
  let z := phase (m * t)
  have d := den (w (torusKnotPoint m t)) (by rw [wre]; positivity)
  have e : 1 + (r : ℂ) * z ≠ 0 := Radial.denom abs_r (norm_phase _)
  change cay (w (torusKnotPoint m t)) = _
  rw [cay, div_eq_iff d, torus_w]
  change 2 + z - a = (r : ℂ) * ((z + r) / (1 + r * z)) * (2 + z + a)
  have h : (r : ℂ) = 2 - a := by exact_mod_cast (show r = 2 - a from rfl)
  calc
    _ = z + (r : ℂ) := by rw [h]; ring
    _ = (z + r) / (1 + r * z) * (1 + r * z) := (div_mul_cancel₀ _ e).symm
    _ = (z + r) / (1 + r * z) * (r * (2 + z + a)) := by
      congr 1
      linear_combination -r_cay
    _ = _ := by ring

lemma first_on (m : ℤ) (t : ℝ) :
    first exactAdjust (torusKnotPoint m t) = (R : ℂ) * phase (m*t) :=
  adjust_on _ _ (norm_phase _) (torus_raw m t)

lemma second_on (m : ℤ) (t : ℝ) :
    second exactAdjust (torusKnotPoint m t) = (R : ℂ) * phase (2*t) := by
  have he : Real.sqrt (1 - R ^ 2) = R := by
    rw [R_sq, show (1:ℝ) - 1/2 = 1/2 by norm_num]
    rfl
  rw [second, first_on, norm_mul, norm_phase, mul_one, Complex.norm_of_nonneg R_pos.le,
    he, torus_radius, torus_xy, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr
      (torus_radius_pos _).ne')]

theorem exact_param (t : ℝ) :
    first exactAdjust (torusKnotPoint 9 t) = (LensBranch.standard t).val 0 ∧
    second exactAdjust (torusKnotPoint 9 t) = (LensBranch.standard t).val 1 := by
  rw [first_on, second_on, standard_zero, standard_one]
  norm_num [phase, R]

end TorusChart
