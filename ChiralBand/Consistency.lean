-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Statement

/-! # Checks of the definitions

The results of this file are checks of the definitions in `ChiralBand.Statement`. They are not
used in the proof of the main theorem.

* The torus knot `T(2,m)` with `m` odd is a smooth knot, and `T(2,-m)` is its mirror image.
* Ambient isotopy is an equivalence relation.
* Bands exist, so there are knots that a single smoothing converts into something. -/

@[expose] public section

namespace ChiralBand

open scoped ContDiff
open Real

/-- Two real numbers with the same cosine and the same sine differ by a multiple of `2π`. -/
theorem exists_eq_add_two_pi {a b : ℝ} (hc : cos a = cos b) (hs : sin a = sin b) :
    ∃ k : ℤ, a = b + 2 * π * k := by
  obtain ⟨k, hk⟩ := Angle.angle_eq_iff_two_pi_dvd_sub.mp (Angle.cos_sin_inj hc hs)
  exact ⟨k, by linarith⟩

/-- Two points of `[0,1)` that differ by an integer are equal. -/
theorem eq_of_eq_add_int {t u : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) (hu : u ∈ Set.Ico (0 : ℝ) 1)
    {k : ℤ} (h : t = u + k) : t = u := by
  have h₁ : (k : ℝ) < 1 := by linarith [ht.2, hu.1]
  have h₂ : (-1 : ℝ) < k := by linarith [ht.1, hu.2]
  have hk : k = 0 := by
    have : k < 1 := by exact_mod_cast h₁
    have : -1 < k := by exact_mod_cast h₂
    omega
  simpa [hk] using h

/-- The coordinates of a curve in `ℝ³` with derivative zero have derivative zero. -/
theorem hasDerivAt_coord {γ : ℝ → E3} {t : ℝ} (hγ : ContDiff ℝ ∞ γ) (h : deriv γ t = 0)
    (i : Fin 3) : HasDerivAt (fun s => γ s i) 0 t := by
  have h₁ : HasDerivAt γ 0 t := h ▸ (hγ.differentiable (by simp) t).hasDerivAt
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t h₁

/-- The parametrisation of the torus knot is smooth. -/
theorem contDiff_torusKnotPoint (m : ℤ) : ContDiff ℝ ∞ (torusKnotPoint m) := by
  refine contDiff_euclidean.mpr fun i => ?_
  fin_cases i <;> simp [torusKnotPoint] <;> fun_prop

/-- A point of the torus knot determines `2t` and `mt` up to multiples of `2π`. -/
theorem torusKnotPoint_eq {m : ℤ} {a b : ℝ} (h : torusKnotPoint m a = torusKnotPoint m b) :
    (∃ k : ℤ, 2 * a = 2 * b + 2 * π * k) ∧ ∃ l : ℤ, m * a = m * b + 2 * π * l := by
  have h₀ := congrArg (fun p : E3 => p 0) h
  have h₁ := congrArg (fun p : E3 => p 1) h
  have h₂ := congrArg (fun p : E3 => p 2) h
  simp only [torusKnotPoint, PiLp.toLp_apply, Matrix.cons_val] at h₀ h₁ h₂
  have ha : 0 < 2 + cos (m * a) := by linarith [neg_one_le_cos (m * a)]
  have hb : 0 < 2 + cos (m * b) := by linarith [neg_one_le_cos (m * b)]
  have hr : 2 + cos (m * a) = 2 + cos (m * b) := by
    refine (sq_eq_sq₀ ha.le hb.le).mp ?_
    calc (2 + cos (m * a)) ^ 2
        = ((2 + cos (m * a)) * cos (2 * a)) ^ 2 + ((2 + cos (m * a)) * sin (2 * a)) ^ 2 := by
          linear_combination -(2 + cos (m * a)) ^ 2 * cos_sq_add_sin_sq (2 * a)
      _ = ((2 + cos (m * b)) * cos (2 * b)) ^ 2 + ((2 + cos (m * b)) * sin (2 * b)) ^ 2 := by
          rw [h₀, h₁]
      _ = (2 + cos (m * b)) ^ 2 := by
          linear_combination (2 + cos (m * b)) ^ 2 * cos_sq_add_sin_sq (2 * b)
  rw [hr] at h₀ h₁
  exact ⟨exists_eq_add_two_pi (mul_left_cancel₀ hb.ne' h₀) (mul_left_cancel₀ hb.ne' h₁),
    exists_eq_add_two_pi (add_left_cancel hr) h₂⟩

/-- The torus knot `T(2,m)` with `m` odd is a smooth knot. -/
theorem isSmoothKnot_torusKnot {m : ℤ} (hm : Odd m) : IsSmoothKnot (torusKnot m) := by
  have hπ : (2 * π) ≠ 0 := two_pi_pos.ne'
  have hsm : ContDiff ℝ ∞ (fun t : ℝ => torusKnotPoint m (2 * π * t)) :=
    (contDiff_torusKnotPoint m).comp (by fun_prop)
  refine ⟨fun t => torusKnotPoint m (2 * π * t), hsm, fun t => ?_, fun t ht u hu h => ?_,
    fun t h => ?_, ?_⟩
  · have h₁ : (m : ℝ) * (2 * π * (t + 1)) = m * (2 * π * t) + m * (2 * π) := by ring
    have h₂ : 2 * (2 * π * (t + 1)) = 2 * (2 * π * t) + (2 : ℤ) * (2 * π) := by push_cast; ring
    simp only [torusKnotPoint, h₁, h₂, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  · obtain ⟨⟨k, hk⟩, l, hl⟩ := torusKnotPoint_eq h
    obtain ⟨j, rfl⟩ := hm
    refine eq_of_eq_add_int ht hu (k := l - j * k) (mul_left_cancel₀ hπ ?_)
    push_cast at hl ⊢
    linear_combination hl - j * hk
  · have h₀ := hasDerivAt_coord hsm h 0
    have h₁ := hasDerivAt_coord hsm h 1
    simp only [torusKnotPoint, PiLp.toLp_apply, Matrix.cons_val] at h₀ h₁
    have hlin : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * π)
    have hr := ((hlin.const_mul (m : ℝ)).cos).const_add 2
    have e₀ := h₀.unique (hr.mul (hlin.const_mul 2).cos)
    have e₁ := h₁.unique (hr.mul (hlin.const_mul 2).sin)
    have hpos : 0 < 2 + cos (m * (2 * π * t)) := by linarith [neg_one_le_cos (m * (2 * π * t))]
    refine (mul_pos hpos (mul_pos two_pos two_pi_pos)).ne' ?_
    linear_combination sin (2 * (2 * π * t)) * e₀ - cos (2 * (2 * π * t)) * e₁
      - (2 + cos (m * (2 * π * t))) * (2 * (2 * π)) * cos_sq_add_sin_sq (2 * (2 * π * t))
  · exact (mul_left_surjective₀ hπ).range_comp (torusKnotPoint m)

/-- The torus knot `T(2,-m)` is the mirror image of `T(2,m)` in the plane `z = 0`. -/
theorem torusKnot_neg (m : ℤ) :
    torusKnot (-m) = (fun p : E3 => !₂[p 0, p 1, -p 2]) '' torusKnot m := by
  rw [torusKnot, torusKnot, ← Set.range_comp]
  congr 1
  ext t i
  fin_cases i <;> simp [torusKnotPoint]

/-- Every set is ambient isotopic to itself. -/
theorem AmbientIsotopic.refl (A : Set E3) : AmbientIsotopic A A :=
  ⟨fun _ => Homeomorph.refl E3, continuous_snd, continuous_snd, fun _ => rfl, Set.image_id A⟩

/-- Ambient isotopy is symmetric. -/
theorem AmbientIsotopic.symm {A B : Set E3} (h : AmbientIsotopic A B) : AmbientIsotopic B A := by
  obtain ⟨F, hF, hF', h₀, rfl⟩ := h
  refine ⟨fun s => (F s).symm, hF', hF, fun x => ?_, ?_⟩
  · rw [Homeomorph.symm_apply_eq, h₀]
  · rw [← Set.image_comp]
    simp

/-- Ambient isotopy is transitive. -/
theorem AmbientIsotopic.trans {A B C : Set E3} (h : AmbientIsotopic A B)
    (h' : AmbientIsotopic B C) : AmbientIsotopic A C := by
  obtain ⟨F, hF, hF', h₀, rfl⟩ := h
  obtain ⟨G, hG, hG', h₀', rfl⟩ := h'
  refine ⟨fun s => (F s).trans (G s), hG.comp (continuous_fst.prodMk hF),
    hF'.comp (continuous_fst.prodMk hG'), fun x => ?_, ?_⟩
  · simp [h₀, h₀']
  · rw [← Set.image_comp]
    rfl

/-- The point with angle `2πt` on the unit circle in the plane `z = 0`. -/
noncomputable def circlePoint (t : ℝ) : E3 := !₂[cos (2 * π * t), sin (2 * π * t), 0]

/-- The unit circle in the plane `z = 0` is a smooth knot. -/
theorem isSmoothKnot_circle : IsSmoothKnot (Set.range circlePoint) := by
  have hsm : ContDiff ℝ ∞ circlePoint := by
    refine contDiff_euclidean.mpr fun i => ?_
    fin_cases i <;> simp [circlePoint] <;> fun_prop
  refine ⟨circlePoint, hsm, fun t => ?_, fun t ht u hu h => ?_, fun t h => ?_, rfl⟩
  · simp [circlePoint, mul_add]
  · have h₀ := congrArg (fun p : E3 => p 0) h
    have h₁ := congrArg (fun p : E3 => p 1) h
    simp only [circlePoint, PiLp.toLp_apply, Matrix.cons_val] at h₀ h₁
    obtain ⟨k, hk⟩ := exists_eq_add_two_pi h₀ h₁
    exact eq_of_eq_add_int ht hu (mul_left_cancel₀ two_pi_pos.ne' (by rw [hk, mul_add]))
  · have h₀ := hasDerivAt_coord hsm h 0
    have h₁ := hasDerivAt_coord hsm h 1
    simp only [circlePoint, PiLp.toLp_apply, Matrix.cons_val] at h₀ h₁
    have hlin : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * π)
    have e₀ := h₀.unique hlin.cos
    have e₁ := h₁.unique hlin.sin
    refine two_pi_pos.ne' ?_
    linear_combination sin (2 * π * t) * e₀ - cos (2 * π * t) * e₁
      - 2 * π * cos_sq_add_sin_sq (2 * π * t)

/-- The angle of the point of the circle at the parameter `s` of the band. -/
noncomputable def bandAngle (s : ℝ) : ℝ := π / 2 + (s - 1 / 2)

/-- A vertical strip of the unit disc, as a band attached to the unit circle. -/
noncomputable def discBand (p : ℝ × ℝ) : E3 :=
  !₂[cos (bandAngle p.1), (2 * p.2 - 1) * sin (bandAngle p.1), 0]

/-- The angles of the band lie strictly between `0` and `π`. -/
theorem bandAngle_mem {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : bandAngle s ∈ Set.Ioo 0 π := by
  have := pi_gt_three
  constructor <;> unfold bandAngle <;> linarith [hs.1, hs.2]

/-- The strip of the disc is smooth. -/
theorem contDiff_discBand : ContDiff ℝ ∞ discBand := by
  refine contDiff_euclidean.mpr fun i => ?_
  fin_cases i <;> simp [discBand, bandAngle] <;> fun_prop

/-- The strip of the disc is injective on the square. -/
theorem injOn_discBand : Set.InjOn discBand square := by
  rintro ⟨s, t⟩ ⟨hs, -⟩ ⟨s', t'⟩ ⟨hs', -⟩ h
  have h₀ := congrArg (fun p : E3 => p 0) h
  have h₁ := congrArg (fun p : E3 => p 1) h
  simp only [discBand, PiLp.toLp_apply, Matrix.cons_val] at h₀ h₁
  have hθ := injOn_cos (Set.Ioo_subset_Icc_self (bandAngle_mem hs))
    (Set.Ioo_subset_Icc_self (bandAngle_mem hs')) h₀
  obtain rfl : s = s' := by unfold bandAngle at hθ; linarith
  have h₂ := mul_right_cancel₀ (sin_pos_of_mem_Ioo (bandAngle_mem hs)).ne' h₁
  exact Prod.ext rfl (by linarith)

/-- The derivative of the strip of the disc is injective at every point of the square. -/
theorem injective_fderiv_discBand {p : ℝ × ℝ} (hp : p ∈ square) :
    Function.Injective (fderiv ℝ discBand p) := by
  have hsin := (sin_pos_of_mem_Ioo (bandAngle_mem hp.1)).ne'
  have hd (i : Fin 3) := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp p
    (contDiff_discBand.differentiable (by simp) p).hasFDerivAt
  have hθ : HasFDerivAt (fun q : ℝ × ℝ => bandAngle q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (hasFDerivAt_fst.sub_const _).const_add _
  have ht : HasFDerivAt (fun q : ℝ × ℝ => 2 * q.2 - 1)
      ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := (hasFDerivAt_snd.const_mul 2).sub_const 1
  refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
  have e₀ := DFunLike.congr_fun ((hd 0).unique hθ.cos) v
  have e₁ := DFunLike.congr_fun ((hd 1).unique (ht.mul hθ.sin)) v
  have hv₁ : v.1 = 0 := by simpa [hv, hsin] using e₀
  have hv₂ : v.2 = 0 := by simpa [hv, hv₁, hsin] using e₁
  exact Prod.ext hv₁ hv₂

/-- The strip of the disc meets the circle exactly in the two attaching edges. -/
theorem discBand_inter_circle :
    discBand '' square ∩ Set.range circlePoint = discBand '' attachingEdges := by
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩, u, hu⟩
    refine ⟨(s, t), ⟨hs, ?_⟩, rfl⟩
    have h₀ := congrArg (fun p : E3 => p 0) hu
    have h₁ := congrArg (fun p : E3 => p 1) hu
    simp only [circlePoint, discBand, PiLp.toLp_apply, Matrix.cons_val] at h₀ h₁
    have hsin := (sin_pos_of_mem_Ioo (bandAngle_mem hs)).ne'
    have h : t * (t - 1) * sin (bandAngle s) ^ 2 = 0 := by
      have h₂ := cos_sq_add_sin_sq (2 * π * u)
      rw [h₀, h₁] at h₂
      linear_combination (h₂ - cos_sq_add_sin_sq (bandAngle s)) / 4
    simpa [hsin, sub_eq_zero] using h
  · rintro _ ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
    have hmul (x : ℝ) : 2 * π * (x / (2 * π)) = x := mul_div_cancel₀ x two_pi_pos.ne'
    rcases ht with rfl | rfl
    · exact ⟨⟨(s, 0), ⟨hs, by simp⟩, rfl⟩, -bandAngle s / (2 * π), by
        simp [circlePoint, discBand, hmul]⟩
    · refine ⟨⟨(s, 1), ⟨hs, by simp⟩, rfl⟩, bandAngle s / (2 * π), ?_⟩
      norm_num [circlePoint, discBand, hmul]

/-- The strip of the disc is a band attached to the unit circle. -/
theorem isBand_discBand : IsBand (Set.range circlePoint) discBand :=
  ⟨contDiff_discBand, injOn_discBand, fun _ => injective_fderiv_discBand, discBand_inter_circle⟩

/-- There is a smooth knot with a band attached to it. -/
theorem exists_band : ∃ K b, IsSmoothKnot K ∧ IsBand K b :=
  ⟨_, _, isSmoothKnot_circle, isBand_discBand⟩

end ChiralBand
