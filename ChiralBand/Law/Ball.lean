-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Law.Moves

@[expose] public section

/-! A collar of the boundary of a round box, vertical over the inner disk. -/

noncomputable section

namespace Chiral.Box

open Topology Metric

/-- The round two-sphere. -/
abbrev Sph := ↥(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- The disk coordinate. -/
def disk (s : Sph) : ℂ := ⟨s.1 0, s.1 1⟩

/-- The height coordinate. -/
def tall (s : Sph) : ℝ := s.1 2

theorem disk_cont : Continuous disk := by
  have : disk = fun s : Sph ↦ ((s.1 0 : ℝ) : ℂ) + ((s.1 1 : ℝ) : ℂ) * Complex.I := by
    funext s; exact (Complex.mk_eq_add_mul_I _ _)
  rw [this]; fun_prop

theorem tall_cont : Continuous tall := by unfold tall; fun_prop

theorem sph_sq (s : Sph) : ‖disk s‖ ^ 2 + tall s ^ 2 = 1 := by
  have h := mem_sphere_zero_iff_norm.1 s.2
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_eq_one, Real.norm_eq_abs,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, sq_abs] at h
  rw [← Complex.normSq_eq_norm_sq, disk, Complex.normSq_mk, tall]
  linear_combination h

theorem sph_ext {s t : Sph} (a : disk s = disk t) (b : tall s = tall t) : s = t := by
  have r := congrArg Complex.re a
  have i := congrArg Complex.im a
  refine Subtype.ext ?_
  ext j; fin_cases j
  · exact r
  · exact i
  · exact b

/-- A point of the sphere with given coordinates. -/
theorem sph_make {q : ℂ} {h : ℝ} (e : ‖q‖ ^ 2 + h ^ 2 = 1) : ∃ s : Sph, disk s = q ∧ tall s = h := by
  refine ⟨⟨!₂[q.re, q.im, h], ?_⟩, by simp [disk], by simp [tall]⟩
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_eq_one]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at e
  simp only [Real.norm_eq_abs, sq_abs]
  simpa [pow_two] using e

/-- The size of a point in the box norm. -/
def size (s : Sph) : ℝ := max ‖disk s‖ |tall s|

theorem size_cont : Continuous size := disk_cont.norm.max tall_cont.abs

theorem size_pos (s : Sph) : 0 < size s := by
  by_contra h
  have a : ‖disk s‖ ≤ 0 := (le_max_left _ _).trans (not_lt.1 h)
  have b : |tall s| ≤ 0 := (le_max_right _ _).trans (not_lt.1 h)
  have := sph_sq s
  rw [le_antisymm a (norm_nonneg _), abs_nonpos_iff.1 b] at this
  norm_num at this

/-- The box point of a sphere point. -/
def bd (s : Sph) : ℂ := ((size s)⁻¹ : ℝ) * disk s

/-- Its height. -/
def ht (s : Sph) : ℝ := (size s)⁻¹ * tall s

theorem bd_cont : Continuous bd := by
  have := size_cont.inv₀ fun s ↦ (size_pos s).ne'
  exact (Complex.continuous_ofReal.comp this).mul disk_cont

theorem ht_cont : Continuous ht := (size_cont.inv₀ fun s ↦ (size_pos s).ne').mul tall_cont

theorem bd_norm (s : Sph) : ‖bd s‖ = (size s)⁻¹ * ‖disk s‖ := by
  rw [bd, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 (size_pos s)).le]

theorem ht_abs (s : Sph) : |ht s| = (size s)⁻¹ * |tall s| := by
  rw [ht, abs_mul, abs_of_pos (inv_pos.2 (size_pos s))]

theorem bd_max (s : Sph) : max ‖bd s‖ |ht s| = 1 := by
  rw [bd_norm, ht_abs, ← mul_max_of_nonneg _ _ (inv_pos.2 (size_pos s)).le]
  exact inv_mul_cancel₀ (size_pos s).ne'

theorem bd_le (s : Sph) : ‖bd s‖ ≤ 1 := (le_max_left _ _).trans (bd_max s).le
theorem ht_le (s : Sph) : |ht s| ≤ 1 := (le_max_right _ _).trans (bd_max s).le

theorem bd_inj {s t : Sph} (a : bd s = bd t) (b : ht s = ht t) : s = t := by
  have e (s : Sph) : ‖bd s‖ ^ 2 + ht s ^ 2 = (size s)⁻¹ ^ 2 := by
    have := sph_sq s
    rw [bd_norm, ht]; linear_combination (size s)⁻¹ ^ 2 * this
  have k : (size s)⁻¹ = (size t)⁻¹ := by
    rw [← sq_eq_sq₀ (inv_pos.2 (size_pos s)).le (inv_pos.2 (size_pos t)).le, ← e, ← e, a, b]
  have k0 := (inv_pos.2 (size_pos t)).ne'
  refine sph_ext ?_ ?_
  · rw [bd, bd, k] at a
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 k0) a
  · rw [ht, ht, k] at b
    exact mul_left_cancel₀ k0 b

/-- Every point of the box boundary comes from the sphere. -/
theorem bd_onto {q : ℂ} {h : ℝ} (e : max ‖q‖ |h| = 1) : ∃ s, bd s = q ∧ ht s = h := by
  let n : ℝ := √(‖q‖ ^ 2 + h ^ 2)
  have p : 0 < ‖q‖ ^ 2 + h ^ 2 := by
    rcases max_choice ‖q‖ |h| with k | k
    · rw [k] at e; rw [e]; positivity
    · rw [k] at e; rw [← sq_abs h, e]; positivity
  have n0 : 0 < n := Real.sqrt_pos.2 p
  have n2 : n ^ 2 = ‖q‖ ^ 2 + h ^ 2 := Real.sq_sqrt p.le
  obtain ⟨s, a, b⟩ := sph_make (q := ((n⁻¹ : ℝ) : ℂ) * q) (h := n⁻¹ * h) (by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 n0).le, mul_pow, mul_pow,
      ← mul_add, ← n2, inv_pow, inv_mul_cancel₀ (pow_pos n0 2).ne'])
  have k : size s = n⁻¹ := by
    rw [size, a, b, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 n0).le, abs_mul,
      abs_of_pos (inv_pos.2 n0), ← mul_max_of_nonneg _ _ (inv_pos.2 n0).le, e, mul_one]
  refine ⟨s, ?_, ?_⟩
  · rw [bd, k, a, inv_inv, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ n0.ne',
      Complex.ofReal_one, one_mul]
  · rw [ht, k, b, inv_inv, ← mul_assoc, mul_inv_cancel₀ n0.ne', one_mul]

/-- How far the disk coordinate moves. -/
def pull (r t : ℝ) : ℝ := 1 + (Real.exp t - 1) * (max (r - 1 / 2) 0 / max r (1 / 2))

theorem pull_cont : Continuous fun p : ℝ × ℝ ↦ pull p.1 p.2 := by
  unfold pull
  refine continuous_const.add (((Real.continuous_exp.comp continuous_snd).sub continuous_const).mul
    (Continuous.div (by fun_prop) (by fun_prop) fun p ↦ ?_))
  exact (lt_of_lt_of_le (by norm_num) (le_max_right _ _)).ne'

theorem pull_low {r t : ℝ} (h : r ≤ 1 / 2) : pull r t = 1 := by
  rw [pull, max_eq_right (by linarith), zero_div, mul_zero, add_zero]

theorem pull_high {r t : ℝ} (h : 1 / 2 ≤ r) : pull r t * r = 1 / 2 + Real.exp t * (r - 1 / 2) := by
  rw [pull, max_eq_left (by linarith), max_eq_left h]
  have : r ≠ 0 := by intro k; rw [k] at h; norm_num at h
  field_simp; ring

theorem pull_pos {r t : ℝ} : 0 < pull r t := by
  rcases le_total r (1 / 2) with h | h
  · rw [pull_low h]; exact one_pos
  · have := pull_high (t := t) h
    have k : 0 < pull r t * r := by
      rw [this]; have := mul_nonneg (Real.exp_pos t).le (sub_nonneg.2 h); linarith
    exact (pos_iff_pos_of_mul_pos k).2 (by linarith)

/-- The collar of the box. -/
def box (p : Sph × ℝ) : ℂ × ℝ := ((pull ‖bd p.1‖ p.2 : ℝ) * bd p.1, Real.exp p.2 * ht p.1)

theorem box_cont : Continuous box :=
  ((Complex.continuous_ofReal.comp (pull_cont.comp
    ((bd_cont.comp continuous_fst).norm.prodMk continuous_snd))).mul
      (bd_cont.comp continuous_fst)).prodMk
    ((Real.continuous_exp.comp continuous_snd).mul (ht_cont.comp continuous_fst))

theorem box_zero (s : Sph) : box (s, 0) = (bd s, ht s) := by
  simp [box, pull]

/-- The norm of the disk coordinate. -/
theorem box_fst (s : Sph) (t : ℝ) : ‖(box (s, t)).1‖ = pull ‖bd s‖ t * ‖bd s‖ := by
  rw [box, norm_mul, Complex.norm_real, Real.norm_of_nonneg pull_pos.le]

theorem box_snd (s : Sph) (t : ℝ) : |(box (s, t)).2| = Real.exp t * |ht s| := by
  rw [box, abs_mul, abs_of_pos (Real.exp_pos t)]

/-- The level of a point of the collar. -/
theorem box_level (s : Sph) (t : ℝ) :
    max |(box (s, t)).2| (2 * ‖(box (s, t)).1‖ - 1) = Real.exp t := by
  have e := Real.exp_pos t
  have a := bd_le s
  have b := ht_le s
  rw [box_fst, box_snd]
  refine le_antisymm (max_le (mul_le_of_le_one_right e.le b) ?_) ?_
  · rcases le_total ‖bd s‖ (1 / 2) with h | h
    · rw [pull_low h]; linarith
    · rw [pull_high h]; nlinarith
  · rcases max_choice ‖bd s‖ |ht s| with k | k
    · rw [bd_max] at k
      refine le_max_of_le_right ?_
      rw [← k, pull_high (by norm_num)]; linarith
    · rw [bd_max] at k
      refine le_max_of_le_left ?_
      rw [← k, mul_one]

theorem box_inj : Function.Injective box := by
  rintro ⟨s, t⟩ ⟨s', t'⟩ e
  have l := box_level s t
  rw [e, box_level] at l
  obtain rfl : t' = t := Real.exp_injective l
  have h2 : ht s = ht s' := mul_left_cancel₀ (Real.exp_pos t').ne' (Prod.mk.inj e).2
  have h1 : pull ‖bd s‖ t' * ‖bd s‖ = pull ‖bd s'‖ t' * ‖bd s'‖ := by
    rw [← box_fst, ← box_fst, e]
  have p := Real.exp_pos t'
  have n : ‖bd s‖ = ‖bd s'‖ := by
    rcases le_total ‖bd s‖ (1 / 2) with a | a <;> rcases le_total ‖bd s'‖ (1 / 2) with b | b
    · rw [pull_low a, pull_low b] at h1; linarith
    · rw [pull_low a, pull_high b] at h1
      have := mul_nonneg p.le (sub_nonneg.2 b)
      have c : Real.exp t' * (‖bd s'‖ - 1 / 2) = 0 := by linarith
      rcases mul_eq_zero.1 c with c | c
      · exact absurd c p.ne'
      · linarith
    · rw [pull_high a, pull_low b] at h1
      have := mul_nonneg p.le (sub_nonneg.2 a)
      have c : Real.exp t' * (‖bd s‖ - 1 / 2) = 0 := by linarith
      rcases mul_eq_zero.1 c with c | c
      · exact absurd c p.ne'
      · linarith
    · rw [pull_high a, pull_high b] at h1
      have := mul_left_cancel₀ p.ne' (add_left_cancel h1)
      linarith
  have e1 : ((pull ‖bd s‖ t' : ℝ) : ℂ) * bd s = (pull ‖bd s'‖ t' : ℝ) * bd s' := (Prod.mk.inj e).1
  rw [n] at e1
  exact congrArg (·, t') (bd_inj (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 pull_pos.ne') e1) h2)

theorem box_neg (s : Sph) {t : ℝ} (h : t < 0) : ‖(box (s, t)).1‖ < 1 ∧ |(box (s, t)).2| < 1 := by
  have l := box_level s t
  have e : Real.exp t < 1 := Real.exp_lt_one_iff.2 h
  exact ⟨by linarith [le_max_right |(box (s, t)).2| (2 * ‖(box (s, t)).1‖ - 1)],
    by linarith [le_max_left |(box (s, t)).2| (2 * ‖(box (s, t)).1‖ - 1)]⟩

theorem box_pos (s : Sph) {t : ℝ} (h : 0 < t) :
    ¬ (‖(box (s, t)).1‖ ≤ 1 ∧ |(box (s, t)).2| ≤ 1) := by
  rintro ⟨a, b⟩
  have l := box_level s t
  have e : 1 < Real.exp t := Real.one_lt_exp_iff.2 h
  have := max_le b (show 2 * ‖(box (s, t)).1‖ - 1 ≤ 1 by linarith)
  linarith

/-- Over the inner disk the collar is vertical. -/
theorem box_pole {q : ℂ} (hq : ‖q‖ < 1 / 2) {e : ℝ} (he : |e| = 1) :
    ∃ s, ∀ t, box (s, t) = (q, Real.exp t * e) := by
  obtain ⟨s, a, b⟩ := bd_onto (q := q) (h := e) (by rw [he]; exact max_eq_right (by linarith))
  refine ⟨s, fun t ↦ ?_⟩
  rw [box, a, b, pull_low hq.le, Complex.ofReal_one, one_mul]

end Chiral.Box
