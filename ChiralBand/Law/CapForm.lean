-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import Mathlib

@[expose] public section

/-! The two sections on the cap, in affine coordinates.

`low ω p = p₁ + ω² p̄₂ + (ω/2) p̄₁ p₂`. The sections are `low ω` and `low ω²` for
a primitive cube root `ω`. Away from the origin they have only the common zeros
`(2u, 2ū)` with `u³ = 1` (`twin_iff`), these are nondegenerate (`twin_inj`), and
at every other zero of `low ω` its derivative is onto (`low_onto`). -/

noncomputable section

namespace Chiral.CapForm

open ComplexConjugate

/-- The plane of affine coordinates. -/
abbrev Pl : Type := ℂ × ℂ

def low (ω : ℂ) (p : Pl) : ℂ := p.1 + ω ^ 2 * conj p.2 + ω / 2 * (conj p.1 * p.2)

/-- The derivative of `low`. -/
def dlow (ω : ℂ) (p : Pl) : Pl →L[ℝ] ℂ :=
  ContinuousLinearMap.fst ℝ ℂ ℂ +
    ω ^ 2 • (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) +
    (ω / 2) • (conj p.1 • ContinuousLinearMap.snd ℝ ℂ ℂ +
      p.2 • (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)))

theorem dlow_apply (ω : ℂ) (p d : Pl) :
    dlow ω p d = d.1 + ω ^ 2 * conj d.2 + ω / 2 * (conj p.1 * d.2 + p.2 * conj d.1) := by
  simp [dlow]
  ring

theorem low_deriv (ω : ℂ) (p : Pl) : HasFDerivAt (low ω) (dlow ω p) p := by
  have a : HasFDerivAt (fun q : Pl ↦ q.1) (ContinuousLinearMap.fst ℝ ℂ ℂ) p := hasFDerivAt_fst
  have b : HasFDerivAt (fun q : Pl ↦ q.2) (ContinuousLinearMap.snd ℝ ℂ ℂ) p := hasFDerivAt_snd
  have a' := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp p a
  have b' := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp p b
  exact (a.add (b'.const_mul (ω ^ 2))).add ((a'.mul b).const_mul (ω / 2))

theorem low_smooth (ω : ℂ) : ContDiff ℝ ⊤ (low ω) := by
  have c : ContDiff ℝ ⊤ (conj : ℂ → ℂ) := Complex.conjCLE.contDiff
  unfold low
  fun_prop

variable {ω : ℂ}

theorem sum_root (h : IsPrimitiveRoot ω 3) : ω ^ 2 + ω + 1 = 0 := by
  have := h.geom_sum_eq_zero (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one] at this
  linear_combination this

theorem conj_root (h : IsPrimitiveRoot ω 3) : conj ω = ω ^ 2 := by
  have n : ‖ω‖ = 1 := h.norm'_eq_one (by norm_num)
  have e : conj ω * ω = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, n]
    norm_num
  have c : ω ^ 3 = 1 := h.pow_eq_one
  linear_combination ω ^ 2 * e - conj ω * c

/-- A real linear map `s ↦ s + m s̄` with `|m| ≠ 1` is onto. -/
theorem solve {m : ℂ} (hm : ‖m‖ ≠ 1) (c : ℂ) : ∃ s : ℂ, s + m * conj s = c := by
  have k : (1 : ℂ) - m * conj m ≠ 0 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    intro e
    have e : (1 : ℝ) - ‖m‖ ^ 2 = 0 := by exact_mod_cast e
    exact hm ((pow_eq_one_iff_of_nonneg (norm_nonneg m) two_ne_zero).1 (by linarith))
  refine ⟨(c - m * conj c) / (1 - m * conj m), ?_⟩
  have k' : (1 : ℂ) - conj m * m ≠ 0 := by rwa [mul_comm]
  simp only [map_div₀, map_sub, map_mul, map_one, Complex.conj_conj]
  rw [mul_comm (conj m) m]
  field_simp
  ring

/-- The common zeros. -/
theorem twin_iff (h : IsPrimitiveRoot ω 3) {p : Pl} (a : low ω p = 0) (b : low (ω ^ 2) p = 0) :
    p.2 = conj p.1 ∧ conj p.1 ^ 2 = 2 * p.1 := by
  have r := sum_root h
  have c : ω ^ 3 = 1 := h.pow_eq_one
  unfold low at a b
  have nz : ω - ω ^ 2 ≠ 0 := fun e ↦ by
    have : ω * (1 - ω) = 0 := by linear_combination e
    rcases mul_eq_zero.1 this with k | k
    · exact h.ne_zero (by norm_num) k
    · exact h.ne_one (by norm_num) (by linear_combination -k)
  have e₁ : conj p.2 = conj p.1 * p.2 / 2 := by
    apply mul_left_cancel₀ nz
    linear_combination b - a - ω * conj p.2 * c
  have e₂ : p.1 = conj p.2 := by linear_combination a + ω * e₁ - conj p.2 * r
  have e₃ : p.2 = conj p.1 := by rw [e₂, Complex.conj_conj]
  refine ⟨e₃, ?_⟩
  rw [← e₂, e₃] at e₁
  linear_combination -2 * e₁

theorem twin_inj (h : IsPrimitiveRoot ω 3) {p : Pl} (hp : p ≠ 0) (a : low ω p = 0)
    (b : low (ω ^ 2) p = 0) {d : Pl} (k : dlow ω p d = 0) (l : dlow (ω ^ 2) p d = 0) : d = 0 := by
  obtain ⟨e, f⟩ := twin_iff h a b
  have r := sum_root h
  have c : ω ^ 3 = 1 := h.pow_eq_one
  have nz : ω - ω ^ 2 ≠ 0 := fun e ↦ by
    have : ω * (1 - ω) = 0 := by linear_combination e
    rcases mul_eq_zero.1 this with k | k
    · exact h.ne_zero (by norm_num) k
    · exact h.ne_one (by norm_num) (by linear_combination -k)
  rw [dlow_apply] at k l
  rw [e] at k l
  have e₁ : conj d.2 = (conj p.1 * d.2 + conj p.1 * conj d.1) / 2 := by
    apply mul_left_cancel₀ nz
    linear_combination l - k - ω * conj d.2 * c
  have e₂ : d.1 = conj d.2 := by linear_combination k + ω * e₁ - conj d.2 * r
  have e₃ : d.2 = conj d.1 := by rw [e₂, Complex.conj_conj]
  have e₄ : d.1 = conj p.1 * conj d.1 := by
    rw [← e₂, e₃] at e₁
    linear_combination e₁
  have p1 : p.1 ≠ 0 := fun z ↦ hp (Prod.ext z (by rw [e, z]; exact map_zero _))
  have n : ‖p.1‖ = 2 := by
    have := congrArg norm f
    rw [norm_pow, Complex.norm_conj, norm_mul, Complex.norm_ofNat, sq] at this
    exact mul_right_cancel₀ (norm_ne_zero_iff.2 p1) this
  have z : d.1 = 0 := by
    have := congrArg norm e₄
    rw [norm_mul, Complex.norm_conj, Complex.norm_conj, n] at this
    exact norm_eq_zero.1 (by linarith)
  exact Prod.ext z (by rw [e₃, z]; exact map_zero _)

theorem low_onto (h : IsPrimitiveRoot ω 3) {p : Pl} (a : low ω p = 0) (b : low (ω ^ 2) p ≠ 0) :
    Function.Surjective (dlow ω p) := by
  intro c
  have r := sum_root h
  have w : ω ^ 3 = 1 := h.pow_eq_one
  have cw := conj_root h
  have nw : ‖ω‖ = 1 := h.norm'_eq_one (by norm_num)
  by_cases h₂ : ‖p.2‖ = 2
  swap
  · obtain ⟨s, hs⟩ := solve (m := ω / 2 * p.2) (by
      rw [norm_mul, norm_div, nw, Complex.norm_ofNat]
      intro e
      exact h₂ (by linarith)) c
    refine ⟨(s, 0), ?_⟩
    rw [dlow_apply]
    simp only [map_zero]
    linear_combination hs
  by_cases h₁ : ‖p.1‖ = 2
  swap
  · obtain ⟨s, hs⟩ := solve (m := conj p.1 / 2) (by
      rw [norm_div, Complex.norm_conj, Complex.norm_ofNat]
      intro e
      exact h₁ (by linarith)) c
    refine ⟨(0, conj (ω * s)), ?_⟩
    rw [dlow_apply]
    simp only [map_zero, Complex.conj_conj, map_mul, map_pow, cw]
    linear_combination hs + (s * (ω ^ 3 + 1) + conj p.1 / 2 * conj s) * w
  have n₁ : p.1 * conj p.1 = 4 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h₁]
    norm_num
  have n₂ : p.2 * conj p.2 = 4 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h₂]
    norm_num
  have p1 : p.1 ≠ 0 := fun z ↦ by simp [z] at h₁
  have a' := a
  unfold low at a b
  have ca : conj p.1 + ω * p.2 + ω ^ 2 / 2 * (p.1 * conj p.2) = 0 := by
    have := congrArg conj a
    simp only [map_add, map_mul, map_pow, map_div₀, cw, Complex.conj_conj, map_zero,
      Complex.conj_ofNat] at this
    linear_combination this - ω * p.2 * w
  -- The quotient of two of the three terms is a primitive cube root.
  have q : (ω ^ 2 * conj p.2 - ω * p.1) * (ω ^ 2 * conj p.2 - ω ^ 2 * p.1) = 0 := by
    have e : ω * p.1 * p.2 + ω ^ 2 * conj p.2 * conj p.1 = -4 := by
      linear_combination (conj p.1 + ω * p.2) * a - ω / 2 * (conj p.1 * p.2) * ca - n₁ +
        ω ^ 3 / 4 * (p.2 * conj p.2) * n₁
    linear_combination (p.1 * (ω ^ 2 * conj p.2) / 4) * e - ω ^ 3 * p.1 ^ 2 / 4 * n₂ -
      (ω ^ 2 * conj p.2) ^ 2 / 4 * n₁ - p.1 * (ω ^ 2 * conj p.2) * r
  have key : conj p.2 = ω ^ 2 * p.1 := by
    rcases mul_eq_zero.1 q with k | k
    · linear_combination ω * k - conj p.2 * w
    · exfalso
      have B : conj p.2 = p.1 := by linear_combination ω * k - (conj p.2 - p.1) * w
      have C : conj p.1 * p.2 / 2 = p.1 := by
        have : ω * (conj p.1 * p.2 / 2 - p.1) = 0 := by linear_combination a - ω ^ 2 * B - p.1 * r
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (h.ne_zero (by norm_num)))
      apply b
      linear_combination ω ^ 2 * C + ω ^ 4 * B + p.1 * r + ω * p.1 * w
  have e₂ : p.2 = ω * conj p.1 := by
    have := congrArg conj key
    rw [Complex.conj_conj, map_mul, map_pow, cw] at this
    linear_combination this + ω * conj p.1 * w
  have e₃ : conj p.1 ^ 2 = 2 * p.1 := by
    rw [key, e₂] at a
    have : ω ^ 2 * (conj p.1 ^ 2 - 2 * p.1) = 0 := by
      linear_combination 2 * a - 2 * ω * p.1 * w - 2 * p.1 * r
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left
      (pow_ne_zero 2 (h.ne_zero (by norm_num))))
  obtain ⟨u, hu⟩ : ∃ u, p.1 = 2 * u := ⟨p.1 / 2, by ring⟩
  have cu : conj p.1 = 2 * conj u := by rw [hu, map_mul, Complex.conj_ofNat]
  have uu : u * conj u = 1 := by
    rw [hu, map_mul, Complex.conj_ofNat] at n₁
    linear_combination n₁ / 4
  have u0 : u ≠ 0 := left_ne_zero_of_mul_eq_one uu
  have w1 : ω - 1 ≠ 0 := sub_ne_zero.2 (h.ne_one (by norm_num))
  let s := (conj c - u * c) / ((ω - 1) * u)
  have hs : s * ((ω - 1) * u) = conj c - u * c := div_mul_cancel₀ _ (mul_ne_zero w1 u0)
  have cs : conj s * ((ω ^ 2 - 1) * conj u) = c - conj u * conj c := by
    have := congrArg conj hs
    simpa only [map_mul, map_sub, map_one, cw, Complex.conj_conj] using this
  have t₁ : ω ^ 2 * conj u * conj s = s := by
    apply mul_right_cancel₀ (mul_ne_zero w1 u0)
    rw [hs]
    linear_combination -u * cs + (conj s * (ω ^ 3 - ω ^ 2) + conj s * (ω ^ 2 - 1) + conj c) * uu +
      conj s * w
  have t₂ : conj u * (conj c - conj s) = c - s := by
    linear_combination -conj u * hs + ((ω - 1) * s + c) * uu - ω * t₁ + conj u * conj s * w
  refine ⟨(s / 2, ω ^ 2 * u * (c - s) / 2), ?_⟩
  rw [dlow_apply, cu, e₂, cu]
  simp only [map_div₀, map_mul, map_pow, map_sub, cw, Complex.conj_ofNat]
  linear_combination ω ^ 6 / 2 * t₂ + t₁ / 2 + ω ^ 3 * (c - s) / 2 * uu +
    (c - s) / 2 * (ω ^ 3 + 2) * w

end Chiral.CapForm
