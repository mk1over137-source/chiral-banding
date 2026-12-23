-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Law.Rules

@[expose] public section

/-! A triple cover is trivial where the cube of an equivariant function avoids the cut. -/

noncomputable section

namespace Chiral.Carrier

open Topology

variable {N M : Type} [TopologicalSpace N] [TopologicalSpace M]

theorem cube_root (z : ℂ) : (z ^ (3⁻¹ : ℂ)) ^ 3 = z := by
  have := Complex.cpow_nat_inv_pow z (n := 3) (by decide)
  rwa [show ((3 : ℕ) : ℂ)⁻¹ = 3⁻¹ by norm_num] at this

theorem slit_sheets {π : C(N, M)} (lh : IsLocalHomeomorph π) (sur : Function.Surjective π)
    {ω : ℂ} (h : IsPrimitiveRoot ω 3) {σ : N → N} (foot : ∀ x, π (σ x) = π x)
    (all : ∀ x y, π x = π y → x = y ∨ x = σ y ∨ x = σ (σ y))
    (t : C(N, ℂ)) (e : ∀ x, t (σ x) = ω * t x)
    {U : Set M} (hU : ∀ x, π x ∈ U → t x ^ 3 ∈ Complex.slitPlane) : Sheets π U := by
  classical
  have w0 : ω ≠ 0 := h.ne_zero (by decide)
  have w3 : ω ^ 3 = 1 := h.pow_eq_one
  have cube {x y : N} (k : π x = π y) : t x ^ 3 = t y ^ 3 := by
    rcases all x y k with rfl | rfl | rfl
    · rfl
    · rw [e, mul_pow, w3, one_mul]
    · rw [e, e, mul_pow, mul_pow, w3, one_mul, one_mul]
  let g (x : N) : ℂ := (t x ^ 3) ^ (3⁻¹ : ℂ)
  have g3 (x : N) : g x ^ 3 = t x ^ 3 := by
    exact cube_root _
  have gne {x : N} (hx : π x ∈ U) : g x ≠ 0 := by
    intro z
    have := g3 x
    rw [z, zero_pow (by decide)] at this
    exact Complex.slitPlane_ne_zero (hU x hx) this.symm
  have gπ {x y : N} (k : π x = π y) : g x = g y := by simp only [g, cube k]
  let S (r : Fin 3) : Set N := {x | π x ∈ U ∧ t x = ω ^ (r : ℕ) * g x}
  have q3 {x : N} (hx : π x ∈ U) : (t x / g x) ^ 3 = 1 := by
    rw [div_pow, g3, div_self (Complex.slitPlane_ne_zero (hU x hx))]
  have mem {x : N} (hx : π x ∈ U) : ∃ r, x ∈ S r := by
    obtain ⟨k, hk, ek⟩ := h.eq_pow_of_pow_eq_one (q3 hx)
    exact ⟨⟨k, hk⟩, hx, by change t x = ω ^ k * _; rw [ek, div_mul_cancel₀ _ (gne hx)]⟩
  have uni {x y : N} {r : Fin 3} (hx : x ∈ S r) (hy : y ∈ S r) (k : π x = π y) : x = y := by
    have a : t x = t y := by rw [hx.2, hy.2, gπ k]
    have t0 : t y ≠ 0 := by rw [hy.2]; exact mul_ne_zero (pow_ne_zero _ w0) (gne hy.1)
    have w1 : ω ≠ 1 := h.ne_one (by decide)
    have w2 : ω ^ 2 ≠ 1 := h.pow_ne_one_of_pos_of_lt (by decide) (by decide)
    rcases all x y k with rfl | rfl | rfl
    · rfl
    · rw [e] at a
      exact absurd (mul_right_cancel₀ t0 (a.trans (one_mul _).symm)) w1
    · rw [e, e, ← mul_assoc, ← pow_two] at a
      exact absurd (mul_right_cancel₀ t0 (a.trans (one_mul _).symm)) w2
  have ex (r : Fin 3) {y : M} (hy : y ∈ U) : ∃ x, x ∈ S r ∧ π x = y := by
    obtain ⟨x, rfl⟩ := sur y
    have go (x : N) (hx : π x ∈ U) (j : Fin 3) (hj : x ∈ S j) :
        ∃ z, z ∈ S (j + 1) ∧ π z = π x := by
      refine ⟨σ x, ⟨(foot x).symm ▸ hx, ?_⟩, foot x⟩
      rw [e, hj.2, gπ (foot x), ← mul_assoc]
      congr 1
      fin_cases j
      · simp
      · change ω * ω ^ 1 = ω ^ 2; ring
      · change ω * ω ^ 2 = ω ^ 0; rw [pow_zero, ← w3]; ring
    obtain ⟨j, hj⟩ := mem hy
    obtain ⟨z, hz, ez⟩ := go x hy j hj
    obtain ⟨z', hz', ez'⟩ := go z hz.1 _ hz
    have : r = j ∨ r = j + 1 ∨ r = j + 1 + 1 := by omega
    rcases this with rfl | rfl | rfl
    · exact ⟨x, hj, rfl⟩
    · exact ⟨z, hz, ez⟩
    · exact ⟨z', hz', ez'.trans ez⟩
  let s (r : Fin 3) (y : M) : N := if hy : y ∈ U then (ex r hy).choose else (sur y).choose
  have sm (r : Fin 3) {y : M} (hy : y ∈ U) : s r y ∈ S r ∧ π (s r y) = y := by
    simp only [s, dite_eq_left hy]
    exact (ex r hy).choose_spec
  refine ⟨s, fun r y hy ↦ ?_, fun r y hy ↦ (sm r hy).2, fun r j y hy k ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨φ, hφ, eφ⟩ := lh (s r y)
    have ty : y ∈ φ.target := by
      have := φ.map_source hφ
      rwa [← eφ, (sm r hy).2] at this
    have sy : φ.symm y = s r y := by
      have := φ.left_inv hφ
      rwa [← eφ, (sm r hy).2] at this
    have πs {z : M} (hz : z ∈ φ.target) : π (φ.symm z) = z := by rw [eφ]; exact φ.right_inv hz
    have cφ : ContinuousAt φ.symm y := φ.continuousAt_symm ty
    have cq : ContinuousAt (fun z ↦ t (φ.symm z) / g (φ.symm z)) y := by
      have ct : ContinuousAt (fun z ↦ t (φ.symm z)) y := t.continuous.continuousAt.comp cφ
      have sl : t (φ.symm y) ^ 3 ∈ Complex.slitPlane := hU _ (by rw [πs ty]; exact hy)
      refine ct.div ((ct.pow 3).cpow continuousAt_const sl) (gne ?_)
      rw [πs ty]; exact hy
    have fin : {z : ℂ | z ^ 3 = 1 ∧ z ≠ ω ^ (r : ℕ)}.Finite := by
      refine (Set.finite_range fun j : Fin 3 ↦ ω ^ (j : ℕ)).subset fun z hz ↦ ?_
      obtain ⟨j, hj, ej⟩ := h.eq_pow_of_pow_eq_one hz.1
      exact ⟨⟨j, hj⟩, ej⟩
    have q0 : t (φ.symm y) / g (φ.symm y) = ω ^ (r : ℕ) := by
      rw [sy, (sm r hy).1.2, mul_div_cancel_right₀ _ (gne (sm r hy).1.1)]
    have nb : ∀ᶠ z in 𝓝 y, t (φ.symm z) / g (φ.symm z) ∈ {z : ℂ | z ^ 3 = 1 ∧ z ≠ ω ^ (r : ℕ)}ᶜ :=
      cq (fin.isClosed.isOpen_compl.mem_nhds fun k ↦ k.2 q0)
    refine ContinuousAt.continuousWithinAt cφ |>.congr_of_eventuallyEq ?_ sy.symm
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds nb,
      mem_nhdsWithin_of_mem_nhds (φ.open_target.mem_nhds ty)] with z hz nz tz
    refine uni (sm r hz).1 (r := r) ⟨by rw [πs tz]; exact hz, ?_⟩ ((sm r hz).2.trans (πs tz).symm)
    have uz : π (φ.symm z) ∈ U := by rw [πs tz]; exact hz
    have : t (φ.symm z) / g (φ.symm z) = ω ^ (r : ℕ) := by
      by_contra ne
      exact nz ⟨q3 uz, ne⟩
    rw [← this, div_mul_cancel₀ _ (gne uz)]
  · have a := (sm r hy).1.2
    rw [k, (sm j hy).1.2] at a
    have b := mul_right_cancel₀ (gne (sm j hy).1.1) a
    exact (Fin.ext (h.pow_inj j.2 r.2 b)).symm
  · obtain ⟨r, hr⟩ := mem hx
    exact ⟨r, uni (sm r hx).1 hr (sm r hx).2⟩

end Chiral.Carrier
