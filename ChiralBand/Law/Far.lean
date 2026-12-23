-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Law.Big

@[expose] public section

/-! The second kind of coincidence in the chart: two sheets of the plane. -/

noncomputable section

namespace Chiral.Generic

open Topology LensTower FreePlug DoubleCyl CapForm GlueCover
open scoped unitInterval ComplexConjugate

/-- The change of the affine chart of the plane. -/
def shift₁ (c : Pl) : Pl := (2 * c.2 / c.1, 4 / c.1)
def shift₂ (c : Pl) : Pl := (4 / c.2, 2 * c.1 / c.2)

theorem scale_nonneg (c : Pl) : 0 ≤ scale c := (scale_pos c).le

theorem scale_of {c : Pl} {s : ℝ} (hs : 0 ≤ s) (h : s ^ 2 * (4 + quad c) = 5) : scale c = s := by
  refine (pow_left_inj₀ (scale_nonneg c) hs two_ne_zero).1 ?_
  have q := quad_nonneg c
  have n : 4 + quad c ≠ 0 := by positivity
  apply mul_right_cancel₀ n
  rw [scale_sq, h]

theorem three {P : Fin 3 → Prop} (i : Fin 3) (a0 : P i) (a1 : P (i + 1)) (a2 : P (i + 2)) (j : Fin 3) :
    P j := by
  fin_cases i <;> fin_cases j <;> assumption

theorem vec_zero (i : Fin 3) (c : Pl) : vec i c i = (scale c : ℂ) * 2 := by
  change _ * ![2, c.1, c.2] (i - i) = _
  rw [sub_self]; rfl

theorem vec_fst (i : Fin 3) (c : Pl) : vec i c (i + 1) = (scale c : ℂ) * c.1 := by
  change _ * ![2, c.1, c.2] (i + 1 - i) = _
  rw [add_sub_cancel_left]; rfl

theorem vec_snd (i : Fin 3) (c : Pl) : vec i c (i + 2) = (scale c : ℂ) * c.2 := by
  change _ * ![2, c.1, c.2] (i + 2 - i) = _
  rw [add_sub_cancel_left]; rfl

theorem add_two (i : Fin 3) : i + 1 + 1 = i + 2 := by fin_cases i <;> rfl
theorem add_three (i : Fin 3) : i + 1 + 2 = i := by fin_cases i <;> rfl
theorem add_three' (i : Fin 3) : i + 2 + 1 = i := by fin_cases i <;> rfl
theorem add_four (i : Fin 3) : i + 2 + 2 = i + 1 := by fin_cases i <;> rfl

theorem vec_shift₁ (i : Fin 3) {c : Pl} (h : c.1 ≠ 0) (j : Fin 3) :
    vec (i + 1) (shift₁ c) j = ((‖c.1‖ : ℂ) / c.1) * vec i c j := by
  have n0 := norm_pos_iff.2 h
  have nc : (‖c.1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 n0.ne'
  have s : scale (shift₁ c) = scale c * ‖c.1‖ / 2 := by
    refine scale_of (by have := scale_nonneg c; positivity) ?_
    have := scale_sq c
    rw [quad_eq] at this ⊢
    simp only [shift₁, norm_div, norm_mul, Complex.norm_ofNat]
    field_simp
    linear_combination 4 * this
  refine three (P := fun j ↦ vec (i + 1) (shift₁ c) j = ((‖c.1‖ : ℂ) / c.1) * vec i c j) i ?_ ?_ ?_ j
  · have := vec_snd (i + 1) (shift₁ c)
    rw [add_three] at this
    rw [this, vec_zero, s, shift₁]
    push_cast
    field_simp
    ring
  · rw [vec_zero, vec_fst, s]
    push_cast
    field_simp
  · have := vec_fst (i + 1) (shift₁ c)
    rw [add_two] at this
    rw [this, vec_snd, s, shift₁]
    push_cast
    field_simp

theorem vec_shift₂ (i : Fin 3) {c : Pl} (h : c.2 ≠ 0) (j : Fin 3) :
    vec (i + 2) (shift₂ c) j = ((‖c.2‖ : ℂ) / c.2) * vec i c j := by
  have n0 := norm_pos_iff.2 h
  have nc : (‖c.2‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 n0.ne'
  have s : scale (shift₂ c) = scale c * ‖c.2‖ / 2 := by
    refine scale_of (by have := scale_nonneg c; positivity) ?_
    have := scale_sq c
    rw [quad_eq] at this ⊢
    simp only [shift₂, norm_div, norm_mul, Complex.norm_ofNat]
    field_simp
    linear_combination 4 * this
  refine three (P := fun j ↦ vec (i + 2) (shift₂ c) j = ((‖c.2‖ : ℂ) / c.2) * vec i c j) i ?_ ?_ ?_ j
  · have := vec_fst (i + 2) (shift₂ c)
    rw [add_three'] at this
    rw [this, vec_zero, s, shift₂]
    push_cast
    field_simp
    ring
  · have := vec_snd (i + 2) (shift₂ c)
    rw [add_four] at this
    rw [this, vec_fst, s, shift₂]
    push_cast
    field_simp
  · rw [vec_zero, vec_snd, s]
    push_cast
    field_simp

/-- The coordinates are determined by the line. -/
theorem vec_line {i : Fin 3} {c d : Pl} {u : ℂ} (hu : ‖u‖ = 1) (h : ∀ j, vec i c j = u * vec i d j) :
    c = d := by
  have a0 := h i
  have a1 := h (i + 1)
  have a2 := h (i + 2)
  rw [vec_zero, vec_zero] at a0
  rw [vec_fst, vec_fst] at a1
  rw [vec_snd, vec_snd] at a2
  have sp := scale_pos c
  have sr := scale_pos d
  have n := congrArg norm a0
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos sp, abs_of_pos sr,
    hu, one_mul, Complex.norm_ofNat] at n
  have n' : scale c = scale d := by linarith
  have sc : (scale d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 sr.ne'
  rw [n'] at a0 a1 a2
  have u1 : u = 1 := by
    refine mul_right_cancel₀ (mul_ne_zero sc two_ne_zero) ?_
    rw [← a0, one_mul]
  rw [u1, one_mul] at a1 a2
  exact Prod.ext (mul_left_cancel₀ sc a1) (mul_left_cancel₀ sc a2)

/-- The relation between two sheets of the plane. -/
def Far (p r : Pl) : Prop := 1 ≤ clock p ∧ 1 ≤ clock r ∧ sheet p ≠ sheet r ∧
  ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ j, vec (sheet r) (cub r) j = u * vec (sheet p) (cub p) j

theorem vec_small {p : Pl} (hp : p ∈ Dom) {i j : Fin 3} (h : j ≠ i) : ‖vec i (cub p) j‖ < 2 := by
  have s := scale_sq (cub p)
  have p0 := scale_pos (cub p)
  rw [quad_cub] at s
  have n (x : ℂ) (hx : 5 * ‖x‖ ^ 2 < 4 * (4 + clock p)) : ‖(scale (cub p) : ℂ) * x‖ < 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos p0]
    refine abs_lt_of_sq_lt_sq' ?_ (by norm_num) |>.2
    rw [mul_pow]
    have := mul_lt_mul_of_pos_left hx (pow_pos p0 2)
    nlinarith
  revert h
  refine three (P := fun j ↦ j ≠ i → ‖vec i (cub p) j‖ < 2) i (fun h ↦ absurd rfl h) (fun _ ↦ ?_)
    (fun _ ↦ ?_) j
  · rw [vec_fst]; exact n _ hp.2.2.1
  · rw [vec_snd]; exact n _ hp.2.2.2

theorem one_lt_of_vec {i j : Fin 3} {c : Pl} {p : Pl} {u : ℂ} (hp : p ∈ Dom) (hu : ‖u‖ = 1)
    (h : j ≠ i) (e : vec i (cub p) j = u * vec j c j) : 1 < quad c := by
  have a := vec_small hp h
  rw [e, norm_mul, hu, one_mul, vec_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (scale_pos c), Complex.norm_ofNat] at a
  have s := scale_sq c
  have b := scale_pos c
  have q := quad_nonneg c
  by_contra k
  have : scale c ^ 2 < 1 := by nlinarith
  nlinarith

theorem Far.one_lt {p r : Pl} (hp : p ∈ Dom) (hr : r ∈ Dom) (h : Far p r) :
    1 < clock p ∧ 1 < clock r := by
  obtain ⟨-, -, s, u, hu, e⟩ := h
  have u0 : u ≠ 0 := by rintro rfl; simp at hu
  constructor
  · rw [← quad_cub]
    exact one_lt_of_vec hr hu s (e (sheet p))
  · rw [← quad_cub]
    refine one_lt_of_vec (u := u⁻¹) hp (by rw [norm_inv, hu, inv_one]) s.symm ?_
    rw [e, inv_mul_cancel_left₀ u0]

theorem Far.cub {p r : Pl} (hp : p ∈ Dom) (h : Far p r) :
    ∃ T : Pl → Pl, Chiral.Generic.cub r = T (Chiral.Generic.cub p) ∧ ContDiffAt ℝ 1 T (Chiral.Generic.cub p) ∧
      ∀ᶠ c in 𝓝 (Chiral.Generic.cub p), ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ j, vec (sheet r) (T c) j = u * vec (sheet p) c j := by
  obtain ⟨k, -, s, u, hu, e⟩ := h
  have d := Complex.slitPlane_ne_zero (slit_of hp (by linarith))
  have c1 : (Chiral.Generic.cub p).1 ≠ 0 := left_ne_zero_of_mul d
  have c2 : (Chiral.Generic.cub p).2 ≠ 0 := right_ne_zero_of_mul d
  have nu {z : ℂ} (hz : z ≠ 0) : ‖(‖z‖ : ℂ) / z‖ = 1 := by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hz)]
  have fin {T : Pl → Pl} {v : ℂ} (hv : ‖v‖ = 1)
      (hT : ∀ j, vec (sheet r) (T (Chiral.Generic.cub p)) j = v * vec (sheet p) (Chiral.Generic.cub p) j) :
      Chiral.Generic.cub r = T (Chiral.Generic.cub p) := by
    have v0 : v ≠ 0 := by rintro rfl; simp at hv
    refine vec_line (i := sheet r) (u := u * v⁻¹) (by rw [norm_mul, norm_inv, hu, hv]; norm_num) fun j ↦ ?_
    rw [e, hT, mul_assoc, inv_mul_cancel_left₀ v0]
  revert s
  refine three (P := fun j ↦ sheet p ≠ j → sheet r = j → _) (sheet p) (fun h ↦ absurd rfl h) (fun _ q ↦ ?_)
    (fun _ q ↦ ?_) (sheet r) |> fun f h ↦ f h rfl
  · refine ⟨shift₁, fin (nu c1) fun j ↦ ?_, ?_, ?_⟩
    · rw [q]; exact vec_shift₁ _ c1 j
    · exact ((contDiffAt_const.mul contDiffAt_snd).mul (contDiffAt_fst.inv c1)).prodMk
        (contDiffAt_const.mul (contDiffAt_fst.inv c1))
    · filter_upwards [(isOpen_ne.preimage continuous_fst).mem_nhds c1] with c hc
      exact ⟨_, nu hc, fun j ↦ by rw [q]; exact vec_shift₁ _ hc j⟩
  · refine ⟨shift₂, fin (nu c2) fun j ↦ ?_, ?_, ?_⟩
    · rw [q]; exact vec_shift₂ _ c2 j
    · exact (contDiffAt_const.mul (contDiffAt_snd.inv c2)).prodMk
        ((contDiffAt_const.mul contDiffAt_fst).mul (contDiffAt_snd.inv c2))
    · filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds c2] with c hc
      exact ⟨_, nu hc, fun j ↦ by rw [q]; exact vec_shift₂ _ hc j⟩

end Chiral.Generic
