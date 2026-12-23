-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Law.Generic

@[expose] public section

/-! A family of sections of weight three with all first derivatives.

`jet c p = p₁³ G(c₀, p₁, p₂) + p₂³ G(c₁, p₂, p₁)` where `G` is a combination of
`1, x⁹, x x̄, x̄ y, x ȳ`. At every point other than the origin the value and the
real derivative can be prescribed (`jet_full`). -/

set_option linter.unusedSectionVars false

noncomputable section

namespace Chiral.Generic

open ComplexConjugate

abbrev Pl : Type := ℂ × ℂ

/-- The coefficients. -/
abbrev Co : Type := (Fin 5 → ℂ) × (Fin 5 → ℂ)

def inv (c : Fin 5 → ℂ) (x y : ℂ) : ℂ :=
  c 0 + c 1 * x ^ 9 + c 2 * (x * conj x) + c 3 * (conj x * y) + c 4 * (x * conj y)

def jet (c : Co) (p : Pl) : ℂ := p.1 ^ 3 * inv c.1 p.1 p.2 + p.2 ^ 3 * inv c.2 p.2 p.1

/-- Weight three under the ninth roots of unity. -/
def Weight (f : Pl → ℂ) : Prop := ∀ a : ℂ, a ^ 9 = 1 → ∀ p, f (a * p.1, a * p.2) = a ^ 3 * f p

theorem unit_mul {a : ℂ} (h : a ^ 9 = 1) : a * conj a = 1 := by
  have n : ‖a‖ = 1 := by
    have := congrArg norm h
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg a) (by norm_num)).1 this
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, n]
  norm_num

theorem inv_turn {a : ℂ} (h : a ^ 9 = 1) (c : Fin 5 → ℂ) (x y : ℂ) :
    inv c (a * x) (a * y) = inv c x y := by
  have u := unit_mul h
  simp only [inv, map_mul]
  linear_combination c 1 * x ^ 9 * h + (c 2 * (x * conj x) + c 3 * (conj x * y) +
    c 4 * (x * conj y)) * u

theorem jet_weight (c : Co) : Weight (jet c) := by
  intro a h p
  simp only [jet, inv_turn h]
  ring

theorem jet_line (a b : Co) (s : ℝ) (p : Pl) : jet (a + s • b) p = jet a p + s • jet b p := by
  simp only [jet, inv, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
    Pi.smul_apply, Complex.real_smul]
  ring

theorem jet_smooth : ContDiff ℝ 2 fun x : Pl × Co ↦ jet x.2 x.1 := by
  have c : ContDiff ℝ 2 (conj : ℂ → ℂ) := Complex.conjCLE.contDiff
  have e (i : Fin 5) : ContDiff ℝ 2 fun x : Pl × Co ↦ x.2.1 i :=
    (contDiff_apply ℝ (fun _ : Fin 5 ↦ ℂ) i).comp (contDiff_fst.comp contDiff_snd)
  have f (i : Fin 5) : ContDiff ℝ 2 fun x : Pl × Co ↦ x.2.2 i :=
    (contDiff_apply ℝ (fun _ : Fin 5 ↦ ℂ) i).comp (contDiff_snd.comp contDiff_snd)
  unfold jet inv
  fun_prop

/-- Every real linear function of a complex variable. -/
theorem split (L : ℂ →L[ℝ] ℂ) : ∃ a b : ℂ, ∀ s, L s = a * s + b * conj s := by
  refine ⟨(L 1 - L Complex.I * Complex.I) / 2, (L 1 + L Complex.I * Complex.I) / 2, fun s ↦ ?_⟩
  have e : s = s.re • (1 : ℂ) + s.im • Complex.I := by simp [Complex.real_smul]
  have : L s = s.re * L 1 + s.im * L Complex.I := by
    conv_lhs => rw [e, map_add, map_smul, map_smul]
    simp [Complex.real_smul]
  rw [this]
  have h₁ : s = s.re + s.im * Complex.I := (Complex.re_add_im s).symm
  have h₂ : conj s = s.re - s.im * Complex.I := by
    apply Complex.ext <;> simp
  rw [h₂]
  conv_rhs => rw [h₁]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im, Complex.add_im, Complex.mul_im]
  push_cast
  linear_combination (s.im : ℂ) * L Complex.I * Complex.I_sq

/-- The part of the family that sees the first coordinate. -/
theorem jet_one {p : Pl} (hp : p.1 ≠ 0) (v : ℂ) (L : Pl →L[ℝ] ℂ) :
    ∃ c : Fin 5 → ℂ, p.1 ^ 3 * inv c p.1 p.2 = v ∧
      HasFDerivAt (fun q : Pl ↦ q.1 ^ 3 * inv c q.1 q.2) L p := by
  obtain ⟨α, β, h₁⟩ := split (L.comp (ContinuousLinearMap.inl ℝ ℂ ℂ))
  obtain ⟨γ, δ, h₂⟩ := split (L.comp (ContinuousLinearMap.inr ℝ ℂ ℂ))
  have hL (d : Pl) : L d = α * d.1 + β * conj d.1 + (γ * d.2 + δ * conj d.2) := by
    have e : d = (d.1, 0) + (0, d.2) := by simp
    conv_lhs => rw [e, map_add]
    exact congrArg₂ (· + ·) (h₁ d.1) (h₂ d.2)
  obtain ⟨x, y⟩ := p
  have hx : x ≠ 0 := hp
  have hx' : conj x ≠ 0 := (map_ne_zero _).2 hx
  let c₃ := γ / x ^ 3 / conj x
  let c₄ := δ / x ^ 3 / x
  let c₂ := (β / x ^ 3 - c₃ * y) / x
  let c₁ := (α / x ^ 3 - 3 * v / x ^ 4 - c₂ * conj x - c₄ * conj y) / (9 * x ^ 8)
  let c₀ := v / x ^ 3 - (c₁ * x ^ 9 + c₂ * (x * conj x) + c₃ * (conj x * y) + c₄ * (x * conj y))
  let c : Fin 5 → ℂ := ![c₀, c₁, c₂, c₃, c₄]
  have val : inv c x y = v / x ^ 3 := by
    change c₀ + c₁ * x ^ 9 + c₂ * (x * conj x) + c₃ * (conj x * y) + c₄ * (x * conj y) = _
    simp only [c₀]
    ring
  refine ⟨c, ?_, ?_⟩
  · change x ^ 3 * inv c x y = v
    rw [val]
    field_simp
  · have a : HasFDerivAt (fun q : Pl ↦ q.1) (ContinuousLinearMap.fst ℝ ℂ ℂ) (x, y) := hasFDerivAt_fst
    have b : HasFDerivAt (fun q : Pl ↦ q.2) (ContinuousLinearMap.snd ℝ ℂ ℂ) (x, y) := hasFDerivAt_snd
    have a' := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp (x, y) a
    have b' := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp (x, y) b
    have key := (a.pow 3).mul (((((hasFDerivAt_const (c 0) (x, y)).add ((a.pow 9).const_mul (c 1))).add
      ((a.mul a').const_mul (c 2))).add ((a'.mul b).const_mul (c 3))).add
      ((a.mul b').const_mul (c 4)))
    refine key.congr_fderiv (ContinuousLinearMap.ext fun d ↦ ?_)
    rw [hL]
    have val' : c₀ + c₁ * x ^ 9 + c₂ * (x * conj x) + c₃ * (conj x * y) + c₄ * (x * conj y) =
      v / x ^ 3 := val
    have e₃ : x ^ 3 * (c₃ * conj x) = γ := by
      simp only [c₃]
      field_simp
    have e₄ : x ^ 3 * (c₄ * x) = δ := by
      simp only [c₄]
      field_simp
    have e₂ : x ^ 3 * (c₂ * x + c₃ * y) = β := by
      simp only [c₂]
      field_simp
      ring
    have e₁ : x ^ 3 * (c₁ * (9 * x ^ 8) + c₂ * conj x + c₄ * conj y) + 3 * x ^ 2 * (v / x ^ 3) = α := by
      simp only [c₁]
      rw [div_mul_cancel₀ _ (mul_ne_zero (by norm_num) (pow_ne_zero 8 hx))]
      field_simp
      ring
    simp [c]
    rw [val']
    linear_combination d.1 * e₁ + conj d.1 * e₂ + d.2 * e₃ + conj d.2 * e₄

theorem jet_full {p : Pl} (hp : p ≠ 0) (v : ℂ) (L : Pl →L[ℝ] ℂ) :
    ∃ c : Co, jet c p = v ∧ fderiv ℝ (jet c) p = L := by
  have z (x y : ℂ) : inv 0 x y = 0 := by simp [inv]
  by_cases h : p.1 = 0
  · have h₂ : p.2 ≠ 0 := fun k ↦ hp (Prod.ext h k)
    let S : Pl →L[ℝ] Pl := (ContinuousLinearMap.snd ℝ ℂ ℂ).prod (ContinuousLinearMap.fst ℝ ℂ ℂ)
    obtain ⟨c, h₃, h₄⟩ := jet_one (p := S p) h₂ v (L.comp S)
    refine ⟨(0, c), ?_, ?_⟩
    · simp only [jet, z, mul_zero, zero_add]
      exact h₃
    · have e : jet (0, c) = (fun q : Pl ↦ q.1 ^ 3 * inv c q.1 q.2) ∘ S := by
        funext q
        simp only [jet, z, mul_zero, zero_add]
        rfl
      rw [e]
      exact (h₄.comp p S.hasFDerivAt).fderiv
  · obtain ⟨c, h₃, h₄⟩ := jet_one h v L
    refine ⟨(c, 0), ?_, ?_⟩
    · simp only [jet, z, mul_zero, add_zero]
      exact h₃
    · have e : jet (c, 0) = fun q : Pl ↦ q.1 ^ 3 * inv c q.1 q.2 := by
        funext q
        simp only [jet, z, mul_zero, add_zero]
      rw [e]
      exact h₄.fderiv

theorem jet_fam : Fam ({0}ᶜ : Set Pl) jet where
  isOpen := isOpen_compl_singleton
  line := jet_line
  smooth _ _ _ := jet_smooth.contDiffAt
  full _ hp := jet_full hp

section Change

variable {E E' P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {O : Set E} {Ψ : P → E → ℂ}

/-- The family times a function without zeros. -/
theorem Fam.scale (H : Fam O Ψ) {O' : Set E} (hO : IsOpen O') (sub : O' ⊆ O) {χ : E → ℝ}
    (hχ : ∀ p ∈ O', ContDiffAt ℝ 2 χ p) (ne : ∀ p ∈ O', χ p ≠ 0) :
    Fam O' fun a p ↦ (χ p : ℂ) * Ψ a p where
  isOpen := hO
  line a b s p := by
    simp only [H.line, Complex.real_smul]
    ring
  smooth p hp a := by
    have : ContDiffAt ℝ 2 (fun x : E × P ↦ ((χ x.1 : ℝ) : ℂ)) (p, a) :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp (p, a) ((hχ p hp).comp (p, a) contDiffAt_fst)
    exact this.mul (H.smooth p (sub hp) a)
  full p hp v L := by
    have c0 : (χ p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne p hp)
    let D : E →L[ℝ] ℂ := Complex.ofRealCLM.comp (fderiv ℝ χ p)
    have hD : HasFDerivAt (fun q ↦ (χ q : ℂ)) D p :=
      Complex.ofRealCLM.hasFDerivAt.comp p ((hχ p hp).differentiableAt two_ne_zero).hasFDerivAt
    obtain ⟨a, h₁, h₂⟩ := H.full p (sub hp) (v / χ p) ((χ p : ℂ)⁻¹ • (L - (v / χ p) • D))
    refine ⟨a, by rw [h₁, mul_div_cancel₀ _ c0], ?_⟩
    have := hD.mul ((H.at_smooth (sub hp) a).differentiableAt two_ne_zero).hasFDerivAt
    refine (this.congr_fderiv ?_).fderiv
    rw [h₁, h₂, smul_smul, mul_inv_cancel₀ c0, one_smul, sub_add_cancel]

/-- The family pulled back along an immersion. -/
theorem Fam.pull (H : Fam O Ψ) {O' : Set E'} (hO : IsOpen O') {j : E' → E}
    (hj : ∀ y ∈ O', ContDiffAt ℝ 2 j y) (maps : ∀ y ∈ O', j y ∈ O)
    (inj : ∀ y ∈ O', Function.Injective (fderiv ℝ j y)) : Fam O' fun a y ↦ Ψ a (j y) where
  isOpen := hO
  line a b s y := H.line a b s (j y)
  smooth y hy a := by
    have : ContDiffAt ℝ 2 (fun x : E' × P ↦ (j x.1, x.2)) (y, a) :=
      ((hj y hy).comp (y, a) contDiffAt_fst).prodMk contDiffAt_snd
    exact ContDiffAt.comp (g := fun x : E × P ↦ Ψ x.2 x.1) (y, a) (H.smooth _ (maps y hy) a) this
  full y hy v L := by
    obtain ⟨g, hg⟩ := (fderiv ℝ j y).toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 (inj y hy))
    obtain ⟨a, h₁, h₂⟩ := H.full (j y) (maps y hy) v (L.comp (LinearMap.toContinuousLinearMap g))
    refine ⟨a, h₁, ?_⟩
    have := ((H.at_smooth (maps y hy) a).differentiableAt two_ne_zero).hasFDerivAt.comp y
      ((hj y hy).differentiableAt two_ne_zero).hasFDerivAt
    refine (this.congr_fderiv ?_).fderiv
    rw [h₂]
    ext x
    exact congrArg L (LinearMap.congr_fun hg x)

end Change

end Chiral.Generic
