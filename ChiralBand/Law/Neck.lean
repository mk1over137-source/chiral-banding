-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Law.Collar

@[expose] public section

/-! The pair of sections on the collar.

`cap ω` is the section of the cap in the coordinates of the lens space. `neck`
joins the cap pair, for `1/16 ≤ clock p`, to a generic homogeneous pair, for
`clock p ≤ 1/32`, that is close to a given continuous section. Its first member
is a submersion at its zeros and the common zeros are nondegenerate. -/

set_option linter.unusedSectionVars false

noncomputable section

namespace Chiral.Generic

open ComplexConjugate Module Topology MeasureTheory CapForm

/-- The cubes that lead from the lens space to the cap. -/
def cub (p : Pl) : Pl := (p.1 ^ 3, conj p.2 ^ 3)

def dcub (p : Pl) : Pl →L[ℝ] Pl :=
  ((3 * p.1 ^ 2) • ContinuousLinearMap.fst ℝ ℂ ℂ).prod
    ((3 * conj p.2 ^ 2) • Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))

theorem dcub_apply (p d : Pl) : dcub p d = (3 * p.1 ^ 2 * d.1, 3 * conj p.2 ^ 2 * conj d.2) := by
  simp [dcub]

theorem cub_deriv (p : Pl) : HasFDerivAt cub (dcub p) p := by
  have a : HasFDerivAt (fun q : Pl ↦ q.1) (ContinuousLinearMap.fst ℝ ℂ ℂ) p := hasFDerivAt_fst
  have b : HasFDerivAt (fun q : Pl ↦ q.2) (ContinuousLinearMap.snd ℝ ℂ ℂ) p := hasFDerivAt_snd
  have b' := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp p b
  refine ((a.pow 3).prodMk (b'.pow 3)).congr_fderiv (ContinuousLinearMap.ext fun d ↦ ?_)
  rw [dcub_apply]
  simp

theorem cub_smooth : ContDiff ℝ 2 cub := by
  have c : ContDiff ℝ 2 (conj : ℂ → ℂ) := Complex.conjCLE.contDiff
  unfold cub
  fun_prop

/-- A section of the cap on the lens space. -/
def cap (ω : ℂ) (p : Pl) : ℂ := low ω (cub p)

theorem cap_smooth (ω : ℂ) : ContDiff ℝ 2 (cap ω) := ((low_smooth ω).of_le le_top).comp cub_smooth

theorem cap_deriv (ω : ℂ) (p : Pl) : HasFDerivAt (cap ω) ((dlow ω (cub p)).comp (dcub p)) p :=
  (low_deriv ω (cub p)).comp p (cub_deriv p)

theorem cap_weight (ω : ℂ) : Weight (cap ω) := by
  intro a h p
  have u := unit_mul h
  simp only [cap, low, cub, map_pow, map_mul, Complex.conj_conj]
  have e : conj a ^ 6 = a ^ 3 := by
    have : a ^ 6 * conj a ^ 6 = 1 := by rw [← mul_pow, u, one_pow]
    linear_combination a ^ 3 * this - conj a ^ 6 * h
  linear_combination ω / 2 * (conj p.1 ^ 3 * conj p.2 ^ 3) * e

variable {ω : ℂ}

theorem cap_zero (hω : ω ≠ 0) {p : Pl} (hp : p ≠ 0) (h : cap ω p = 0) : p.1 ≠ 0 ∧ p.2 ≠ 0 := by
  simp only [cap, low, cub, map_pow, Complex.conj_conj] at h
  constructor
  · intro z
    rw [z] at h
    simp only [map_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, mul_zero,
      add_zero, zero_add, mul_eq_zero, pow_eq_zero_iff, hω, false_or] at h
    exact hp (Prod.ext z h)
  · intro z
    rw [z] at h
    simp only [map_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero, pow_eq_zero_iff] at h
    exact hp (Prod.ext h z)

theorem cub_ne {p : Pl} (h : p.1 ≠ 0) : cub p ≠ 0 := fun e ↦
  pow_ne_zero 3 h (congrArg Prod.fst e)

theorem dcub_onto {p : Pl} (h₁ : p.1 ≠ 0) (h₂ : p.2 ≠ 0) (c : Pl) : ∃ d, dcub p d = c := by
  have a : (3 * p.1 ^ 2 : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 h₁)
  have b : (3 * conj p.2 ^ 2 : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 ((map_ne_zero _).2 h₂))
  refine ⟨(c.1 / (3 * p.1 ^ 2), conj (c.2 / (3 * conj p.2 ^ 2))), ?_⟩
  rw [dcub_apply]
  exact Prod.ext (mul_div_cancel₀ _ a) (by
    change 3 * conj p.2 ^ 2 * conj (conj _) = c.2
    rw [Complex.conj_conj, mul_div_cancel₀ _ b])

theorem dcub_inj {p : Pl} (h₁ : p.1 ≠ 0) (h₂ : p.2 ≠ 0) {d : Pl} (h : dcub p d = 0) : d = 0 := by
  rw [dcub_apply] at h
  have a := congrArg Prod.fst h
  have b := congrArg Prod.snd h
  simp only [Prod.fst_zero, Prod.snd_zero, mul_eq_zero, pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, map_eq_zero, h₁, h₂, or_false, false_or] at a b
  exact Prod.ext a b

theorem cap_onto (h : IsPrimitiveRoot ω 3) {p : Pl} (hp : p ≠ 0) (a : cap ω p = 0)
    (b : cap (ω ^ 2) p ≠ 0) : Function.Surjective (fderiv ℝ (cap ω) p) := by
  obtain ⟨h₁, h₂⟩ := cap_zero (h.ne_zero (by norm_num)) hp a
  intro c
  obtain ⟨d, hd⟩ := low_onto h a b c
  obtain ⟨e, he⟩ := dcub_onto h₁ h₂ d
  exact ⟨e, by rw [(cap_deriv ω p).fderiv, ContinuousLinearMap.comp_apply, he, hd]⟩

theorem cap_inj (h : IsPrimitiveRoot ω 3) {p : Pl} (hp : p ≠ 0) (a : cap ω p = 0)
    (b : cap (ω ^ 2) p = 0) {d : Pl} (k : fderiv ℝ (cap ω) p d = 0)
    (l : fderiv ℝ (cap (ω ^ 2)) p d = 0) : d = 0 := by
  obtain ⟨h₁, h₂⟩ := cap_zero (h.ne_zero (by norm_num)) hp a
  rw [(cap_deriv _ p).fderiv, ContinuousLinearMap.comp_apply] at k l
  exact dcub_inj h₁ h₂ (twin_inj h (cub_ne h₁) a b k l)

/-- The level of a point: the squared length of its cubes. -/
def clock (p : Pl) : ℝ := (p.1.re ^ 2 + p.1.im ^ 2) ^ 3 + (p.2.re ^ 2 + p.2.im ^ 2) ^ 3

theorem clock_eq (p : Pl) : clock p = ‖p.1‖ ^ 6 + ‖p.2‖ ^ 6 := by
  have n (x : ℂ) : x.re ^ 2 + x.im ^ 2 = ‖x‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [clock, n, n]
  ring

theorem clock_smooth : ContDiff ℝ 2 clock := by
  have r : ContDiff ℝ 2 Complex.re := Complex.reCLM.contDiff
  have i : ContDiff ℝ 2 Complex.im := Complex.imCLM.contDiff
  unfold clock
  fun_prop

theorem clock_turn {a : ℂ} (h : a ^ 9 = 1) (p : Pl) : clock (a * p.1, a * p.2) = clock p := by
  have n : ‖a‖ = 1 := by
    have := congrArg norm h
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg a) (by norm_num)).1 this
  rw [clock_eq, clock_eq, norm_mul, norm_mul, n, one_mul, one_mul]

theorem clock_ne {p : Pl} (h : 0 < clock p) : p ≠ 0 := by
  rintro rfl
  simp [clock] at h

/-- The transition function. -/
def tide (p : Pl) : ℝ := Real.smoothTransition (32 * clock p - 1)

theorem tide_smooth : ContDiff ℝ 2 tide :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul clock_smooth).sub contDiff_const)

theorem tide_nonneg (p : Pl) : 0 ≤ tide p := Real.smoothTransition.nonneg _
theorem tide_le (p : Pl) : tide p ≤ 1 := Real.smoothTransition.le_one _
theorem tide_low {p : Pl} (h : clock p ≤ 1 / 32) : tide p = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
theorem tide_high {p : Pl} (h : 1 / 16 ≤ clock p) : tide p = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
theorem tide_turn {a : ℂ} (h : a ^ 9 = 1) (p : Pl) : tide (a * p.1, a * p.2) = tide p := by
  rw [tide, tide, clock_turn h]

/-- A product with a nonnegative function that vanishes at the point. -/
theorem flat {s : Pl → ℝ} {p : Pl} (nn : ∀ q, 0 ≤ s q) (z : s p = 0) (d : DifferentiableAt ℝ s p)
    {u : Pl → ℂ} (hu : DifferentiableAt ℝ u p) :
    HasFDerivAt (fun q ↦ (s q : ℂ) * u q) (0 : Pl →L[ℝ] ℂ) p := by
  have m : fderiv ℝ s p = 0 := IsLocalMin.fderiv_eq_zero
    (Filter.Eventually.of_forall fun q ↦ by rw [z]; exact nn q)
  have a : HasFDerivAt (fun q ↦ (s q : ℂ)) (0 : Pl →L[ℝ] ℂ) p := by
    have := Complex.ofRealCLM.hasFDerivAt.comp p d.hasFDerivAt
    rw [m, ContinuousLinearMap.comp_zero] at this
    exact this
  refine (a.mul hu.hasFDerivAt).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun d ↦ ?_
  change ((s p : ℝ) : ℂ) * fderiv ℝ u p d + u p * (0 : ℂ) = 0
  rw [z, Complex.ofReal_zero, zero_mul, mul_zero, add_zero]

/-- The function that joins `f` to `l` and carries the perturbation `j`. -/
def join (f l j : Pl → ℂ) (p : Pl) : ℂ :=
  (f p + (tide p : ℂ) * (l p - f p)) + ((tide p * (1 - tide p) : ℝ) : ℂ) * j p

section Join

variable {f l j : Pl → ℂ}

theorem join_low {p : Pl} (h : clock p ≤ 1 / 32) : join f l j p = f p := by
  simp [join, tide_low h]

theorem join_high {p : Pl} (h : 1 / 16 ≤ clock p) : join f l j p = l p := by
  simp [join, tide_high h]

theorem bump_nonneg (p : Pl) : 0 ≤ tide p * (1 - tide p) :=
  mul_nonneg (tide_nonneg p) (sub_nonneg.2 (tide_le p))

theorem bump_smooth : ContDiff ℝ 2 fun p ↦ tide p * (1 - tide p) :=
  tide_smooth.mul (contDiff_const.sub tide_smooth)

variable {p : Pl} (hf : ContDiffAt ℝ 2 f p) (hl : ContDiffAt ℝ 2 l p) (hj : ContDiffAt ℝ 2 j p)

include hf hl hj

theorem join_smooth : ContDiffAt ℝ 2 (join f l j) p := by
  have c {s : Pl → ℝ} (hs : ContDiff ℝ 2 s) : ContDiffAt ℝ 2 (fun q ↦ (s q : ℂ)) p :=
    (Complex.ofRealCLM.contDiff.comp hs).contDiffAt
  exact (hf.add ((c tide_smooth).mul (hl.sub hf))).add ((c bump_smooth).mul hj)

theorem join_deriv_low (h : clock p ≤ 1 / 32) : fderiv ℝ (join f l j) p = fderiv ℝ f p := by
  have df := hf.differentiableAt two_ne_zero
  have a := flat tide_nonneg (tide_low h) (tide_smooth.differentiable two_ne_zero p)
    ((hl.differentiableAt two_ne_zero).sub df)
  have b := flat bump_nonneg (by rw [tide_low h, zero_mul]) (bump_smooth.differentiable two_ne_zero p)
    (hj.differentiableAt two_ne_zero)
  have := (df.hasFDerivAt.add a).add b
  rw [add_zero, add_zero] at this
  exact this.fderiv

theorem join_deriv_high (h : 1 / 16 ≤ clock p) : fderiv ℝ (join f l j) p = fderiv ℝ l p := by
  have dl := hl.differentiableAt two_ne_zero
  have a := flat (s := fun q ↦ 1 - tide q) (fun q ↦ sub_nonneg.2 (tide_le q))
    (sub_eq_zero.2 (tide_high h).symm)
    ((contDiff_const.sub tide_smooth).differentiable two_ne_zero p)
    ((hf.differentiableAt two_ne_zero).sub dl)
  have b := flat bump_nonneg (by rw [tide_high h, sub_self, mul_zero])
    (bump_smooth.differentiable two_ne_zero p) (hj.differentiableAt two_ne_zero)
  have := (dl.hasFDerivAt.add a).add b
  rw [add_zero, add_zero] at this
  refine (this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ ?_)).fderiv
  simp only [join, Pi.add_apply]
  push_cast
  simp only [Pi.sub_apply]
  ring

end Join

theorem join_weight {f l j : Pl → ℂ} (hf : Weight f) (hl : Weight l) (hj : Weight j) :
    Weight (join f l j) := fun a ha p ↦ by
  simp only [join, tide_turn ha, hf a ha, hl a ha, hj a ha]
  ring

/-- The pair on the collar. -/
structure Neck (ω : ℂ) (g : Pl → ℂ) (ε : ℝ) (z w f k : Pl → ℂ) : Prop where
  smooth_z : ∀ p ≠ 0, ContDiffAt ℝ 2 z p
  smooth_w : ∀ p ≠ 0, ContDiffAt ℝ 2 w p
  smooth_f : ∀ p ≠ 0, ContDiffAt ℝ 2 f p
  smooth_k : ∀ p ≠ 0, ContDiffAt ℝ 2 k p
  weight_z : Weight z
  weight_w : Weight w
  weight_f : Weight f
  weight_k : Weight k
  hom_f : Hom f
  hom_k : Hom k
  near : ∀ p ≠ 0, ‖f p - g (unit p)‖ < ε
  low_z : ∀ p, clock p ≤ 1 / 32 → z p = f p
  low_w : ∀ p, clock p ≤ 1 / 32 → w p = k p
  high_z : ∀ p, 1 / 16 ≤ clock p → z p = cap ω p
  high_w : ∀ p, 1 / 16 ≤ clock p → w p = cap (ω ^ 2) p
  onto_f : ∀ p ≠ 0, f p = 0 → Function.Surjective (fderiv ℝ f p)
  apart : ∀ p ≠ 0, f p ≠ 0 ∨ k p ≠ 0
  onto : ∀ p ≠ 0, z p = 0 → w p ≠ 0 → Function.Surjective (fderiv ℝ z p)
  twin : ∀ p ≠ 0, z p = 0 → w p = 0 → ∀ d, fderiv ℝ z p d = 0 → fderiv ℝ w p d = 0 → d = 0

theorem neck (h : IsPrimitiveRoot ω 3) {g : Pl → ℂ} (hg : Continuous g)
    (wt : ∀ a : ℂ, a ^ 9 = 1 → ∀ p, len p = 1 → g (a * p.1, a * p.2) = a ^ 3 * g p) {ε : ℝ}
    (hε : 0 < ε) : ∃ z w f k, Neck ω g ε z w f k := by
  obtain ⟨f, k, sf, sk, wf, wk, hf, hk, near, onf, ap⟩ := good_pair hg wt hε
  have oc : Continuous clock := clock_smooth.continuous
  let O : Set Pl := {p | 1 / 32 < clock p ∧ clock p < 1 / 16}
  have hO : IsOpen O := (isOpen_lt continuous_const oc).inter (isOpen_lt oc continuous_const)
  have O0 {p : Pl} (hp : p ∈ O) : p ≠ 0 := clock_ne (by linarith [hp.1])
  have H : Fam O fun (c : Co) p ↦ ((tide p * (1 - tide p) : ℝ) : ℂ) * jet c p :=
    jet_fam.scale hO (fun p hp ↦ O0 hp) (fun p _ ↦ bump_smooth.contDiffAt) fun p hp ↦
      mul_ne_zero (Real.smoothTransition.pos_of_pos (by linarith [hp.1])).ne'
        (sub_ne_zero.2 (Real.smoothTransition.lt_one_of_lt_one (by linarith [hp.2])).ne')
  have base {f l : Pl → ℂ} (hf : ∀ p ≠ 0, ContDiffAt ℝ 2 f p) (hl : ContDiff ℝ 2 l) :
      ∀ p ∈ O, ContDiffAt ℝ 2 (fun p ↦ f p + (tide p : ℂ) * (l p - f p)) p := fun p hp ↦
    (hf p (O0 hp)).add ((Complex.ofRealCLM.contDiff.comp tide_smooth).contDiffAt.mul
      (hl.contDiffAt.sub (hf p (O0 hp))))
  have pos : 0 < finrank ℝ (Co × Co) := finrank_pos
  have d₁ := H.idle.reg (base sf (cap_smooth ω)) pos
  have d₂ := H.simple crd (base sf (cap_smooth ω)) (base sk (cap_smooth (ω ^ 2))) pos_co
  have all := max_lt d₁ d₂
  rw [← dimH_union] at all
  obtain ⟨⟨c, d⟩, -, good⟩ := good_dense all isOpen_univ Set.univ_nonempty
  rw [Set.mem_union, not_or] at good
  obtain ⟨good₁, good₂⟩ := good
  simp only [Set.mem_ofPred_eq, not_exists, not_and, not_not] at good₁ good₂
  have sj (c : Co) (p : Pl) : ContDiffAt ℝ 2 (jet c) p :=
    (jet_smooth.comp (contDiff_id.prodMk contDiff_const)).contDiffAt
  have cs (a : ℂ) (p : Pl) : ContDiffAt ℝ 2 (cap a) p := (cap_smooth a).contDiffAt
  refine ⟨join f (cap ω) (jet c), join k (cap (ω ^ 2)) (jet d), f, k,
    fun p hp ↦ join_smooth (sf p hp) (cs _ p) (sj c p),
    fun p hp ↦ join_smooth (sk p hp) (cs _ p) (sj d p), sf, sk,
    join_weight wf (cap_weight _) (jet_weight c), join_weight wk (cap_weight _) (jet_weight d),
    wf, wk, hf, hk, near, fun p ↦ join_low, fun p ↦ join_low, fun p ↦ join_high, fun p ↦ join_high,
    onf, ap, fun p hp e₁ e₂ ↦ ?_, fun p hp e₁ e₂ v v₁ v₂ ↦ ?_⟩
  · rcases le_or_gt (clock p) (1 / 32) with l | l
    · rw [join_low l] at e₁
      rw [join_deriv_low (sf p hp) (cs _ p) (sj c p) l]
      exact onf p hp e₁
    rcases le_or_gt (1 / 16) (clock p) with m | m
    · rw [join_high m] at e₁ e₂
      rw [join_deriv_high (sf p hp) (cs _ p) (sj c p) m]
      exact cap_onto h hp e₁ e₂
    · exact good₁ p ⟨l, m⟩ e₁
  · rcases le_or_gt (clock p) (1 / 32) with l | l
    · rw [join_low l] at e₁ e₂
      exact absurd e₂ ((ap p hp).resolve_left (not_not.2 e₁))
    rcases le_or_gt (1 / 16) (clock p) with m | m
    · rw [join_high m] at e₁ e₂
      rw [join_deriv_high (sf p hp) (cs _ p) (sj c p) m] at v₁
      rw [join_deriv_high (sk p hp) (cs _ p) (sj d p) m] at v₂
      exact cap_inj h hp e₁ e₂ v₁ v₂
    · by_contra v0
      exact good₂ p ⟨l, m⟩ e₁ e₂ v v0 v₁ v₂

end Chiral.Generic

