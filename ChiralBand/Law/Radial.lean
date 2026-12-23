-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Law.Jets

@[expose] public section

/-! Homogeneous sections near the origin of the plane `ℂ × ℂ`.

`unit p = p / |p|`. A continuous section of weight three on the unit sphere can
be replaced by a smooth homogeneous one that is as close as we like, a
submersion at its zeros, and has no common zero with a second homogeneous
section (`good_pair` in `Collar.lean`). -/

set_option linter.unusedSectionVars false

noncomputable section

namespace Chiral.Generic

open ComplexConjugate Module Topology MeasureTheory

/-- The squared Euclidean length. -/
def quad (p : Pl) : ℝ := (p.1.re ^ 2 + p.1.im ^ 2) + (p.2.re ^ 2 + p.2.im ^ 2)

def len (p : Pl) : ℝ := √(quad p)

def unit (p : Pl) : Pl := (len p)⁻¹ • p

theorem quad_eq (p : Pl) : quad p = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  rw [quad, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  ring

theorem quad_pos {p : Pl} (hp : p ≠ 0) : 0 < quad p := by
  rw [quad_eq]
  by_cases h : p.1 = 0
  · have : p.2 ≠ 0 := fun k ↦ hp (Prod.ext h k)
    positivity
  · positivity

theorem len_pos {p : Pl} (hp : p ≠ 0) : 0 < len p := Real.sqrt_pos.2 (quad_pos hp)

theorem quad_smul (r : ℝ) (p : Pl) : quad (r • p) = r ^ 2 * quad p := by
  simp [quad]
  ring

theorem len_smul {r : ℝ} (hr : 0 < r) (p : Pl) : len (r • p) = r * len p := by
  rw [len, quad_smul, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le, len]

theorem unit_smul {r : ℝ} (hr : 0 < r) (p : Pl) : unit (r • p) = unit p := by
  rw [unit, unit, len_smul hr, smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ hr.ne', one_mul]

theorem unit_len {p : Pl} (hp : p ≠ 0) : len p • unit p = p := by
  rw [unit, smul_smul, mul_inv_cancel₀ (len_pos hp).ne', one_smul]

theorem unit_ne {p : Pl} (hp : p ≠ 0) : unit p ≠ 0 :=
  smul_ne_zero (inv_ne_zero (len_pos hp).ne') hp

theorem len_unit {p : Pl} (hp : p ≠ 0) : len (unit p) = 1 := by
  rw [unit, len_smul (inv_pos.2 (len_pos hp)), inv_mul_cancel₀ (len_pos hp).ne']

theorem len_turn {a : ℂ} (h : a ^ 9 = 1) (p : Pl) : len (a * p.1, a * p.2) = len p := by
  have n : ‖a‖ = 1 := by
    have := congrArg norm h
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg a) (by norm_num)).1 this
  rw [len, len, quad_eq, quad_eq, norm_mul, norm_mul, n, one_mul, one_mul]

theorem unit_turn {a : ℂ} (h : a ^ 9 = 1) (p : Pl) :
    unit (a * p.1, a * p.2) = (a * (unit p).1, a * (unit p).2) := by
  simp only [unit, len_turn h, Prod.smul_mk, Prod.smul_fst, Prod.smul_snd, Complex.real_smul]
  exact Prod.ext (by ring) (by ring)

theorem quad_smooth : ContDiff ℝ 2 quad := by
  have r : ContDiff ℝ 2 Complex.re := Complex.reCLM.contDiff
  have i : ContDiff ℝ 2 Complex.im := Complex.imCLM.contDiff
  unfold quad
  fun_prop

theorem len_smooth {p : Pl} (hp : p ≠ 0) : ContDiffAt ℝ 2 len p :=
  quad_smooth.contDiffAt.sqrt (quad_pos hp).ne'

theorem unit_smooth {p : Pl} (hp : p ≠ 0) : ContDiffAt ℝ 2 unit p :=
  ((len_smooth hp).inv (len_pos hp).ne').smul contDiffAt_id

/-- Functions that are constant along rays. -/
def Hom (f : Pl → ℂ) : Prop := ∀ r : ℝ, 0 < r → ∀ p, f (r • p) = f p

theorem hom_unit (f : Pl → ℂ) : Hom (f ∘ unit) := fun _ hr p ↦ congrArg f (unit_smul hr p)

theorem weight_unit {f : Pl → ℂ} (h : Weight f) : Weight (f ∘ unit) := fun a ha p ↦ by
  change f (unit _) = _
  rw [unit_turn ha]
  exact h a ha (unit p)

section Average

@[instance_reducible] local instance : Fintype (rootsOfUnity 9 ℂ) := Fintype.ofFinite _

/-- The average of a function over the ninth roots of unity, with weight three. -/
def average (f : Pl → ℂ) (p : Pl) : ℂ :=
  (∑ u : rootsOfUnity 9 ℂ, ((u : ℂˣ) : ℂ) ^ 6 * f (((u : ℂˣ) : ℂ) * p.1, ((u : ℂˣ) : ℂ) * p.2)) / 9

theorem root_pow (u : rootsOfUnity 9 ℂ) : ((u : ℂˣ) : ℂ) ^ 9 = 1 := by
  have := u.2
  rw [mem_rootsOfUnity] at this
  have := congrArg Units.val this
  rwa [Units.val_pow_eq_pow_val, Units.val_one] at this

theorem average_weight (f : Pl → ℂ) : Weight (average f) := by
  intro a ha p
  have a0 : a ≠ 0 := by
    rintro rfl
    norm_num at ha
  let v : rootsOfUnity 9 ℂ := ⟨Units.mk0 a a0, by
    rw [mem_rootsOfUnity]
    exact Units.ext (by simpa using ha)⟩
  have hv : ((v : ℂˣ) : ℂ) = a := rfl
  rw [average, average, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight v) _ _ fun u ↦ ?_
  have e : (((Equiv.mulRight v u : rootsOfUnity 9 ℂ) : ℂˣ) : ℂ) = (u : ℂˣ) * a := by
    change (((u * v : rootsOfUnity 9 ℂ) : ℂˣ) : ℂ) = _
    rw [Subgroup.coe_mul, Units.val_mul, hv]
  rw [e, mul_assoc, mul_assoc]
  linear_combination -(((u : ℂˣ) : ℂ) ^ 6 * f ((u : ℂˣ) * (a * p.1), (u : ℂˣ) * (a * p.2))) * ha

theorem average_smooth {f : Pl → ℂ} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 2 (average f) := by
  unfold average
  refine ContDiff.div_const (ContDiff.sum fun u _ ↦ contDiff_const.mul (hf.comp ?_)) 9
  exact (contDiff_const.mul contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)

theorem average_near {f g : Pl → ℂ} {ε : ℝ} (h : ∀ p, ‖f p - g p‖ < ε) {p : Pl}
    (hg : ∀ a : ℂ, a ^ 9 = 1 → g (a * p.1, a * p.2) = a ^ 3 * g p) : ‖average f p - g p‖ < ε := by
  have card : Fintype.card (rootsOfUnity 9 ℂ) = 9 := by
    rw [← Nat.card_eq_fintype_card]
    exact Complex.card_rootsOfUnity 9
  have e : average f p - g p = (∑ u : rootsOfUnity 9 ℂ, ((u : ℂˣ) : ℂ) ^ 6 *
      (f (((u : ℂˣ) : ℂ) * p.1, ((u : ℂˣ) : ℂ) * p.2) -
        g (((u : ℂˣ) : ℂ) * p.1, ((u : ℂˣ) : ℂ) * p.2))) / 9 := by
    have k : ∑ u : rootsOfUnity 9 ℂ, ((u : ℂˣ) : ℂ) ^ 6 *
        g (((u : ℂˣ) : ℂ) * p.1, ((u : ℂˣ) : ℂ) * p.2) = 9 * g p := by
      rw [Finset.sum_congr rfl fun (u : rootsOfUnity 9 ℂ) _ ↦ show ((u : ℂˣ) : ℂ) ^ 6 *
        g (((u : ℂˣ) : ℂ) * p.1, ((u : ℂˣ) : ℂ) * p.2) = g p by
          rw [hg _ (root_pow u)]
          linear_combination g p * root_pow u]
      rw [Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul]
      norm_num
    simp only [mul_sub, Finset.sum_sub_distrib, k, average]
    ring
  rw [e, norm_div, Complex.norm_ofNat, div_lt_iff₀ (by norm_num)]
  have lt : ∑ u : rootsOfUnity 9 ℂ, ‖((u : ℂˣ) : ℂ) ^ 6 *
      (f (((u : ℂˣ) : ℂ) * p.1, ((u : ℂˣ) : ℂ) * p.2) -
        g (((u : ℂˣ) : ℂ) * p.1, ((u : ℂˣ) : ℂ) * p.2))‖ < ∑ _u : rootsOfUnity 9 ℂ, ε := by
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun u _ ↦ ?_
    have n : ‖((u : ℂˣ) : ℂ)‖ = 1 := by
      have := congrArg norm (root_pow u)
      rw [norm_pow, norm_one] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 this
    rw [norm_mul, norm_pow, n, one_pow, one_mul]
    exact h _
  rw [Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul] at lt
  refine (norm_sum_le _ _).trans_lt (lt.trans_eq ?_)
  push_cast
  ring

end Average

/-- A smooth homogeneous section close to a continuous one. -/
theorem smoothing {g : Pl → ℂ} (hg : Continuous g)
    (wt : ∀ a : ℂ, a ^ 9 = 1 → ∀ p, len p = 1 → g (a * p.1, a * p.2) = a ^ 3 * g p) {ε : ℝ}
    (hε : 0 < ε) : ∃ f : Pl → ℂ, (∀ p ≠ 0, ContDiffAt ℝ 2 f p) ∧ Weight f ∧ Hom f ∧
      ∀ p ≠ 0, ‖f p - g (unit p)‖ < ε := by
  obtain ⟨G, sm, near, -⟩ := hg.exists_contDiff_approx (n := 2) (ε := fun _ ↦ ε) continuous_const
    fun _ ↦ hε
  refine ⟨average G ∘ unit, fun p hp ↦ ?_, weight_unit (average_weight G), hom_unit _,
    fun p hp ↦ ?_⟩
  · exact (average_smooth sm).contDiffAt.comp p (unit_smooth hp)
  · refine average_near (fun q ↦ ?_) fun a ha ↦ wt a ha _ (len_unit hp)
    rw [← dist_eq_norm]
    exact near q

end Chiral.Generic
