module

public import ChiralBand.Joint.SphereBand
public import ChiralBand.Joint.DiskCaps

@[expose] public section

-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045

noncomputable section
open ChiralBand
open Topology Filter Set

open LensTower DiskCaps Metric

namespace TorusChart

def a : ℝ := Real.sqrt 3
lemma ap : 0 < a := by unfold a; positivity
lemma asq : a^2 = 3 := Real.sq_sqrt (by norm_num)
def xy (x : E3) : ℂ := x 0 + x 1 * Complex.I
def w (x : E3) : ℂ := (‖xy x‖ : ℂ) + x 2 * Complex.I
def cay (u : ℂ) := (u - a) / (u + a)

@[simp] lemma wre (x : E3) : (w x).re = ‖xy x‖ := by simp [w]
@[simp] lemma wim (x : E3) : (w x).im = x 2 := by simp [w]
lemma xycont : Continuous xy := by unfold xy; fun_prop
lemma wcont : Continuous w := by unfold w xy; fun_prop
lemma norm_w (x : E3) : ‖w x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [Complex.sq_norm,Complex.normSq_apply,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,xy]
  rw [← sq,Complex.sq_norm]
  simp [Complex.normSq_apply]
  ring

lemma den (u : ℂ) (hu : 0 ≤ u.re) : u + a ≠ 0 := by
  intro he
  have ht := congrArg Complex.re he
  simp at ht
  linarith [ap]

lemma sqdif (u : ℂ) : ‖u + a‖ ^ 2 - ‖u - a‖ ^ 2 = 4 * a * u.re := by
  simp [Complex.sq_norm,Complex.normSq_apply]
  ring

def raw (x : E3) : D := ⟨cay (w x), by
  have hp : 0 ≤ (w x).re := by rw [wre]; positivity
  rw [mem_closedBall_zero_iff,cay,norm_div,div_le_one (norm_pos_iff.mpr (den _ hp))]
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)).mp
  linarith [sqdif (w x),mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) ap.le) hp]⟩

theorem edge (x : E3) : ‖(raw x).val‖ = 1 ↔ xy x = 0 := by
  have hp : 0 ≤ (w x).re := by rw [wre]; positivity
  change ‖cay (w x)‖ = 1 ↔ _
  rw [cay,norm_div,div_eq_one_iff_eq (norm_ne_zero_iff.mpr (den _ hp)),
    ← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2:ℕ) ≠ 0),
    eq_comm,← sub_eq_zero,sqdif,wre]
  simp [ap.ne']

theorem cay_cancel (u : ℂ) (hu : 0 ≤ u.re) :
    cay u ≠ 1 ∧ (a : ℂ) * (1 + cay u) / (1 - cay u) = u := by
  have h := den u hu
  have ha : (a : ℂ) ≠ 0 := by exact_mod_cast ap.ne'
  have he : cay u ≠ 1 := by
    rw [cay, ne_eq,div_eq_one_iff_eq h]
    intro e
    apply ha
    linear_combination -e / 2
  refine ⟨he, (div_eq_iff (sub_ne_zero.mpr (Ne.symm he))).mpr ?_⟩
  unfold cay
  field_simp
  ring

def uncay (s : ℂ) : ℂ := a * (1+s) / (1-s)
lemma uncay_spec (s : ℂ) (hs : ‖s‖ ≤ 1) (hn : s ≠ 1) :
    0 ≤ (uncay s).re ∧ cay (uncay s) = s := by
  have he : 1 - s ≠ 0 := sub_ne_zero.mpr hn.symm
  have hm : 0 ≤ (uncay s).re := by
    rw [uncay,Complex.div_re,← add_div]
    apply div_nonneg _ (Complex.normSq_nonneg _)
    simp
    have hh := pow_le_pow_left₀ (norm_nonneg _) hs 2
    rw [Complex.sq_norm,Complex.normSq_apply,one_pow] at hh
    nlinarith [mul_nonneg ap.le (sub_nonneg.mpr hh)]
  refine ⟨hm, (div_eq_iff (den _ hm)).mpr ?_⟩
  unfold uncay
  field_simp
  ring

lemma raw_cont : Continuous raw := by
  exact Continuous.subtype_mk ((wcont.sub continuous_const).div (wcont.add continuous_const)
    fun x => den _ (by rw [wre]; positivity)) _

lemma raw_limit : Tendsto raw (cocompact E3) (𝓝 oneD) := by
  have hw : Tendsto w (cocompact E3) (cocompact ℂ) := by
    rw [← cobounded_eq_cocompact,← cobounded_eq_cocompact,← tendsto_norm_atTop_iff_cobounded]
    simp_rw [norm_w]
    exact tendsto_norm_cobounded_atTop
  have h : Tendsto (fun x => w x + (a:ℂ)) (cocompact E3) (Bornology.cobounded ℂ) := by
    rw [cobounded_eq_cocompact]
    exact (show Tendsto (Homeomorph.addRight (a:ℂ)) (cocompact ℂ) (cocompact ℂ) from
      (Homeomorph.addRight (a:ℂ)).map_cocompact.le).comp hw
  rw [tendsto_subtype_rng]
  have hh := tendsto_const_nhds (x := (1:ℂ)) (f := cocompact E3) |>.sub
    ((tendsto_inv₀_cobounded.comp h).const_mul (2*(a:ℂ)))
  rw [mul_zero,sub_zero] at hh
  apply hh.congr
  intro x
  change 1 - 2*(a:ℂ)*(w x + a)⁻¹ = cay (w x)
  have hn := den (w x) (by rw [wre]; positivity)
  unfold cay
  field_simp
  ring

structure Adjust where
  f : D ≃ₜ D
  fixed : f oneD = oneD
  boundary : ∀ u, ‖(f u).val‖ = 1 ↔ ‖u.val‖ = 1

variable (d : Adjust)

def first (x : E3) : ℂ := (d.f (raw x)).val

theorem fc : Continuous (first d) := continuous_subtypeVal.comp (d.f.continuous.comp raw_cont)
theorem fl : Tendsto (first d) (cocompact E3) (𝓝 1) := by
  have h := (continuous_subtypeVal.tendsto _).comp ((d.f.continuous.tendsto _).comp raw_limit)
  rw [d.fixed] at h
  exact h

lemma bound (x : E3) : ‖first d x‖ ≤ 1 :=
  mem_closedBall_zero_iff.mp (d.f (raw x)).prop

lemma fe (x : E3) : ‖first d x‖ = 1 ↔ xy x = 0 :=
  (d.boundary _).trans (edge x)

lemma fne (x : E3) : first d x ≠ 1 := by
  intro h
  have he : d.f (raw x) = d.f oneD := by rw [d.fixed]; exact Subtype.ext h
  exact (cay_cancel (w x) (by rw [wre]; positivity)).1
    (congrArg Subtype.val (d.f.injective he))

def second (x : E3) : ℂ :=
  (Real.sqrt (1 - ‖first d x‖^2) : ℂ) * (xy x / ‖xy x‖)

theorem sn (x : E3) : ‖second d x‖ = Real.sqrt (1 - ‖first d x‖^2) := by
  by_cases h : xy x = 0
  · simp [second,h,(fe d x).mpr h]
  · rw [second,norm_mul,norm_div,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg
      (Real.sqrt_nonneg _),Real.norm_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr h),
      mul_one]

theorem sc : Continuous (second d) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases h : xy x = 0
  · have hz : second d x = 0 := by simp [second,h]
    have hc : Continuous (fun y => Real.sqrt (1 - ‖first d y‖^2)) :=
      (continuous_const.sub ((fc d).norm.pow 2)).sqrt
    have ht := hc.tendsto x
    rw [ContinuousAt,hz,tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [sn]
    simpa only [(fe d x).mpr h, one_pow, sub_self, Real.sqrt_zero] using ht
  · unfold second
    have hh := fc d
    have hg := xycont
    have hn : (‖xy x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
    fun_prop

theorem sl : Tendsto (second d) (cocompact E3) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [sn]
  have h := (tendsto_const_nhds (x := (1:ℝ)) |>.sub ((fl d).norm.pow 2)).sqrt
  simpa using h

end TorusChart
