module

public import ChiralBand.Joint.LensBranch

@[expose] public section

-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045

noncomputable section
open LensTower Metric Topology Set
open scoped ComplexConjugate
namespace LensBranch

def phase (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

@[simp] lemma norm_phase (t : ℝ) : ‖phase t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

lemma circle_mem {z w : ℂ} (h : ‖z‖^2 + ‖w‖^2 = 1) : (!₂[z,w] : V) ∈ sphere 0 1 := by
  rw [mem_sphere_zero_iff_norm,← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,one_pow]
  exact h

lemma phase_pow (t : ℝ) (n : ℕ) :
    phase t ^ n = Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I) := by
  rw [phase, ← Complex.exp_natCast_mul, mul_assoc]

def standard (t : ℝ) : S3 :=
  ⟨!₂[(Real.sqrt (1/2) : ℂ) * Complex.exp (9 * (t : ℂ) * Complex.I),
      (Real.sqrt (1/2) : ℂ) * Complex.exp (2 * (t : ℂ) * Complex.I)], by
    apply circle_mem
    have h9 := phase_pow t 9
    have h2 := phase_pow t 2
    norm_num at h9 h2
    rw [← h9,← h2,norm_mul,norm_mul,norm_pow,norm_pow,norm_phase,
      Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
    norm_num [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]⟩

lemma standard_zero (t : ℝ) : (standard t).val 0 =
    (Real.sqrt (1/2) : ℂ) * Complex.exp (9 * (t : ℂ) * Complex.I) := rfl
lemma standard_one (t : ℝ) : (standard t).val 1 =
    (Real.sqrt (1/2) : ℂ) * Complex.exp (2 * (t : ℂ) * Complex.I) := rfl

def factor (r : ℝ) : ℝ := 2*(Real.sqrt r)^7

lemma factor_nn (r : ℝ) : 0 ≤ factor r := by unfold factor; positivity
lemma factor_pos {r : ℝ} (hr : 0 < r) : 0 < factor r := by unfold factor; positivity
lemma factor_sq {r : ℝ} (hr : 0 ≤ r) : (factor r * r)^2 = 4*r^9 := by
  unfold factor
  rw [mul_pow,mul_pow,← pow_mul,(show 7 * 2 = 2 * 7 by decide),pow_mul,Real.sq_sqrt hr]
  ring

def radial (p : ℂ) : ℂ := (factor ‖p‖ : ℂ) * p
lemma norm_radial (p : ℂ) : ‖radial p‖ = factor ‖p‖ * ‖p‖ := by
  rw [radial,norm_mul,Complex.norm_of_nonneg (factor_nn _)]
lemma norm_radial_sq (p : ℂ) : ‖radial p‖^2 = 4*‖p‖^9 := by
  rw [norm_radial,factor_sq (norm_nonneg _)]

lemma radial_inj : Function.Injective radial := by
  intro p q h
  have he := congrArg (fun z : ℂ => ‖z‖^2) h
  simp only [norm_radial_sq] at he
  have hn := (pow_left_inj₀ (norm_nonneg p) (norm_nonneg q) (by decide : 9 ≠ 0)).mp
    (mul_left_cancel₀ (by norm_num : (4 : ℝ) ≠ 0) he)
  by_cases hq : q = 0
  · rw [hq,norm_zero] at hn
    exact (norm_eq_zero.mp hn).trans hq.symm
  · rw [radial,radial,hn] at h
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (factor_pos (norm_pos_iff.mpr hq)).ne') h

lemma radial_surj : Function.Surjective radial := by
  intro w
  by_cases hw : w = 0
  · exact ⟨0,by simp [radial,hw]⟩
  let r := (‖w‖^2 / 4)^(((9 : ℕ) : ℝ)⁻¹)
  have hr : 0 < r := Real.rpow_pos_of_pos (by positivity) _
  have hpow : r^9 = ‖w‖^2 / 4 := Real.rpow_inv_natCast_pow (by positivity) (by decide)
  have hn : factor r * r = ‖w‖ := by
    apply (sq_eq_sq₀ (mul_nonneg (factor_nn r) hr.le) (norm_nonneg _)).mp
    rw [factor_sq hr.le,hpow]
    ring
  have hf := factor_pos hr
  have he : ‖w / (factor r : ℂ)‖ = r := by
    rw [norm_div,Complex.norm_of_nonneg hf.le,← hn,mul_div_cancel_left₀ _ hf.ne']
  exact ⟨w / (factor r : ℂ),by rw [radial,he,mul_div_cancel₀ _
    (Complex.ofReal_ne_zero.mpr hf.ne')]⟩

def toSphere (w : Base) : S3 := ⟨!₂[w.val.1, radial w.val.2],
  circle_mem (by rw [norm_radial_sq]; exact w.prop)⟩

lemma continuous_toSphere : Continuous toSphere := by
  apply Continuous.subtype_mk
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
  apply continuous_pi
  intro i
  have hr : Continuous radial := by unfold radial factor; fun_prop
  fin_cases i
  · exact continuous_subtypeVal.fst
  · exact hr.comp continuous_subtypeVal.snd

lemma toSphere_bijective : Function.Bijective toSphere := by
  constructor
  · intro v w h
    exact Subtype.ext (Prod.ext (congrArg (fun x : S3 => x.val 0) h)
      (radial_inj (congrArg (fun x : S3 => x.val 1) h)))
  · intro x
    obtain ⟨p,hp⟩ := radial_surj (x.val 1)
    have he : weight (x.val 0,p) = 1 := by
      change ‖x.val 0‖^2 + 4*‖p‖^9 = 1
      rw [← norm_radial_sq,hp,← Fin.sum_univ_two (fun i => ‖x.val i‖^2),
        ← EuclideanSpace.norm_sq_eq,mem_sphere_zero_iff_norm.mp x.prop,one_pow]
    refine ⟨⟨(x.val 0,p),he⟩,Subtype.ext ?_⟩
    ext i
    fin_cases i
    · rfl
    · exact hp

def sphereHomeo : Base ≃ₜ S3 := by
  letI : CompactSpace Base := ⟨by
    rw [← branchMap_surjective.range_eq]
    exact isCompact_range continuous_branchMap⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective toSphere toSphere_bijective)
    continuous_toSphere

lemma sphere_zero (w : Base) : (sphereHomeo w).val 0 = w.val.1 := rfl
lemma sphere_one (w : Base) : (sphereHomeo w).val 1 = radial w.val.2 := rfl

lemma branch_norm {w : Base} (h : w ∈ branch) :
    ‖w.val.1‖ = Real.sqrt (1/2) ∧ factor ‖w.val.2‖ * ‖w.val.2‖ = Real.sqrt (1/2) := by
  change w.val.1^2 = 4*w.val.2^9 at h
  have hn := congrArg norm h
  rw [norm_pow,norm_mul,norm_pow] at hn
  norm_num at hn
  have hw : ‖w.val.1‖^2 + 4*‖w.val.2‖^9 = 1 := w.prop
  constructor
  · rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),Real.sq_sqrt (by norm_num)]
    linarith
  · rw [← sq_eq_sq₀ (mul_nonneg (factor_nn _) (norm_nonneg _)) (Real.sqrt_nonneg _),
      factor_sq (norm_nonneg _), Real.sq_sqrt (by norm_num)]
    linarith

def c : ℝ := Real.sqrt (1/2)
def d : ℝ := (1/8 : ℝ)^(((9 : ℕ) : ℝ)⁻¹)
lemma c_pos : 0 < c := by unfold c; positivity
lemma d_pos : 0 < d := by unfold d; positivity
lemma c_sq : c^2 = 1/2 := Real.sq_sqrt (by norm_num)
lemma d_pow : d^9 = 1/8 := Real.rpow_inv_natCast_pow (by norm_num) (by decide)
lemma c_d : (c : ℂ)^2 = 4*(d : ℂ)^9 := by
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, c_sq,d_pow]
  norm_num

def knotPoint (t : ℝ) : Base :=
  ⟨((c : ℂ)*phase t^9, (d : ℂ)*phase t^2), by
    simp only [weight,norm_mul,norm_pow,norm_phase,Complex.norm_of_nonneg c_pos.le,
      Complex.norm_of_nonneg d_pos.le,one_pow,mul_one,c_sq,d_pow]
    norm_num⟩

lemma knotPoint_mem (t : ℝ) : knotPoint t ∈ branch := by
  change ((c : ℂ)*phase t^9)^2 = 4*((d : ℂ)*phase t^2)^9
  rw [mul_pow,mul_pow,c_d]
  ring

lemma sphere_knotPoint (t : ℝ) : sphereHomeo (knotPoint t) = standard t := by
  apply Subtype.ext
  ext i
  fin_cases i
  · rw [Fin.zero_eta,sphere_zero,standard_zero]
    change (c : ℂ)*phase t^9 = (c : ℂ)*_
    norm_num [phase_pow]
  · change (sphereHomeo (knotPoint t)).val 1 = (standard t).val 1
    rw [sphere_one,standard_one]
    have h := (branch_norm (knotPoint_mem t)).2
    have hd : ‖(knotPoint t).val.2‖ = d := by
      change ‖(d : ℂ)*phase t^2‖ = d
      rw [norm_mul,norm_pow,norm_phase,Complex.norm_of_nonneg d_pos.le,one_pow,mul_one]
    rw [hd] at h
    rw [radial,hd]
    change (factor d : ℂ)*((d : ℂ)*phase t^2) = _
    rw [← mul_assoc,← Complex.ofReal_mul,h]
    norm_num [phase_pow]

lemma phase_exists {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (he : a^2 = b^9) :
    ∃ t : ℝ, phase t ^ 9 = a ∧ phase t ^ 2 = b := by
  let z := a/b^4
  have hb₀ : b ≠ 0 := norm_ne_zero_iff.mp (hb.symm ▸ one_ne_zero)
  have hz : ‖z‖ = 1 := by rw [show z = _ from rfl,norm_div,norm_pow,ha,hb,one_pow,div_one]
  have hz₂ : z^2 = b := by
    rw [show z = a/b^4 from rfl,div_pow,he,div_eq_iff (by positivity)]
    ring
  have hz₉ : z^9 = a := by
    calc
      _ = z * (z^2)^4 := by ring
      _ = a := by rw [hz₂]; exact div_mul_cancel₀ _ (pow_ne_zero _ hb₀)
  have hez : phase (Complex.arg z) = z := by
    simpa [phase,hz] using Complex.norm_mul_exp_arg_mul_I z
  exact ⟨Complex.arg z,by rw [hez,hz₉],by rw [hez,hz₂]⟩

lemma branch_param : branch = range knotPoint := by
  apply Subset.antisymm
  · intro w hw
    have hc : ‖w.val.1‖ = c := (branch_norm hw).1
    have hd : ‖w.val.2‖ = d := by
      apply (pow_left_inj₀ (norm_nonneg _) d_pos.le (by decide : 9 ≠ 0)).mp
      have h : ‖w.val.1‖^2 + 4*‖w.val.2‖^9 = 1 := w.prop
      rw [hc,c_sq] at h
      rw [d_pow]
      linarith
    have hc' := Complex.ofReal_ne_zero.mpr c_pos.ne'
    have hd' := Complex.ofReal_ne_zero.mpr d_pos.ne'
    change w.val.1^2 = 4*w.val.2^9 at hw
    have ha : ‖w.val.1 / (c : ℂ)‖ = 1 := by
      rw [norm_div,hc,Complex.norm_of_nonneg c_pos.le,div_self c_pos.ne']
    have hb : ‖w.val.2 / (d : ℂ)‖ = 1 := by
      rw [norm_div,hd,Complex.norm_of_nonneg d_pos.le,div_self d_pos.ne']
    obtain ⟨t,ht,ht'⟩ := phase_exists ha hb (by
      rw [div_pow,div_pow,c_d,hw,mul_div_mul_left _ _ (by norm_num : (4 : ℂ) ≠ 0)])
    exact ⟨t,Subtype.ext (Prod.ext
      (show (c : ℂ)*phase t^9 = w.val.1 by rw [ht,mul_div_cancel₀ _ hc'])
      (show (d : ℂ)*phase t^2 = w.val.2 by rw [ht',mul_div_cancel₀ _ hd']))⟩
  · rintro _ ⟨t,rfl⟩
    exact knotPoint_mem t

theorem sphere_branch : sphereHomeo '' branch = range standard := by
  rw [branch_param, ← range_comp]
  exact congrArg range (funext sphere_knotPoint)

end LensBranch
