module

public import ChiralBand.Joint.DiskCaps

@[expose] public section

-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045

noncomputable section
open LensTower Metric
open Topology Filter Set

namespace DiskCaps

open NormedSpace

def unit (v : V) (h : v ≠ 0) : S3 :=
  ⟨normalize v, mem_sphere_zero_iff_norm.mpr (norm_normalize h)⟩

lemma vne (x : S3) : x.val ≠ 0 := norm_ne_zero_iff.mp
  ((mem_sphere_zero_iff_norm.mp x.prop).symm ▸ one_ne_zero)

lemma vone (x : S3) : unit x.val (vne x) = x :=
  Subtype.ext (normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp x.prop))

lemma unit_apply (v : V) (h : v ≠ 0) (i : Fin 2) :
    (unit v h).val i = (‖v‖ : ℂ)⁻¹ * v i := by
  simp [unit, NormedSpace.normalize, Complex.real_smul]

def northV (z : ℂ) : V := !₂[z,1]
def southV (z : ℂ) : V := !₂[1,z]
lemma north_ne (z : ℂ) : northV z ≠ 0 := by
  intro h
  have he := congrArg (fun x : V => x 1) h
  exact one_ne_zero (α := ℂ) he
lemma south_ne (z : ℂ) : southV z ≠ 0 := by
  intro h
  have he := congrArg (fun x : V => x 0) h
  exact one_ne_zero (α := ℂ) he

def north (z : ℂ) : S3 := unit _ (north_ne z)
def south (z : ℂ) : S3 := unit _ (south_ne z)

theorem north_cont : Continuous north := by
  have h : Continuous northV := by unfold northV; fun_prop
  exact Continuous.subtype_mk ((h.norm.inv₀ fun x => norm_ne_zero_iff.mpr
    (north_ne x)).smul h) _

theorem south_cont : Continuous south := by
  have h : Continuous southV := by unfold southV; fun_prop
  exact Continuous.subtype_mk ((h.norm.inv₀ fun x => norm_ne_zero_iff.mpr
    (south_ne x)).smul h) _

lemma scalar_of_det (x y : S3) (h : x.val 0 * y.val 1 = y.val 0 * x.val 1) :
    ∃ g : Circle, (g : ℂ) • y.val = x.val := by
  have he : ∃ c : ℂ, c • y.val = x.val := by
    by_cases h0 : y.val 0 = 0
    · have h1 : y.val 1 ≠ 0 := by
        intro hz
        apply vne y
        ext i
        fin_cases i
        · exact h0
        · exact hz
      refine ⟨x.val 1 / y.val 1, ?_⟩
      ext i
      change _ * y.val i = x.val i
      fin_cases i
      · change _ * y.val 0 = x.val 0
        rw [h0,mul_zero]
        rw [h0,zero_mul] at h
        exact (mul_eq_zero.mp h).resolve_right h1 |>.symm
      · exact div_mul_cancel₀ _ h1
    · refine ⟨x.val 0 / y.val 0, ?_⟩
      ext i
      change _ * y.val i = x.val i
      fin_cases i
      · exact div_mul_cancel₀ _ h0
      · change _ * y.val 1 = x.val 1
        rw [div_mul_eq_mul_div, h, mul_comm, mul_div_cancel_right₀ _ h0]
  obtain ⟨g,hg⟩ := he
  have hm := congrArg norm hg
  rw [norm_smul, mem_sphere_zero_iff_norm.mp y.prop, mem_sphere_zero_iff_norm.mp x.prop,
    mul_one] at hm
  exact ⟨⟨g,mem_sphere_zero_iff_norm.mpr hm⟩, hg⟩

theorem eq_line (n : ℕ) {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) :
    q n (unit v hv,zeroD) = q n (unit w hw,zeroD) ↔ v 0 * w 1 = w 0 * v 1 := by
  have hm : (unit v hv).val 0 * (unit w hw).val 1 =
      (unit w hw).val 0 * (unit v hv).val 1 ↔ v 0 * w 1 = w 0 * v 1 := by
    simp only [unit_apply]
    have h1 : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hv
    have h2 : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hw
    field_simp
  rw [qeq, ← hm]
  constructor
  · rintro ⟨g,hg⟩
    have he : (g : ℂ) • (unit w hw).val = (unit v hv).val :=
      congrArg (fun p : S3 × D => p.1.val) hg
    rw [← he]
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  · intro h
    obtain ⟨g,hg⟩ := scalar_of_det _ _ h
    exact ⟨g,Prod.ext (Subtype.ext hg) (Subtype.ext (mul_zero _))⟩

def line (n : ℕ) : OnePoint ℂ → Cap n :=
  OnePoint.rec (q n (south 0,zeroD)) fun z => q n (north z,zeroD)

theorem line_continuous (n : ℕ) : Continuous (line n) := by
  rw [OnePoint.continuous_iff, coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
  refine ⟨?_,(qmap n).continuous.comp (north_cont.prodMk continuous_const)⟩
  have hc : Continuous (fun z => q n (south z,zeroD)) :=
    (qmap n).continuous.comp (south_cont.prodMk continuous_const)
  apply ((hc.tendsto 0).comp tendsto_inv₀_cobounded).congr'
  have hz : ({0} : Set ℂ)ᶜ ∈ Bornology.cobounded ℂ := by
    rw [Metric.cobounded_eq_cocompact]
    exact isCompact_singleton.compl_mem_cocompact
  filter_upwards [hz] with z hz
  change z ≠ 0 at hz
  apply (eq_line n (south_ne z⁻¹) (north_ne z)).mpr
  change (1 : ℂ) * 1 = z * z⁻¹
  rw [one_mul, mul_inv_cancel₀ hz]

theorem line_inj (n : ℕ) : Function.Injective (line n) := by
  intro x y
  induction x using OnePoint.rec <;> induction y using OnePoint.rec
  · exact fun _ => rfl
  · rename_i y
    intro h
    have : (1 : ℂ) * 1 = y * 0 := (eq_line n (south_ne 0) (north_ne y)).mp h
    simp at this
  · rename_i x
    intro h
    have : (1 : ℂ) * 1 = x * 0 := (eq_line n (south_ne 0) (north_ne x)).mp h.symm
    simp at this
  · rename_i x y
    intro h
    have : x * 1 = y * 1 := (eq_line n (north_ne x) (north_ne y)).mp h
    exact congrArg _ (by simpa using this : x = y)

theorem line_range (n : ℕ) : range (line n) = core n := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    induction x using OnePoint.rec with
    | infty => exact ⟨south 0,rfl⟩
    | coe x => exact ⟨north x,rfl⟩
  · rintro ⟨x,rfl⟩
    by_cases h : x.val 1 = 0
    · refine ⟨OnePoint.infty, ?_⟩
      have he := (eq_line n (south_ne 0) (vne x)).mpr (show 1 * x.val 1 = x.val 0 * 0 by simp [h])
      rw [vone] at he
      exact he
    · refine ⟨↑(x.val 0 / x.val 1), ?_⟩
      have he := (eq_line n (north_ne (x.val 0 / x.val 1)) (vne x)).mpr
        (show x.val 0 / x.val 1 * x.val 1 = x.val 0 * 1 by rw [mul_one,div_mul_cancel₀ _ h])
      rw [vone] at he
      exact he

abbrev S2 := ↥(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

def coreSphere (n : ℕ) : S2 ≃ₜ ↥(core n) :=
  (onePointEquivSphereOfFinrankEq (V := ℂ) (ι := Fin 3) (by simp)).symm.trans
    (((line_continuous n).isClosedEmbedding (line_inj n)).toIsEmbedding.toHomeomorph.trans
      (.setCongr (line_range n)))

end DiskCaps
