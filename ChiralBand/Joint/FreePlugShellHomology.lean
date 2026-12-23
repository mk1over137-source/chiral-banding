-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.FreePlugShellTall
public import ChiralBand.Joint.FreePlugShellPush

@[expose] public section

/-! Rational degree-two singular homology of the compact shell.
Embed the bare cylinder with t>0 into the weighted cone by taking the
slice ‖v‖²+a=1. Its left inverse is radial normalization onto that slice. -/
noncomputable section
namespace FreePlug
open Topology Metric LensTower
open scoped ComplexConjugate
open scoped unitInterval
namespace A2
open Filter

abbrev timeP (x : Lower) := x.val.val.2.1.val
abbrev dirP (x : Lower) := x.val.val.1
abbrev valP (x : Lower) := x.val.val.2.2

def liftPoint (x : Lower) : Cone := by
  have h : 0 < timeP x := x.prop
  refine ⟨((Real.sqrt (timeP x) : ℂ) • (dirP x).val,1 - timeP x,valP x),
    smul_ne_zero (sqrt_ne h) (norm_ne_zero_iff.mp (by
      rw [mem_sphere_zero_iff_norm.mp (dirP x).prop]
      exact one_ne_zero)),sub_nonneg.mpr x.val.val.2.1.prop.2,?_⟩
  change valP x ^ 3 = ((1-timeP x : ℝ):ℂ) +
    ((Real.sqrt (timeP x) : ℂ) * (dirP x).val 0) *
      ((Real.sqrt (timeP x) : ℂ) * (dirP x).val 1)
  rw [mul_mul_mul_comm (Real.sqrt (timeP x) : ℂ) ((dirP x).val 0),
    ← sq,sqrt_pow h.le,Complex.ofReal_sub,Complex.ofReal_one]
  exact x.val.prop

theorem lift_cont : Continuous liftPoint := by
  apply Continuous.subtype_mk
  unfold timeP dirP valP
  fun_prop

def total (p : Cone) : ℝ := ‖p.val.1‖^2 + p.val.2.1

@[fun_prop] theorem total_cont : Continuous total := by unfold total; fun_prop

theorem cone_norm_pos (p : Cone) : 0 < ‖p.val.1‖ := norm_pos_iff.mpr p.prop.1

theorem total_pos (p : Cone) : 0 < total p :=
  add_pos_of_pos_of_nonneg (pow_pos (cone_norm_pos p) _) p.prop.2.1

theorem cone_norm_ne (p : Cone) : (‖p.val.1‖ : ℂ) ≠ 0 :=
  by exact_mod_cast (cone_norm_pos p).ne'

def direction (p : Cone) : S3 :=
  ⟨(‖p.val.1‖ : ℂ)⁻¹ • p.val.1,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (cone_norm_pos p),
      inv_mul_cancel₀ (cone_norm_pos p).ne'])⟩

@[fun_prop] theorem dir_cont : Continuous direction := by
  apply Continuous.subtype_mk
  exact (Continuous.inv₀ (by fun_prop) cone_norm_ne).smul (by fun_prop)

def fraction (p : Cone) : I :=
  ⟨‖p.val.1‖^2 / total p,
    div_nonneg (sq_nonneg _) (total_pos p).le,
    (div_le_one (total_pos p)).mpr (le_add_of_nonneg_right p.prop.2.1)⟩

@[fun_prop] theorem fraction_cont : Continuous fraction := by
  apply Continuous.subtype_mk
  exact Continuous.div (by fun_prop) total_cont (fun p => (total_pos p).ne')

theorem rad_eq (p : Cone) :
    (p.val.2.2 / cbrt (total p)) ^ 3 = F (direction p) (fraction p).val := by
  have hn := cone_norm_ne p
  have ht : (total p : ℂ) ≠ 0 := by exact_mod_cast (total_pos p).ne'
  have u : (total p : ℂ) = (‖p.val.1‖ : ℂ) ^ 2 + (p.val.2.1 : ℂ) := by
    rw [total,Complex.ofReal_add,Complex.ofReal_pow]
  rw [div_pow,cbrt_pow (total_pos p).le,p.prop.2.2,F]
  change _ = 1 - ((‖p.val.1‖^2 / total p : ℝ):ℂ) +
    ((‖p.val.1‖^2 / total p : ℝ):ℂ) *
      (((‖p.val.1‖ : ℂ)⁻¹ * p.val.1 0) * ((‖p.val.1‖ : ℂ)⁻¹ * p.val.1 1))
  rw [Complex.ofReal_div,Complex.ofReal_pow]
  field_simp
  rw [u]
  ring

def radial (p : Cone) : Lower :=
  ⟨⟨(direction p,fraction p,p.val.2.2 / cbrt (total p)),rad_eq p⟩,
    div_pos (pow_pos (cone_norm_pos p) _) (total_pos p)⟩

theorem radial_cont : Continuous radial := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact dir_cont.prodMk (fraction_cont.prodMk (Continuous.div (by fun_prop)
    (cbrt_cont.comp total_cont) (fun p => cbrt_ne (total_pos p))))

theorem lift_norm (x : Lower) : ‖(liftPoint x).val.1‖ = Real.sqrt (timeP x) := by
  change ‖(Real.sqrt (timeP x) : ℂ) • (dirP x).val‖ = _
  rw [norm_smul,mem_sphere_zero_iff_norm.mp (dirP x).prop,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]

theorem lift_total (x : Lower) : total (liftPoint x) = 1 := by
  rw [total,lift_norm,Real.sq_sqrt (show 0 ≤ timeP x from x.val.val.2.1.prop.1)]
  change timeP x + (1 - timeP x) = 1
  ring

theorem radial_lift (x : Lower) : radial (liftPoint x) = x := by
  have h : 0 < timeP x := x.prop
  refine Subtype.ext (Subtype.ext (Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) ?_)))
  · change (‖(liftPoint x).val.1‖ : ℂ)⁻¹ • (liftPoint x).val.1 = (dirP x).val
    rw [lift_norm]
    exact inv_smul_smul₀ (sqrt_ne h) _
  · change ‖(liftPoint x).val.1‖ ^ 2 / total (liftPoint x) = timeP x
    rw [lift_total,lift_norm,Real.sq_sqrt h.le,div_one]
  · change valP x / cbrt (total (liftPoint x)) = valP x
    rw [lift_total,cbrt,Real.one_rpow,Complex.ofReal_one,div_one]

theorem lowerBound : rankAt Lower 2 2 := by
  refine dominated ⟨liftPoint,lift_cont⟩ ⟨radial,radial_cont⟩ ?_ coneBound
  have e : (⟨radial,radial_cont⟩ : C(Cone,Lower)).comp ⟨liftPoint,lift_cont⟩ =
      ContinuousMap.id Lower := ContinuousMap.ext radial_lift
  rw [e]

theorem shellBound : CapHomology.AtMost
    ((CapHomology.chains (TopCat.of Shell)).homology 2) 2 :=
  shellBoundOfBare (bareBoundOfLower lowerBound)

end A2
end FreePlug
