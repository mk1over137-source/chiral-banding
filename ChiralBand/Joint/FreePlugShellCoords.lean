-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.FreePlugShellInner

@[expose] public section

/-! Radial identification of the standard sphere with the sextic sphere (`co`).
It commutes with multiplication by ninth roots of unity (`co_smul`).
The cubic invariants on the sextic sphere are treated in FreePlugShellOuter.lean. -/
noncomputable section
namespace FreePlug
open Topology Metric LensTower
open scoped ComplexConjugate
open scoped unitInterval

def sextic (v : V) := ‖v 0‖ ^ 6 + ‖v 1‖ ^ 6

theorem sextic_smul (a : ℂ) (v : V) : sextic (a • v) = ‖a‖ ^ 6 * sextic v := by
  simp [sextic,PiLp.smul_apply,mul_pow,mul_add]

theorem sextic_pos (x : S3) : 0 < sextic x.val := by
  unfold sextic
  by_cases h : x.val 0 = 0
  · have k : x.val 1 ≠ 0 := by
      intro j
      have u := (Puncture.sphere_iff _).mp x.prop
      simp [h,j] at u
    positivity
  · positivity

def factor (x : S3) : ℝ := ((sextic x.val) ^ ((6:ℝ)⁻¹))⁻¹

theorem factor_pos (x : S3) : 0 < factor x := by
  have := sextic_pos x
  unfold factor
  positivity

@[fun_prop] theorem factor_cont : Continuous factor := by
  unfold factor
  apply Continuous.inv₀
  · apply Continuous.rpow_const
    · unfold sextic; fun_prop
    · intro; right; positivity
  · intro x
    have := sextic_pos x
    positivity

theorem factor_pow (x : S3) : factor x ^ 6 * sextic x.val = 1 := by
  have := sextic_pos x
  unfold factor
  rw [inv_pow,← Real.rpow_mul_natCast this.le]
  norm_num [this.ne']

def co (x : S3) : V := (factor x : ℂ) • x.val

theorem co_coord (x : S3) (i : Fin 2) : co x i = (factor x : ℂ)*x.val i := rfl

@[fun_prop] theorem co_cont : Continuous co := by unfold co; fun_prop

theorem sextic_co (x : S3) : sextic (co x) = 1 := by
  rw [co,sextic_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (factor_pos x)]
  exact factor_pow x

theorem norm_co (x : S3) : ‖co x‖ = factor x := by
  rw [co,norm_smul,mem_sphere_zero_iff_norm.mp x.prop,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (factor_pos x)]

theorem co_injective : Function.Injective co := by
  intro x y e
  have h : factor x = factor y := by rw [← norm_co,← norm_co,e]
  unfold co at e
  rw [h] at e
  exact Subtype.ext (smul_right_injective _ (show (factor y : ℂ) ≠ 0 by
    exact_mod_cast (factor_pos y).ne') e)

theorem co_smul (g : G) (x : S3) : co (g • x) = (g.val : ℂ) • co x := by
  have e : factor (g • x) = factor x := by
    change (((sextic ((g.val : ℂ) • x.val)) ^ ((6:ℝ)⁻¹))⁻¹) = _
    rw [sextic_smul,Complex.norm_eq_one_of_mem_rootsOfUnity g.prop,one_pow,one_mul]
    rfl
  unfold co
  rw [e]
  exact smul_comm _ _ _

theorem co_smul_coord (g : G) (x : S3) (i : Fin 2) :
    co (g • x) i = (g.val : ℂ) * co x i := by
  rw [co_smul]; rfl

theorem co_surj (w : V) (e : sextic w = 1) : ∃ x : S3, co x = w := by
  have n : 0 < ‖w‖ := norm_pos_iff.mpr (by intro h; simp [h,sextic] at e)
  let x : S3 := ⟨((‖w‖ : ℂ)⁻¹) • w,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos n,inv_mul_cancel₀ n.ne'])⟩
  have h : ‖w‖ ^ 6 * sextic x.val = 1 := by
    change ‖w‖ ^ 6 * sextic (((‖w‖ : ℂ)⁻¹) • w) = 1
    rw [sextic_smul,e,mul_one,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos n,
      inv_pow,mul_inv_cancel₀ (by positivity)]
  have g : factor x = ‖w‖ := by
    apply (pow_left_inj₀ (factor_pos x).le n.le (by decide : 6 ≠ 0)).mp
    exact mul_right_cancel₀ (sextic_pos x).ne' ((factor_pow x).trans h.symm)
  refine ⟨x,?_⟩
  rw [co,g]
  exact smul_inv_smul₀ (by exact_mod_cast n.ne') _

end FreePlug
