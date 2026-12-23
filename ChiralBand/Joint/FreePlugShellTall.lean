-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.FreePlugShellCone

@[expose] public section

/-! Normalize the positive real parameter a in z³ = a + uv. The factors
for (u,v) and z are √a and ∛a respectively. -/
noncomputable section
namespace FreePlug
open Topology Metric LensTower
open scoped ComplexConjugate
open scoped unitInterval
namespace A2
open Filter

def cbrt (a : ℝ) : ℂ := ↑(a ^ ((3 : ℝ)⁻¹))

@[fun_prop] theorem cbrt_cont : Continuous cbrt :=
  Complex.continuous_ofReal.comp (Real.continuous_rpow_const (by positivity))

theorem cbrt_pow {a : ℝ} (h : 0 ≤ a) : cbrt a ^ 3 = (a : ℂ) := by
  rw [cbrt,← Complex.ofReal_pow,← Real.rpow_mul_natCast h]
  norm_num

theorem cbrt_ne {a : ℝ} (h : 0 < a) : cbrt a ≠ 0 := by
  intro e
  have k := cbrt_pow h.le
  rw [e,zero_pow (by decide)] at k
  exact h.ne' (by exact_mod_cast k.symm)

theorem sqrt_ne {a : ℝ} (h : 0 < a) : (Real.sqrt a : ℂ) ≠ 0 :=
  by exact_mod_cast (Real.sqrt_pos.mpr h).ne'

theorem sqrt_pow {a : ℝ} (h : 0 ≤ a) : (Real.sqrt a : ℂ) ^ 2 = (a : ℂ) := by
  rw [← Complex.ofReal_pow,Real.sq_sqrt h]

abbrev Pos := ↥(Set.Ioi (0:ℝ))

def expand (p : X × Pos) : Tall := by
  let a := p.2.val
  have h : 0 < a := p.2.prop
  refine ⟨⟨((Real.sqrt a : ℂ) • p.1.val.1,a,cbrt a*p.1.val.2),
    smul_ne_zero (sqrt_ne h) p.1.prop.1,h.le,?_⟩,h⟩
  change (cbrt a * z p.1)^3 = (a : ℂ) +
    ((Real.sqrt a : ℂ) * u p.1) * ((Real.sqrt a : ℂ) * v p.1)
  rw [mul_pow,cbrt_pow h.le,mul_mul_mul_comm (Real.sqrt a : ℂ) (u p.1),
    ← sq,sqrt_pow h.le,show u p.1 * v p.1 = z p.1 ^ 3 - 1 from p.1.prop.2]
  ring

def shrink (p : Tall) : X × Pos := by
  let a := p.val.val.2.1
  have h : 0 < a := p.prop
  refine (⟨(((Real.sqrt a : ℂ)⁻¹) • p.val.val.1,p.val.val.2.2 / cbrt a),
    smul_ne_zero (inv_ne_zero (sqrt_ne h)) p.val.prop.1,?_⟩, ⟨a,h⟩)
  change (Real.sqrt a : ℂ)⁻¹ * p.val.val.1 0 * ((Real.sqrt a : ℂ)⁻¹ * p.val.val.1 1) =
    (p.val.val.2.2 / cbrt a) ^ 3 - 1
  rw [div_pow,cbrt_pow h.le,p.val.prop.2.2,mul_mul_mul_comm,← sq,inv_pow,sqrt_pow h.le]
  change (a : ℂ)⁻¹ * _ = ((a : ℂ) + _) / (a : ℂ) - 1
  have e : (a : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  rw [add_div,div_self e,add_sub_cancel_left,div_eq_inv_mul]

def tallHomeo : Tall ≃ₜ X × Pos where
  toFun := shrink
  invFun := expand
  continuous_toFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      apply Continuous.prodMk
      · exact (Continuous.inv₀ (by fun_prop)
          (fun p : Tall => sqrt_ne (show 0 < p.val.val.2.1 from p.prop))).smul (by fun_prop)
      · exact Continuous.div (by fun_prop) (by fun_prop)
          (fun p : Tall => cbrt_ne (show 0 < p.val.val.2.1 from p.prop))
    · fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    fun_prop
  left_inv p := by
    let a := p.val.val.2.1
    have h : 0 < a := p.prop
    refine Subtype.ext (Subtype.ext (Prod.ext ?_ (Prod.ext rfl ?_)))
    · exact smul_inv_smul₀ (sqrt_ne h) _
    · exact mul_div_cancel₀ _ (cbrt_ne h)
  right_inv p := by
    let a := p.2.val
    have h : 0 < a := p.2.prop
    exact Prod.ext (Subtype.ext (Prod.ext (inv_smul_smul₀ (sqrt_ne h) _)
      (mul_div_cancel_left₀ _ (cbrt_ne h)))) rfl

theorem coneBound : rankAt Cone 2 2 := by
  have : ContractibleSpace Pos :=
    (convex_Ioi (0 : ℝ)).contractibleSpace ⟨1, by simp⟩
  exact coneBoundOfTall (affineBound.transport (CapHomology.homologyIso
    (tallHomeo.toHomotopyEquiv.trans (contractRight _ _)) 2))

end A2
end FreePlug
