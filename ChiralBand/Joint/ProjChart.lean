-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PinchLine
public import ChiralBand.Joint.PlaneAction

@[expose] public section

/-! Normalized homogeneous coordinates. `raw` sends a pair (z₁,z₂) to the vector
(z₁ - 1, z₂, 1), rescaled by `scale` so that its squared length is five. -/
noncomputable section
namespace Chiral.Pinch.Proj
open FreePlug PlanePatch Topology
open scoped ComplexConjugate

def amount (z : Pair) : ℝ := ‖z.1-1‖^2 + ‖z.2‖^2 + 1

theorem amount_pos (z : Pair) : 0 < amount z := by unfold amount; positivity

def scale (z : Pair) := Real.sqrt (5 / amount z)

theorem scale_pos (z : Pair) : 0 < scale z :=
  Real.sqrt_pos.mpr (div_pos (by norm_num) (amount_pos z))

def raw (z : Pair) : F := ![(scale z : ℂ)*(z.1-1),(scale z : ℂ)*z.2,(scale z : ℂ)]

theorem length_raw (z : Pair) : ∑ i, ‖raw z i‖ ^ 2 = 5 := by
  have e : (scale z)^2 = 5 / amount z :=
    Real.sq_sqrt (div_pos (by norm_num) (amount_pos z)).le
  calc
    _ = (scale z)^2 * amount z := by
      simp [raw,Fin.sum_univ_three,Complex.norm_real,
        Real.norm_of_nonneg (scale_pos z).le,amount]
      ring
    _ = 5 := by rw [e,div_mul_cancel₀ _ (amount_pos z).ne']

theorem continuous_raw : Continuous raw := by
  have h : Continuous scale := Real.continuous_sqrt.comp
    (continuous_const.div (show Continuous amount by unfold amount; fun_prop)
      (fun z => (amount_pos z).ne'))
  apply continuous_pi
  intro i
  fin_cases i <;> simp only [raw] <;> fun_prop

end Chiral.Pinch.Proj
