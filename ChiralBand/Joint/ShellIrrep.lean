-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.GlobalCriterion

@[expose] public section

/-! A nontrivial order-three operator in dimension at most two has the
cyclotomic polynomial as its annihilator. All calculations are rational. -/
noncomputable section
namespace Chiral.ShellRep
open Module
variable {V : Type} [AddCommGroup V] [Module ℚ V] (T : V →ₗ[ℚ] V)

def spanPair (y : V) : (ℚ × ℚ) →ₗ[ℚ] V :=
  (LinearMap.fst ℚ ℚ ℚ).smulRight y + (LinearMap.snd ℚ ℚ ℚ).smulRight (T y)

theorem pair_inj {y : V} (hy : y ≠ 0) (rel : T (T y) = -(y + T y)) :
    Function.Injective (spanPair T y) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨a,b⟩ e
  change a • y + b • T y = 0 at e
  have f := congrArg T e
  rw [map_add,map_smul,map_smul,rel,map_zero] at f
  have k : (a^2 - a*b + b^2) • y = 0 := by
    calc
      _ = (a-b) • (a • y + b • T y) - b • (a • T y + b • -(y + T y)) := by module
      _ = 0 := by rw [e,f,smul_zero,smul_zero,sub_zero]
  have z := (smul_eq_zero.mp k).resolve_right hy
  have a0 : a = 0 := by nlinarith [sq_nonneg (a-b),sq_nonneg b]
  have b0 : b = 0 := by rw [a0] at z; nlinarith
  exact Prod.ext a0 b0

theorem cyclotomic [Module.Finite ℚ V] (small : finrank ℚ V ≤ 2)
    (period : ∀ x, T (T (T x)) = x) (moves : ∃ x, T x ≠ x) :
    finrank ℚ V = 2 ∧ ∀ z, z + T z + T (T z) = 0 := by
  obtain ⟨x,hx⟩ := moves
  let y := T x - x
  have hy : y ≠ 0 := sub_ne_zero.mpr hx
  have rel : T (T y) = -(y + T y) := by
    unfold y
    rw [map_sub,map_sub,period]
    abel
  have hi := pair_inj T hy rel
  have eq : finrank ℚ (ℚ × ℚ) = finrank ℚ V := by
    have hl := LinearMap.finrank_le_finrank_of_injective hi
    simp only [finrank_prod,finrank_self] at hl ⊢
    omega
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp hi
  refine ⟨by rw [← eq,finrank_prod,finrank_self],?_⟩
  intro z
  obtain ⟨⟨a,b⟩,rfl⟩ := onto z
  change a • y + b • T y + T (a • y + b • T y) + T (T (a • y + b • T y)) = 0
  simp only [map_add,map_smul,rel,map_neg]
  module

end Chiral.ShellRep
