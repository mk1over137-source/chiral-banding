-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PunctureMove

@[expose] public section

noncomputable section
namespace FreePlug
open Topology Metric LensTower
open scoped ComplexConjugate

def root (h : H) : ℂ := h.val.val

theorem root_cube (h : H) : root h ^ 3 = 1 := by
  have e : root h ^ (↑(3 : ℕ+) : ℕ) = 1 := (mem_rootsOfUnity' _ _).mp h.prop
  exact e

theorem root_unit (h : H) : ‖root h‖ = 1 :=
  Complex.norm_eq_one_of_mem_rootsOfUnity h.val.prop

def rootCircle (h : H) : Circle := ⟨root h,mem_sphere_zero_iff_norm.mpr (root_unit _)⟩

theorem root_conj (h : H) : conj (root h) = root h ^ 2 := by
  apply mul_left_cancel₀ (show root h ≠ 0 from Units.ne_zero h.val.val)
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,root_unit,one_pow,Complex.ofReal_one,
    ← pow_succ',root_cube]

theorem root_inj : Function.Injective root :=
  fun _ _ e => Subtype.ext (Subtype.ext (Units.ext e))

theorem root_mul (h k : H) : root (h*k) = root h*root k := rfl
theorem root_one : root 1 = 1 := rfl

def twist (h : H) (x : S3) : S3 :=
  ⟨!₂[root h * x.val 0,root h ^ 2 * x.val 1],(Puncture.sphere_iff _).mpr (by
    change ‖root h * x.val 0‖ ^ 2 + ‖root h ^ 2 * x.val 1‖ ^ 2 = 1
    simp only [norm_mul,norm_pow,root_unit,one_pow,one_mul]
    exact (Puncture.sphere_iff x.val).mp x.prop)⟩

theorem twist_left (h : H) (x : S3) : (twist h x).val 0 = root h * x.val 0 := rfl
theorem twist_right (h : H) (x : S3) : (twist h x).val 1 = root h ^ 2 * x.val 1 := rfl
end FreePlug
