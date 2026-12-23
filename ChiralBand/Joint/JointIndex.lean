-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.LinkManifold

@[expose] public section

/-! Multiplying a fourth class by a rational number r multiplies its quadratic form by r
(`form_scale`). For r > 0 the signature does not change (`signature_positive`). -/
noncomputable section
namespace Chiral.Joint
open Module Relative Cap Links QuadraticForm LensTower.Cyclic
open CapHomology hiding Deck

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem form_scale (u : H4 X) (r : ℚ) (x : LocalForm.Dual X) :
    formOf (r • u) x = r * formOf u x := by
  change x (capH4 X (r • u) x) = r * x (capH4 X u x)
  rw [map_smul,LinearMap.smul_apply,map_smul,smul_eq_mul]

theorem signature_positive [FiniteDimensional ℚ (H2 X)] (u : H4 X) {r : ℚ} (hr : 0 < r) :
    signature (r • u) = signature u := by
  have p : sigPos (formOf (r • u)) = sigPos (formOf u) := by
    apply le_antisymm
    · apply pos_mono _ _ LinearMap.id
      intro x h
      rw [form_scale] at h
      exact pos_of_mul_pos_right h hr.le
    · apply pos_mono _ _ LinearMap.id
      intro x h
      rw [form_scale]
      exact mul_pos hr h
  have n : sigPos (-formOf (r • u)) = sigPos (-formOf u) := by
    apply le_antisymm
    · apply pos_mono _ _ LinearMap.id
      intro x h
      change 0 < -formOf (r • u) x at h
      rw [form_scale,← mul_neg] at h
      exact pos_of_mul_pos_right h hr.le
    · apply pos_mono _ _ LinearMap.id
      intro x h
      change 0 < -formOf (r • u) x
      rw [form_scale,← mul_neg]
      exact mul_pos hr h
  simp only [sigPos_neg] at n
  rw [signature,signature,p,n]

end Chiral.Joint
