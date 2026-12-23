-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PowerSextic

@[expose] public section

noncomputable section
namespace FreePlug.Power
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology
open LensTower Chiral.Relative Chiral.Orient Detect
open scoped ComplexConjugate unitInterval

theorem double_degree : pushThree Van.doubleMap = (2:ℕ) • pushThree mirror := by
  exact power false a b a_norm 2 (fun w e => norm_ne_zero_iff.mp
    ((a_norm w e).trans_ne one_ne_zero)) (nz 2)

def third : C(S3,S3) := ⟨cubicPair,cubicPair_cont⟩

theorem cubic_eq : third = wrap true (b^3) (a^3) (nz' 3) := by
  apply ContinuousMap.ext
  intro w
  apply Subtype.ext
  change (cubicPair w).val = ‖(cubicPair w).val‖⁻¹ • (cubicPair w).val
  rw [mem_sphere_zero_iff_norm.mp (cubicPair w).prop,inv_one,one_smul]

theorem cubic_degree : pushThree third = (9:ℕ) • pushThree mirror := by
  have h1 := power false a b a_norm 3 (fun w e => norm_ne_zero_iff.mp
    ((a_norm w e).trans_ne one_ne_zero)) (nz 3)
  rw [cubic_eq,power true b (a^3) b_norm 3 (fun w e => norm_ne_zero_iff.mp
    ((b_norm w e).trans_ne one_ne_zero)) (nz' 3)]
  change (3:ℕ) • pushThree (wrap false (a^3) b (nz 3)) = _
  rw [h1,smul_smul]
  rfl

end FreePlug.Power
