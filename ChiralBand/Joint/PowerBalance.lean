-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PowerCompare
public import ChiralBand.Joint.VanSquare
public import ChiralBand.Joint.LowerOuter

@[expose] public section

noncomputable section
namespace FreePlug.Power
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology
open LensTower Chiral.Relative Chiral.Orient Detect
open scoped ComplexConjugate unitInterval

def readBase : C(Shell,S3) := ⟨fun x => x.val.1,by fun_prop⟩

theorem actual (x : H3 S3) :
    pushThree (outer.comp Van.quotient3) x =
      ∑ i : Fin 3, pushThree (inner i) ((3:ℕ) • pushThree mirror x) := by
  obtain ⟨y,hy⟩ := outer_sum (pushThree Van.quotient3 x)
  rw [push_comp] at hy
  have k := congrArg (pushThree readBase) hy
  rw [map_sum,push_comp,show readBase.comp (outer.comp Van.quotient3) = third from rfl,cubic_degree] at k
  have k' (i : Fin 3) : pushThree readBase (pushThree (inner i) y) = y := by
    rw [push_comp,show readBase.comp (inner i) = ContinuousMap.id S3 from rfl]
    have e : TopCat.ofHom (ContinuousMap.id S3) = 𝟙 _ := rfl
    unfold pushThree inc
    rw [e,singular.map_id,homologyMap_id]
    rfl
  simp only [k',Finset.sum_const,Finset.card_univ,Fintype.card_fin,LinearMap.smul_apply] at k
  change (9 : ℕ) • pushThree mirror x = (3:ℕ) • y at k
  rw [← Nat.cast_smul_eq_nsmul ℚ,← Nat.cast_smul_eq_nsmul ℚ] at k
  norm_num at k
  have e : y = (3:ℕ) • pushThree mirror x := by
    calc
      y = (1/3:ℚ) • ((3:ℚ) • y) := by module
      _ = _ := by rw [← k,← Nat.cast_smul_eq_nsmul ℚ]; norm_num; module
  rw [hy,e]

end FreePlug.Power
