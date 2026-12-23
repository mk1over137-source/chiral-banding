-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.BordismCapDefs

@[expose] public section

/-! Boundary identity for the degree-two cap product on rational singular
five-chains. The cocycle identity on the first tetrahedral face combines
the first three summands of the alternating boundary. -/

noncomputable section
namespace Chiral.AW
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Simplicial
open CapHomology CapHomology.Mesh.Universal

variable {Y : TopCat.{0}}

theorem gen_d3 (z : simplices Y _⦋3⦌) :
    gen z ≫ (chains Y).d 3 2 =
      gen ((simplices Y).δ 0 z) - gen ((simplices Y).δ 1 z) +
      gen ((simplices Y).δ 2 z) - gen ((simplices Y).δ 3 z) := by
  erw [SSet.ιChainComplex_d]
  norm_num [Fin.sum_univ_succ]
  abel

theorem gen_d5 (z : simplices Y _⦋5⦌) :
    gen z ≫ (chains Y).d 5 4 =
      gen ((simplices Y).δ 0 z) - gen ((simplices Y).δ 1 z) +
      gen ((simplices Y).δ 2 z) - gen ((simplices Y).δ 3 z) +
      gen ((simplices Y).δ 4 z) - gen ((simplices Y).δ 5 z) := by
  erw [SSet.ιChainComplex_d]
  norm_num [Fin.sum_univ_succ]
  abel

theorem front_cocycle (a : (chains Y).X 2 ⟶ Q) (ha : (chains Y).d 3 2 ≫ a = 0)
    (z : simplices Y _⦋5⦌) :
    gen ((simplices Y).δ 0 (first z)) ≫ a - gen ((simplices Y).δ 1 (first z)) ≫ a +
      gen ((simplices Y).δ 2 (first z)) ≫ a = gen (front5 z) ≫ a := by
  have e : (gen (first z) ≫ (chains Y).d 3 2) ≫ a = 0 := by
    rw [Category.assoc,ha,Limits.comp_zero]
  rw [gen_d3,Preadditive.sub_comp,Preadditive.add_comp,Preadditive.sub_comp] at e
  exact sub_eq_zero.mp e

theorem cap4_face (a : (chains Y).X 2 ⟶ Q) (z : simplices Y _⦋5⦌) (i : Fin 6) :
    gen ((simplices Y).δ i z) ≫ cap4 a =
      gen ((simplices Y).δ (⟨min i.val 3,by omega⟩ : Fin 4) (first z)) ≫ a ≫
      gen ((simplices Y).δ (⟨i.val - 2,by omega⟩ : Fin 4) (back5 z)) := by
  rw [gen_cap4,front_face,back_face]

theorem cap_boundary (a : (chains Y).X 2 ⟶ Q) (ha : (chains Y).d 3 2 ≫ a = 0) :
    cap5 a ≫ (chains Y).d 3 2 = (chains Y).d 5 4 ≫ cap4 a := by
  apply gen_ext
  intro z
  rw [← Category.assoc,gen_cap5,← Category.assoc (gen z),gen_d5,Category.assoc,Category.assoc,
    gen_d3]
  simp only [Preadditive.add_comp,Preadditive.sub_comp,Preadditive.comp_add,
    Preadditive.comp_sub,cap4_face]
  have e := congrArg (fun f => f ≫ gen ((simplices Y).δ 0 (back5 z))) (front_cocycle a ha z)
  simp only [Preadditive.add_comp,Preadditive.sub_comp,Category.assoc] at e
  erw [e]
  rfl

end Chiral.AW
