-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.BordismCapLower

@[expose] public section

/-! Capping a four-cycle with a closed two-cochain gives a two-cycle. -/

noncomputable section
namespace Chiral.AW
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Simplicial
open CapHomology CapHomology.Mesh.Universal

variable {Y : TopCat.{0}}

theorem front4_cocycle (a : (chains Y).X 2 ⟶ Q) (ha : (chains Y).d 3 2 ≫ a = 0)
    (z : simplices Y _⦋4⦌) :
    gen ((simplices Y).δ 0 (face4 z)) ≫ a - gen ((simplices Y).δ 1 (face4 z)) ≫ a +
      gen ((simplices Y).δ 2 (face4 z)) ≫ a = gen (front4 z) ≫ a := by
  have e : (gen (face4 z) ≫ (chains Y).d 3 2) ≫ a = 0 := by
    rw [Category.assoc,ha,Limits.comp_zero]
  rw [gen_d3,Preadditive.sub_comp,Preadditive.add_comp,Preadditive.sub_comp] at e
  exact sub_eq_zero.mp e

theorem cap3_face (a : (chains Y).X 2 ⟶ Q) (z : simplices Y _⦋4⦌) (i : Fin 5) :
    gen ((simplices Y).δ i z) ≫ cap3 a =
      gen ((simplices Y).δ (⟨min i.val 3,by omega⟩ : Fin 4) (face4 z)) ≫ a ≫
      gen ((simplices Y).δ (⟨i.val - 2,by omega⟩ : Fin 3) (back4 z)) := by
  rw [gen_cap3,front3_face,back3_face]

theorem cap_boundary4 (a : (chains Y).X 2 ⟶ Q) (ha : (chains Y).d 3 2 ≫ a = 0) :
    cap4 a ≫ (chains Y).d 2 1 = (chains Y).d 4 3 ≫ cap3 a := by
  apply gen_ext
  intro z
  rw [← Category.assoc,gen_cap4,← Category.assoc (gen z),gen_d4,Category.assoc,Category.assoc,
    gen_d2]
  simp only [Preadditive.add_comp,Preadditive.sub_comp,Preadditive.comp_add,
    Preadditive.comp_sub,cap3_face]
  have e := congrArg (fun f => f ≫ gen ((simplices Y).δ 0 (back4 z))) (front4_cocycle a ha z)
  simp only [Preadditive.add_comp,Preadditive.sub_comp,Category.assoc] at e
  erw [e]
  rfl

theorem cap4_closed (z : Q ⟶ (chains Y).X 4) (hz : z ≫ (chains Y).d 4 3 = 0)
    (a : (chains Y).X 2 ⟶ Q) (ha : (chains Y).d 3 2 ≫ a = 0) :
    (z ≫ cap4 a) ≫ (chains Y).d 2 1 = 0 := by
  rw [Category.assoc,cap_boundary4 a ha,← Category.assoc,hz,Limits.zero_comp]

theorem cap4_sub (a b : (chains Y).X 2 ⟶ Q) : cap4 (a - b) = cap4 a - cap4 b := by
  apply gen_ext
  intro z
  rw [gen_cap4,Preadditive.comp_sub,gen_cap4,gen_cap4,
    Preadditive.sub_comp,Preadditive.comp_sub]

end Chiral.AW
