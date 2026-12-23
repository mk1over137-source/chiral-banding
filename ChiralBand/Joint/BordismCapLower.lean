-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.BordismCap

@[expose] public section

/-! Faces and boundary formulas used to cap four-cycles. -/

noncomputable section
namespace Chiral.AW
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Simplicial
open CapHomology CapHomology.Mesh.Universal

variable {T : SSet.{0}} {Y : TopCat.{0}}

def front3 (z : T _⦋3⦌) : T _⦋2⦌ := T.δ 3 z
def back3 (z : T _⦋3⦌) : T _⦋1⦌ := T.δ 0 (T.δ 0 z)
def face4 (z : T _⦋4⦌) : T _⦋3⦌ := T.δ 4 z

theorem front3_face (z : T _⦋4⦌) (i : Fin 5) :
    front3 (T.δ i z) = T.δ (⟨min i.val 3,by omega⟩ : Fin 4) (face4 z) := by
  unfold front3 face4
  simp only [SimplicialObject.δ,← ConcreteCategory.comp_apply,← Functor.map_comp,
    ← op_comp]
  congr 4
  ext x
  fin_cases i <;> fin_cases x <;> rfl

theorem back3_face (z : T _⦋4⦌) (i : Fin 5) :
    back3 (T.δ i z) = T.δ (⟨i.val - 2,by omega⟩ : Fin 3) (back4 z) := by
  unfold back3 back4
  simp only [SimplicialObject.δ,← ConcreteCategory.comp_apply,← Functor.map_comp,
    ← op_comp]
  congr 4
  ext x
  fin_cases i <;> fin_cases x <;> rfl

theorem gen_d2 (z : simplices Y _⦋2⦌) :
    gen z ≫ (chains Y).d 2 1 =
      gen ((simplices Y).δ 0 z) - gen ((simplices Y).δ 1 z) +
      gen ((simplices Y).δ 2 z) := by
  erw [SSet.ιChainComplex_d]
  norm_num [Fin.sum_univ_succ]
  abel

theorem gen_d4 (z : simplices Y _⦋4⦌) :
    gen z ≫ (chains Y).d 4 3 =
      gen ((simplices Y).δ 0 z) - gen ((simplices Y).δ 1 z) +
      gen ((simplices Y).δ 2 z) - gen ((simplices Y).δ 3 z) +
      gen ((simplices Y).δ 4 z) := by
  erw [SSet.ιChainComplex_d]
  norm_num [Fin.sum_univ_succ]
  abel

def cap3 (a : (chains Y).X 2 ⟶ Q) : (chains Y).X 3 ⟶ (chains Y).X 1 :=
  Sigma.desc (fun z : simplices Y _⦋3⦌ => gen (front3 z) ≫ a ≫ gen (back3 z))

theorem gen_cap3 (a : (chains Y).X 2 ⟶ Q) (z : simplices Y _⦋3⦌) :
    gen z ≫ cap3 a = gen (front3 z) ≫ a ≫ gen (back3 z) :=
  Sigma.ι_comp_desc (f := fun _ : simplices Y _⦋3⦌ => Q) _ z

end Chiral.AW
