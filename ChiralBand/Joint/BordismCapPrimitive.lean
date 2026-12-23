-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.BordismCapClosed

@[expose] public section

/-! Cap operators for a one-cochain, giving a chain homotopy when the
two-cochain is a coboundary. -/

noncomputable section
namespace Chiral.AW
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Simplicial
open CapHomology CapHomology.Mesh.Universal

variable {T : SSet.{0}} {Y : TopCat.{0}}

def edge3 (z : T _⦋3⦌) : T _⦋1⦌ := T.δ 2 (front3 z)
def edge4 (z : T _⦋4⦌) : T _⦋1⦌ := T.δ 2 (front4 z)
def tail3 (z : T _⦋3⦌) : T _⦋2⦌ := T.δ 0 z
def tail4 (z : T _⦋4⦌) : T _⦋3⦌ := T.δ 0 z

theorem edge3_face (z : T _⦋4⦌) (i : Fin 5) :
    edge3 (T.δ i z) = T.δ (⟨min i.val 2,by omega⟩ : Fin 3) (front4 z) := by
  unfold edge3 front3 front4
  simp only [SimplicialObject.δ,← ConcreteCategory.comp_apply,← Functor.map_comp,
    ← op_comp]
  congr 4
  ext x
  fin_cases i <;> fin_cases x <;> rfl

theorem tail3_face (z : T _⦋4⦌) (i : Fin 5) :
    tail3 (T.δ i z) = T.δ (⟨i.val - 1,by omega⟩ : Fin 4) (tail4 z) := by
  unfold tail3 tail4
  simp only [SimplicialObject.δ,← ConcreteCategory.comp_apply,← Functor.map_comp,
    ← op_comp]
  congr 4
  ext x
  fin_cases i <;> fin_cases x <;> rfl

def primitive3 (b : (chains Y).X 1 ⟶ Q) : (chains Y).X 3 ⟶ (chains Y).X 2 :=
  Sigma.desc (fun z : simplices Y _⦋3⦌ => gen (edge3 z) ≫ b ≫ gen (tail3 z))

def primitive4 (b : (chains Y).X 1 ⟶ Q) : (chains Y).X 4 ⟶ (chains Y).X 3 :=
  Sigma.desc (fun z : simplices Y _⦋4⦌ => gen (edge4 z) ≫ b ≫ gen (tail4 z))

theorem gen_primitive3 (b : (chains Y).X 1 ⟶ Q) (z : simplices Y _⦋3⦌) :
    gen z ≫ primitive3 b = gen (edge3 z) ≫ b ≫ gen (tail3 z) :=
  Sigma.ι_comp_desc (f := fun _ : simplices Y _⦋3⦌ => Q) _ z

theorem gen_primitive4 (b : (chains Y).X 1 ⟶ Q) (z : simplices Y _⦋4⦌) :
    gen z ≫ primitive4 b = gen (edge4 z) ≫ b ≫ gen (tail4 z) :=
  Sigma.ι_comp_desc (f := fun _ : simplices Y _⦋4⦌ => Q) _ z

theorem primitive3_face (b : (chains Y).X 1 ⟶ Q) (z : simplices Y _⦋4⦌) (i : Fin 5) :
    gen ((simplices Y).δ i z) ≫ primitive3 b =
      gen ((simplices Y).δ (⟨min i.val 2,by omega⟩ : Fin 3) (front4 z)) ≫ b ≫
      gen ((simplices Y).δ (⟨i.val - 1,by omega⟩ : Fin 4) (tail4 z)) := by
  rw [gen_primitive3,edge3_face,tail3_face]

end Chiral.AW
