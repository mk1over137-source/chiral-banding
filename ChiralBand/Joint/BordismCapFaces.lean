-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.CapMeshNatural

@[expose] public section

/-! Ordered faces in the Alexander–Whitney formula on a 5-simplex. -/

noncomputable section
namespace Chiral.AW
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Simplicial
open CapHomology CapHomology.Mesh.Universal

variable {T : SSet.{0}}

def front4 (z : T _⦋4⦌) : T _⦋2⦌ := T.δ 3 (T.δ 4 z)
def back4 (z : T _⦋4⦌) : T _⦋2⦌ := T.δ 0 (T.δ 0 z)
def first (z : T _⦋5⦌) : T _⦋3⦌ := T.δ 4 (T.δ 5 z)
def front5 (z : T _⦋5⦌) : T _⦋2⦌ := T.δ 3 (first z)
def back5 (z : T _⦋5⦌) : T _⦋3⦌ := T.δ 0 (T.δ 0 z)

theorem front_face (z : T _⦋5⦌) (i : Fin 6) :
    front4 (T.δ i z) = T.δ (⟨min i.val 3,by omega⟩ : Fin 4) (first z) := by
  unfold front4 first
  simp only [SimplicialObject.δ,← ConcreteCategory.comp_apply,← Functor.map_comp,
    ← op_comp]
  congr 4
  ext x
  fin_cases i <;> fin_cases x <;> rfl

theorem back_face (z : T _⦋5⦌) (i : Fin 6) :
    back4 (T.δ i z) = T.δ (⟨i.val - 2,by omega⟩ : Fin 4) (back5 z) := by
  unfold back4 back5
  simp only [SimplicialObject.δ,← ConcreteCategory.comp_apply,← Functor.map_comp,
    ← op_comp]
  congr 4
  ext x
  fin_cases i <;> fin_cases x <;> rfl

end Chiral.AW
