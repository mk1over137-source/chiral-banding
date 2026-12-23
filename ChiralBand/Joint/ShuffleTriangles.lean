-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.ShufflePaths
public import ChiralBand.Joint.ShuffleNormal

@[expose] public section

/-! Front triangles of the six shuffles and the two surviving back triangles. -/
noncomputable section
namespace Chiral.Shuffle
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Simplicial
open CapHomology CapHomology.Mesh.Universal AW Relative LocalForm
variable {X : Type} [TopologicalSpace X]

theorem front01222 (x : S X 2) :
    front4 (pre w01222 x) =
      x := by
  refine Eq.trans ?_ (pre_id x)
  simp only [front4,pre,SimplicialObject.δ,← ConcreteCategory.comp_apply,
    ← Functor.map_comp,← op_comp]
  congr 4
  ext i
  fin_cases i <;> rfl

theorem front01122 (x : S X 2) :
    front4 (pre w01122 x) =
      pre (SimplexCategory.σ 1) (face 2 x) := by
  simp only [front4,face,pre,SimplicialObject.δ,← ConcreteCategory.comp_apply,
    ← Functor.map_comp,← op_comp]
  congr 4
  ext i
  fin_cases i <;> rfl

theorem front01112 (x : S X 2) :
    front4 (pre w01112 x) =
      pre (SimplexCategory.σ 1) (face 2 x) := by
  simp only [front4,face,pre,SimplicialObject.δ,← ConcreteCategory.comp_apply,
    ← Functor.map_comp,← op_comp]
  congr 4
  ext i
  fin_cases i <;> rfl

theorem front00122 (x : S X 2) :
    front4 (pre w00122 x) =
      pre (SimplexCategory.σ 0) (face 2 x) := by
  simp only [front4,face,pre,SimplicialObject.δ,← ConcreteCategory.comp_apply,
    ← Functor.map_comp,← op_comp]
  congr 4
  ext i
  fin_cases i <;> rfl

theorem front00112 (x : S X 2) :
    front4 (pre w00112 x) =
      pre (SimplexCategory.σ 0) (face 2 x) := by
  simp only [front4,face,pre,SimplicialObject.δ,← ConcreteCategory.comp_apply,
    ← Functor.map_comp,← op_comp]
  congr 4
  ext i
  fin_cases i <;> rfl

theorem front00012 (x : S X 2) :
    front4 (pre w00012 x) =
      pre (SimplexCategory.σ 0) (pre (SimplexCategory.σ 0) (face 1 (face 2 x))) := by
  simp only [front4,face,pre,SimplicialObject.δ,← ConcreteCategory.comp_apply,
    ← Functor.map_comp,← op_comp]
  congr 4
  ext i
  fin_cases i <;> rfl

theorem back01222 (x : S X 2) :
    back4 (pre w01222 x) =
      pre (SimplexCategory.σ 0) (pre (SimplexCategory.σ 0) (face 0 (face 0 x))) := by
  simp only [back4,face,pre,SimplicialObject.δ,← ConcreteCategory.comp_apply,
    ← Functor.map_comp,← op_comp]
  congr 4
  ext i
  fin_cases i <;> rfl

theorem back00012 (x : S X 2) :
    back4 (pre w00012 x) =
      x := by
  refine Eq.trans ?_ (pre_id x)
  simp only [back4,pre,SimplicialObject.δ,← ConcreteCategory.comp_apply,
    ← Functor.map_comp,← op_comp]
  congr 4

end Chiral.Shuffle
