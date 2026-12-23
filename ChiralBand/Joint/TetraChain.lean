-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.TetraMetric
public import ChiralBand.Joint.TetraFaces0
public import ChiralBand.Joint.TetraFaces1
public import ChiralBand.Joint.TetraFaces2
public import ChiralBand.Joint.TetraFaces3

@[expose] public section

noncomputable section
namespace ModHom.Mesh.Tetra
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Simplicial

open Boundary Cuts
def sector (X : TopCat.{0}) (i : Fin 4) : (chains X).X 3 ⟶ (chains X).X 3 :=
  pull X (tet i 0) + pull X (tet i 1) + pull X (tet i 2) - pull X (tet i 3)

def cubes (X : TopCat.{0}) : (chains X).X 3 ⟶ (chains X).X 3 :=
  sector X 0 - sector X 1 + sector X 2 - sector X 3

lemma d_three (X : TopCat.{0}) :
    (chains X).d 3 2 = pull X (δ (n := 2) 0) - pull X (δ (n := 2) 1) +
      pull X (δ (n := 2) 2) - pull X (δ (n := 2) 3) := by
  rw [d_eq X 2]
  simp [Fin.sum_univ_succ,sub_eq_add_neg,add_assoc,face,δ]

/- Coning a midpoint triangle leaves its base on the original face.
The other three faces of the central cone cancel against the corner cones. -/
private lemma base_face (i j : Fin 4) :
    (tet i j).comp (δ 0) = (δ i).comp (tri j) := by
  fin_cases i <;> fin_cases j
  exacts [join000, join010, join020, join030, join100, join110, join120, join130,
    join200, join210, join220, join230, join300, join310, join320, join330]

private lemma central_faces (i : Fin 4) :
    (tet i 3).comp (δ 1) = (tet i 2).comp (δ 3) ∧
    (tet i 3).comp (δ 2) = (tet i 1).comp (δ 2) ∧
    (tet i 3).comp (δ 3) = (tet i 0).comp (δ 1) := by
  fin_cases i
  · exact ⟨join031, join032, join033⟩
  · exact ⟨join131, join132, join133⟩
  · exact ⟨join231, join232, join233⟩
  · exact ⟨join331, join332, join333⟩

/-- The two triangles coned over one subdivided edge of face i.
The indices j and k select its corners, and l selects their common face number. -/
private def side (X : TopCat.{0}) (i j k l : Fin 4) : (chains X).X 3 ⟶ (chains X).X 2 :=
  pull X ((tet i j).comp (δ l)) + pull X ((tet i k).comp (δ l))

private lemma sector_boundary (X : TopCat.{0}) (i : Fin 4) :
    sector X i ≫ (chains X).d 3 2 =
      pull X (δ i) ≫ subdiv.two X - side X i 1 2 1 + side X i 0 2 2 - side X i 0 1 3 := by
  obtain ⟨h₁, h₂, h₃⟩ := central_faces i
  rw [d_three]
  change _ = pull X (δ i) ≫ (pull X (tri 0) + pull X (tri 1) + pull X (tri 2) -
    pull X (tri 3)) - _ + _ - _
  simp only [sector, side, Preadditive.add_comp, Preadditive.sub_comp, Preadditive.comp_add,
    Preadditive.comp_sub, pull_comp, base_face, h₁, h₂, h₃]
  abel

/-- Neighbouring sectors induce the same pair of triangles on their shared side. -/
private lemma shared_sides (X : TopCat.{0}) :
    side X 1 1 2 1 = side X 0 1 2 1 ∧
    side X 2 1 2 1 = side X 0 0 2 2 ∧
    side X 2 0 2 2 = side X 1 0 2 2 ∧
    side X 3 1 2 1 = side X 0 0 1 3 ∧
    side X 3 0 2 2 = side X 1 0 1 3 ∧
    side X 3 0 1 3 = side X 2 0 1 3 := by
  simp only [side, join111, join121, join211, join221, join202, join222, join311, join321,
    join302, join322, join303, join313, and_self]

lemma boundary (X : TopCat.{0}) :
    cubes X ≫ (chains X).d 3 2 = (chains X).d 3 2 ≫ subdiv.two X := by
  obtain ⟨h₀₁, h₀₂, h₁₂, h₀₃, h₁₃, h₂₃⟩ := shared_sides X
  simp only [cubes, Preadditive.add_comp, Preadditive.sub_comp, sector_boundary,
    h₀₁, h₀₂, h₁₂, h₀₃, h₁₃, h₂₃]
  rw [d_three]
  simp only [Preadditive.add_comp, Preadditive.sub_comp]
  abel

lemma natural {X Y : TopCat.{0}} (f : X ⟶ Y) :
    cubes X ≫ (singular.map f).f 3 = (singular.map f).f 3 ≫ cubes Y := by
  simp only [cubes,sector,Preadditive.add_comp,Preadditive.sub_comp,Preadditive.comp_add,
    Preadditive.comp_sub,pull_natural]

lemma mesh (T : Type) [MetricSpace T] (z : S T _⦋3⦌) :
    (S T).ιChainComplex z ≫ cubes (TopCat.of T) ∈ pieces z (3/4) := by
  have hp (i j : Fin 4) :
      (S T).ιChainComplex z ≫ pull (TopCat.of T) (tet i j) ∈ pieces z (3/4) := by
    rw [ι_pull]
    exact Submodule.subset_span ⟨pre (tet i j) z,tet i j,rfl,fun _ => rfl,contract i j⟩
  have h (i : Fin 4) :
      (S T).ιChainComplex z ≫ sector (TopCat.of T) i ∈ pieces z (3/4) := by
    unfold sector
    erw [Preadditive.comp_sub,Preadditive.comp_add,Preadditive.comp_add]
    exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (hp i 0)
      (hp i 1)) (hp i 2)) (hp i 3)
  unfold cubes
  erw [Preadditive.comp_sub,Preadditive.comp_add,Preadditive.comp_sub]
  exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _
    (h 0) (h 1)) (h 2)) (h 3)

end ModHom.Mesh.Tetra
