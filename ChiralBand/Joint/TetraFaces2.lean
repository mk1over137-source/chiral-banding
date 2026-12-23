-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.TetraCoords

@[expose] public section

noncomputable section
namespace ModHom.Mesh.Tetra
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Simplicial

lemma join200 : (tet 2 0).comp (δ 0) = (δ 2).comp (tri 0) := by
  apply ContinuousMap.ext
  intro x
  apply Convexity.StdSimplex.ext_weights
  intro l
  fin_cases l <;> simp [co20, face0, face2, tr0]

lemma join202 : (tet 2 0).comp (δ 2) = (tet 1 0).comp (δ 2) := by
  apply ContinuousMap.ext
  intro x
  apply Convexity.StdSimplex.ext_weights
  intro l
  fin_cases l <;> simp [co20, face2, co10]

lemma join210 : (tet 2 1).comp (δ 0) = (δ 2).comp (tri 1) := by
  apply ContinuousMap.ext
  intro x
  apply Convexity.StdSimplex.ext_weights
  intro l
  fin_cases l <;> simp [co21, face0, face2, tr1]

lemma join211 : (tet 2 1).comp (δ 1) = (tet 0 0).comp (δ 2) := by
  apply ContinuousMap.ext
  intro x
  apply Convexity.StdSimplex.ext_weights
  intro l
  fin_cases l <;> simp [co21, face1, co00, face2]

lemma join220 : (tet 2 2).comp (δ 0) = (δ 2).comp (tri 2) := by
  apply ContinuousMap.ext
  intro x
  apply Convexity.StdSimplex.ext_weights
  intro l
  fin_cases l <;> simp [co22, face0, face2, tr2]

lemma join221 : (tet 2 2).comp (δ 1) = (tet 0 2).comp (δ 2) := by
  apply ContinuousMap.ext
  intro x
  apply Convexity.StdSimplex.ext_weights
  intro l
  fin_cases l <;> simp [co22, face1, co02, face2]

lemma join222 : (tet 2 2).comp (δ 2) = (tet 1 2).comp (δ 2) := by
  apply ContinuousMap.ext
  intro x
  apply Convexity.StdSimplex.ext_weights
  intro l
  fin_cases l <;> simp [co22, face2, co12]

lemma join230 : (tet 2 3).comp (δ 0) = (δ 2).comp (tri 3) := by
  apply ContinuousMap.ext
  intro x
  apply Convexity.StdSimplex.ext_weights
  intro l
  fin_cases l <;> simp [co23, face0, face2, tr3]

lemma join231 : (tet 2 3).comp (δ 1) = (tet 2 2).comp (δ 3) := by
  apply ContinuousMap.ext
  intro x
  apply Convexity.StdSimplex.ext_weights
  intro l
  have h : x.weights 0 + x.weights 1 + x.weights 2 = 1 := by
    have h := x.total_of_fintype
    rwa [Fin.sum_univ_three] at h
  fin_cases l <;> simp [co23, face1, co22, face3] <;> linarith!

lemma join232 : (tet 2 3).comp (δ 2) = (tet 2 1).comp (δ 2) := by
  apply ContinuousMap.ext
  intro x
  apply Convexity.StdSimplex.ext_weights
  intro l
  have h : x.weights 0 + x.weights 1 + x.weights 2 = 1 := by
    have h := x.total_of_fintype
    rwa [Fin.sum_univ_three] at h
  fin_cases l <;> simp [co23, face2, co21] <;> linarith!

lemma join233 : (tet 2 3).comp (δ 3) = (tet 2 0).comp (δ 1) := by
  apply ContinuousMap.ext
  intro x
  apply Convexity.StdSimplex.ext_weights
  intro l
  have h : x.weights 0 + x.weights 1 + x.weights 2 = 1 := by
    have h := x.total_of_fintype
    rwa [Fin.sum_univ_three] at h
  fin_cases l <;> simp [co23, face3, co20, face1] <;> linarith!

end ModHom.Mesh.Tetra
