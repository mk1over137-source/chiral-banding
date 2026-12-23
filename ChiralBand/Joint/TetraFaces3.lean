-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.TetraCoords

@[expose] public section

noncomputable section
namespace ModHom.Mesh.Tetra
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Simplicial

lemma join300 : (tet 3 0).comp (δ 0) = (δ 3).comp (tri 0) := by
  apply ContinuousMap.ext
  intro x
  apply Convexity.StdSimplex.ext_weights
  intro l
  fin_cases l <;> simp [co30, face0, face3, tr0]

lemma join302 : (tet 3 0).comp (δ 2) = (tet 1 0).comp (δ 3) := by
  apply ContinuousMap.ext
  intro x
  apply Convexity.StdSimplex.ext_weights
  intro l
  fin_cases l <;> simp [co30, face2, co10, face3]

lemma join303 : (tet 3 0).comp (δ 3) = (tet 2 0).comp (δ 3) := by
  apply ContinuousMap.ext
  intro x
  apply Convexity.StdSimplex.ext_weights
  intro l
  fin_cases l <;> simp [co30, face3, co20]

lemma join310 : (tet 3 1).comp (δ 0) = (δ 3).comp (tri 1) := by
  apply ContinuousMap.ext
  intro x
  apply Convexity.StdSimplex.ext_weights
  intro l
  fin_cases l <;> simp [co31, face0, face3, tr1]

lemma join311 : (tet 3 1).comp (δ 1) = (tet 0 0).comp (δ 3) := by
  apply ContinuousMap.ext
  intro x
  apply Convexity.StdSimplex.ext_weights
  intro l
  fin_cases l <;> simp [co31, face1, co00, face3]

lemma join313 : (tet 3 1).comp (δ 3) = (tet 2 1).comp (δ 3) := by
  apply ContinuousMap.ext
  intro x
  apply Convexity.StdSimplex.ext_weights
  intro l
  fin_cases l <;> simp [co31, face3, co21]

lemma join320 : (tet 3 2).comp (δ 0) = (δ 3).comp (tri 2) := by
  apply ContinuousMap.ext
  intro x
  apply Convexity.StdSimplex.ext_weights
  intro l
  fin_cases l <;> simp [co32, face0, face3, tr2]

lemma join321 : (tet 3 2).comp (δ 1) = (tet 0 1).comp (δ 3) := by
  apply ContinuousMap.ext
  intro x
  apply Convexity.StdSimplex.ext_weights
  intro l
  fin_cases l <;> simp [co32, face1, co01, face3]

lemma join322 : (tet 3 2).comp (δ 2) = (tet 1 1).comp (δ 3) := by
  apply ContinuousMap.ext
  intro x
  apply Convexity.StdSimplex.ext_weights
  intro l
  fin_cases l <;> simp [co32, face2, co11, face3]

lemma join330 : (tet 3 3).comp (δ 0) = (δ 3).comp (tri 3) := by
  apply ContinuousMap.ext
  intro x
  apply Convexity.StdSimplex.ext_weights
  intro l
  fin_cases l <;> simp [co33, face0, face3, tr3]

lemma join331 : (tet 3 3).comp (δ 1) = (tet 3 2).comp (δ 3) := by
  apply ContinuousMap.ext
  intro x
  apply Convexity.StdSimplex.ext_weights
  intro l
  have h : x.weights 0 + x.weights 1 + x.weights 2 = 1 := by
    have h := x.total_of_fintype
    rwa [Fin.sum_univ_three] at h
  fin_cases l <;> simp [co33, face1, co32, face3] <;> linarith!

lemma join332 : (tet 3 3).comp (δ 2) = (tet 3 1).comp (δ 2) := by
  apply ContinuousMap.ext
  intro x
  apply Convexity.StdSimplex.ext_weights
  intro l
  have h : x.weights 0 + x.weights 1 + x.weights 2 = 1 := by
    have h := x.total_of_fintype
    rwa [Fin.sum_univ_three] at h
  fin_cases l <;> simp [co33, face2, co31] <;> linarith!

lemma join333 : (tet 3 3).comp (δ 3) = (tet 3 0).comp (δ 1) := by
  apply ContinuousMap.ext
  intro x
  apply Convexity.StdSimplex.ext_weights
  intro l
  have h : x.weights 0 + x.weights 1 + x.weights 2 = 1 := by
    have h := x.total_of_fintype
    rwa [Fin.sum_univ_three] at h
  fin_cases l <;> simp [co33, face3, co30, face1] <;> linarith!

end ModHom.Mesh.Tetra
