-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.TetraCoords

@[expose] public section

noncomputable section
namespace ModHom.Mesh.Tetra
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Simplicial

lemma join100 : (tet 1 0).comp (δ 0) = (δ 1).comp (tri 0) := by
  apply ContinuousMap.ext
  intro x
  apply Convexity.StdSimplex.ext_weights
  intro l
  fin_cases l <;> simp [co10, face0, face1, tr0]

lemma join110 : (tet 1 1).comp (δ 0) = (δ 1).comp (tri 1) := by
  apply ContinuousMap.ext
  intro x
  apply Convexity.StdSimplex.ext_weights
  intro l
  fin_cases l <;> simp [co11, face0, face1, tr1]

lemma join111 : (tet 1 1).comp (δ 1) = (tet 0 1).comp (δ 1) := by
  apply ContinuousMap.ext
  intro x
  apply Convexity.StdSimplex.ext_weights
  intro l
  fin_cases l <;> simp [co11, face1, co01]

lemma join120 : (tet 1 2).comp (δ 0) = (δ 1).comp (tri 2) := by
  apply ContinuousMap.ext
  intro x
  apply Convexity.StdSimplex.ext_weights
  intro l
  fin_cases l <;> simp [co12, face0, face1, tr2]

lemma join121 : (tet 1 2).comp (δ 1) = (tet 0 2).comp (δ 1) := by
  apply ContinuousMap.ext
  intro x
  apply Convexity.StdSimplex.ext_weights
  intro l
  fin_cases l <;> simp [co12, face1, co02]

lemma join130 : (tet 1 3).comp (δ 0) = (δ 1).comp (tri 3) := by
  apply ContinuousMap.ext
  intro x
  apply Convexity.StdSimplex.ext_weights
  intro l
  fin_cases l <;> simp [co13, face0, face1, tr3]

lemma join131 : (tet 1 3).comp (δ 1) = (tet 1 2).comp (δ 3) := by
  apply ContinuousMap.ext
  intro x
  apply Convexity.StdSimplex.ext_weights
  intro l
  have h : x.weights 0 + x.weights 1 + x.weights 2 = 1 := by
    have h := x.total_of_fintype
    rwa [Fin.sum_univ_three] at h
  fin_cases l <;> simp [co13, face1, co12, face3] <;> linarith!

lemma join132 : (tet 1 3).comp (δ 2) = (tet 1 1).comp (δ 2) := by
  apply ContinuousMap.ext
  intro x
  apply Convexity.StdSimplex.ext_weights
  intro l
  have h : x.weights 0 + x.weights 1 + x.weights 2 = 1 := by
    have h := x.total_of_fintype
    rwa [Fin.sum_univ_three] at h
  fin_cases l <;> simp [co13, face2, co11] <;> linarith!

lemma join133 : (tet 1 3).comp (δ 3) = (tet 1 0).comp (δ 1) := by
  apply ContinuousMap.ext
  intro x
  apply Convexity.StdSimplex.ext_weights
  intro l
  have h : x.weights 0 + x.weights 1 + x.weights 2 = 1 := by
    have h := x.total_of_fintype
    rwa [Fin.sum_univ_three] at h
  fin_cases l <;> simp [co13, face3, co10, face1] <;> linarith!

end ModHom.Mesh.Tetra
