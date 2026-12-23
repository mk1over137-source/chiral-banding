-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.TetraCoords

@[expose] public section

noncomputable section
namespace ModHom.Mesh.Tetra
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Simplicial

lemma join000 : (tet 0 0).comp (δ 0) = (δ 0).comp (tri 0) := by
  apply ContinuousMap.ext
  intro x
  apply Convexity.StdSimplex.ext_weights
  intro l
  fin_cases l <;> simp [co00, face0, tr0]

lemma join010 : (tet 0 1).comp (δ 0) = (δ 0).comp (tri 1) := by
  apply ContinuousMap.ext
  intro x
  apply Convexity.StdSimplex.ext_weights
  intro l
  fin_cases l <;> simp [co01, face0, tr1]

lemma join020 : (tet 0 2).comp (δ 0) = (δ 0).comp (tri 2) := by
  apply ContinuousMap.ext
  intro x
  apply Convexity.StdSimplex.ext_weights
  intro l
  fin_cases l <;> simp [co02, face0, tr2]

lemma join030 : (tet 0 3).comp (δ 0) = (δ 0).comp (tri 3) := by
  apply ContinuousMap.ext
  intro x
  apply Convexity.StdSimplex.ext_weights
  intro l
  fin_cases l <;> simp [co03, face0, tr3]

lemma join031 : (tet 0 3).comp (δ 1) = (tet 0 2).comp (δ 3) := by
  apply ContinuousMap.ext
  intro x
  apply Convexity.StdSimplex.ext_weights
  intro l
  have h : x.weights 0 + x.weights 1 + x.weights 2 = 1 := by
    have h := x.total_of_fintype
    rwa [Fin.sum_univ_three] at h
  fin_cases l <;> simp [co03, face1, co02, face3] <;> linarith!

lemma join032 : (tet 0 3).comp (δ 2) = (tet 0 1).comp (δ 2) := by
  apply ContinuousMap.ext
  intro x
  apply Convexity.StdSimplex.ext_weights
  intro l
  have h : x.weights 0 + x.weights 1 + x.weights 2 = 1 := by
    have h := x.total_of_fintype
    rwa [Fin.sum_univ_three] at h
  fin_cases l <;> simp [co03, face2, co01] <;> linarith!

lemma join033 : (tet 0 3).comp (δ 3) = (tet 0 0).comp (δ 1) := by
  apply ContinuousMap.ext
  intro x
  apply Convexity.StdSimplex.ext_weights
  intro l
  have h : x.weights 0 + x.weights 1 + x.weights 2 = 1 := by
    have h := x.total_of_fintype
    rwa [Fin.sum_univ_three] at h
  fin_cases l <;> simp [co03, face3, co00, face1] <;> linarith!

end ModHom.Mesh.Tetra
