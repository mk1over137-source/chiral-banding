-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.TetraShape

@[expose] public section

noncomputable section
namespace ModHom.Mesh.Tetra
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Simplicial

/-- Coordinate formulas for the four inclusions and sixteen cones. -/
lemma face0 (x : Delta 2) : ⇑(δ 0 x).weights = ![0, x.weights 0, x.weights 1, x.weights 2] := by
  funext k
  fin_cases k <;> simp (config := {decide := true}) [δ_apply,Fin.sum_univ_succ]

lemma face1 (x : Delta 2) : ⇑(δ 1 x).weights = ![x.weights 0, 0, x.weights 1, x.weights 2] := by
  funext k
  fin_cases k <;> simp (config := {decide := true}) [δ_apply,Fin.sum_univ_succ]

lemma face2 (x : Delta 2) : ⇑(δ 2 x).weights = ![x.weights 0, x.weights 1, 0, x.weights 2] := by
  funext k
  fin_cases k <;> simp (config := {decide := true}) [δ_apply,Fin.sum_univ_succ]

lemma face3 (x : Delta 2) : ⇑(δ 3 x).weights = ![x.weights 0, x.weights 1, x.weights 2, 0] := by
  funext k
  fin_cases k <;> simp (config := {decide := true}) [δ_apply,Fin.sum_univ_succ]

lemma tr0 (x : Delta 2) : ⇑(tri 0 x).weights = ![(x.weights 0 + 1) / 2, (x.weights 1 + 0) / 2, (x.weights 2 + 0) / 2] := by
  funext k
  fin_cases k <;> rfl

lemma tr1 (x : Delta 2) : ⇑(tri 1 x).weights = ![(x.weights 0 + 0) / 2, (x.weights 1 + 1) / 2, (x.weights 2 + 0) / 2] := by
  funext k
  fin_cases k <;> rfl

lemma tr2 (x : Delta 2) : ⇑(tri 2 x).weights = ![(x.weights 0 + 0) / 2, (x.weights 1 + 0) / 2, (x.weights 2 + 1) / 2] := by
  funext k
  fin_cases k <;> rfl

lemma tr3 (x : Delta 2) : ⇑(tri 3 x).weights = ![(1 - x.weights 2) / 2, (1 - x.weights 1) / 2, (1 - x.weights 0) / 2] := by
  funext k
  fin_cases k <;> rfl

lemma co00 (x : Delta 3) : ⇑(tet 0 0 x).weights = ![x.weights 0 / 4 + 0,
    x.weights 0 / 4 + (x.weights 1 + (1 - x.weights 0)) / 2,
    x.weights 0 / 4 + (x.weights 2 + 0) / 2,
    x.weights 0 / 4 + (x.weights 3 + 0) / 2] := by
  funext k
  fin_cases k <;> rfl

lemma co01 (x : Delta 3) : ⇑(tet 0 1 x).weights = ![x.weights 0 / 4 + 0,
    x.weights 0 / 4 + (x.weights 1 + 0) / 2,
    x.weights 0 / 4 + (x.weights 2 + (1 - x.weights 0)) / 2,
    x.weights 0 / 4 + (x.weights 3 + 0) / 2] := by
  funext k
  fin_cases k <;> rfl

lemma co02 (x : Delta 3) : ⇑(tet 0 2 x).weights = ![x.weights 0 / 4 + 0,
    x.weights 0 / 4 + (x.weights 1 + 0) / 2,
    x.weights 0 / 4 + (x.weights 2 + 0) / 2,
    x.weights 0 / 4 + (x.weights 3 + (1 - x.weights 0)) / 2] := by
  funext k
  fin_cases k <;> rfl

lemma co03 (x : Delta 3) : ⇑(tet 0 3 x).weights = ![x.weights 0 / 4 + 0,
    x.weights 0 / 4 + (1 - x.weights 0 - x.weights 3) / 2,
    x.weights 0 / 4 + (1 - x.weights 0 - x.weights 2) / 2,
    x.weights 0 / 4 + (1 - x.weights 0 - x.weights 1) / 2] := by
  funext k
  fin_cases k <;> rfl

lemma co10 (x : Delta 3) : ⇑(tet 1 0 x).weights = ![x.weights 0 / 4 + (x.weights 1 + (1 - x.weights 0)) / 2,
    x.weights 0 / 4 + 0,
    x.weights 0 / 4 + (x.weights 2 + 0) / 2,
    x.weights 0 / 4 + (x.weights 3 + 0) / 2] := by
  funext k
  fin_cases k <;> rfl

lemma co11 (x : Delta 3) : ⇑(tet 1 1 x).weights = ![x.weights 0 / 4 + (x.weights 1 + 0) / 2,
    x.weights 0 / 4 + 0,
    x.weights 0 / 4 + (x.weights 2 + (1 - x.weights 0)) / 2,
    x.weights 0 / 4 + (x.weights 3 + 0) / 2] := by
  funext k
  fin_cases k <;> rfl

lemma co12 (x : Delta 3) : ⇑(tet 1 2 x).weights = ![x.weights 0 / 4 + (x.weights 1 + 0) / 2,
    x.weights 0 / 4 + 0,
    x.weights 0 / 4 + (x.weights 2 + 0) / 2,
    x.weights 0 / 4 + (x.weights 3 + (1 - x.weights 0)) / 2] := by
  funext k
  fin_cases k <;> rfl

lemma co13 (x : Delta 3) : ⇑(tet 1 3 x).weights = ![x.weights 0 / 4 + (1 - x.weights 0 - x.weights 3) / 2,
    x.weights 0 / 4 + 0,
    x.weights 0 / 4 + (1 - x.weights 0 - x.weights 2) / 2,
    x.weights 0 / 4 + (1 - x.weights 0 - x.weights 1) / 2] := by
  funext k
  fin_cases k <;> rfl

lemma co20 (x : Delta 3) : ⇑(tet 2 0 x).weights = ![x.weights 0 / 4 + (x.weights 1 + (1 - x.weights 0)) / 2,
    x.weights 0 / 4 + (x.weights 2 + 0) / 2,
    x.weights 0 / 4 + 0,
    x.weights 0 / 4 + (x.weights 3 + 0) / 2] := by
  funext k
  fin_cases k <;> rfl

lemma co21 (x : Delta 3) : ⇑(tet 2 1 x).weights = ![x.weights 0 / 4 + (x.weights 1 + 0) / 2,
    x.weights 0 / 4 + (x.weights 2 + (1 - x.weights 0)) / 2,
    x.weights 0 / 4 + 0,
    x.weights 0 / 4 + (x.weights 3 + 0) / 2] := by
  funext k
  fin_cases k <;> rfl

lemma co22 (x : Delta 3) : ⇑(tet 2 2 x).weights = ![x.weights 0 / 4 + (x.weights 1 + 0) / 2,
    x.weights 0 / 4 + (x.weights 2 + 0) / 2,
    x.weights 0 / 4 + 0,
    x.weights 0 / 4 + (x.weights 3 + (1 - x.weights 0)) / 2] := by
  funext k
  fin_cases k <;> rfl

lemma co23 (x : Delta 3) : ⇑(tet 2 3 x).weights = ![x.weights 0 / 4 + (1 - x.weights 0 - x.weights 3) / 2,
    x.weights 0 / 4 + (1 - x.weights 0 - x.weights 2) / 2,
    x.weights 0 / 4 + 0,
    x.weights 0 / 4 + (1 - x.weights 0 - x.weights 1) / 2] := by
  funext k
  fin_cases k <;> rfl

lemma co30 (x : Delta 3) : ⇑(tet 3 0 x).weights = ![x.weights 0 / 4 + (x.weights 1 + (1 - x.weights 0)) / 2,
    x.weights 0 / 4 + (x.weights 2 + 0) / 2,
    x.weights 0 / 4 + (x.weights 3 + 0) / 2,
    x.weights 0 / 4 + 0] := by
  funext k
  fin_cases k <;> rfl

lemma co31 (x : Delta 3) : ⇑(tet 3 1 x).weights = ![x.weights 0 / 4 + (x.weights 1 + 0) / 2,
    x.weights 0 / 4 + (x.weights 2 + (1 - x.weights 0)) / 2,
    x.weights 0 / 4 + (x.weights 3 + 0) / 2,
    x.weights 0 / 4 + 0] := by
  funext k
  fin_cases k <;> rfl

lemma co32 (x : Delta 3) : ⇑(tet 3 2 x).weights = ![x.weights 0 / 4 + (x.weights 1 + 0) / 2,
    x.weights 0 / 4 + (x.weights 2 + 0) / 2,
    x.weights 0 / 4 + (x.weights 3 + (1 - x.weights 0)) / 2,
    x.weights 0 / 4 + 0] := by
  funext k
  fin_cases k <;> rfl

lemma co33 (x : Delta 3) : ⇑(tet 3 3 x).weights = ![x.weights 0 / 4 + (1 - x.weights 0 - x.weights 3) / 2,
    x.weights 0 / 4 + (1 - x.weights 0 - x.weights 2) / 2,
    x.weights 0 / 4 + (1 - x.weights 0 - x.weights 1) / 2,
    x.weights 0 / 4 + 0] := by
  funext k
  fin_cases k <;> rfl

end ModHom.Mesh.Tetra
