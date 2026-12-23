-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.TetraShape

@[expose] public section

noncomputable section
namespace ModHom.Mesh.Tetra
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Simplicial

lemma contract (i j : Fin 4) (u v : Delta 3) :
    dist (tet i j u) (tet i j v) ≤ (3/4:ℝ) * dist u v := by
  rw [Convexity.StdSimplex.dist_eq,Convexity.StdSimplex.dist_eq,dist_pi_le_iff (by positivity)]
  intro k
  have h (a : Fin 4) := dist_le_pi_dist ⇑u.weights ⇑v.weights a
  simp only [Real.dist_eq, abs_le] at h
  rw [Real.dist_eq, tet_apply,tet_apply,coord,coord, abs_le]
  have hd := dist_nonneg (x := ⇑u.weights) (y := ⇑v.weights)
  induction k using i.succAboveCases with
  | x =>
    rw [Fin.insertNth_apply_same,Fin.insertNth_apply_same]
    constructor <;> linarith [h 0]
  | p a =>
    rw [Fin.insertNth_apply_succAbove,Fin.insertNth_apply_succAbove]
    unfold weight
    split_ifs <;> constructor <;> linarith [h 0,h a.succ,h a.rev.succ]

end ModHom.Mesh.Tetra
