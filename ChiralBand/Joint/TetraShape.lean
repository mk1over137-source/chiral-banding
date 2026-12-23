-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.ModMeshOperators

@[expose] public section

/-! Cone each of the four midpoint triangles of each face to the
barycenter. The new vertex is always first. -/
noncomputable section
namespace ModHom.Mesh.Tetra
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Simplicial

def weight (j : Fin 4) (x : Delta 3) (k : Fin 3) : ℝ :=
  if j = 3 then (1 - x.weights 0 - x.weights k.rev.succ) / 2
  else (x.weights k.succ + if j.val = k.val then 1 - x.weights 0 else 0) / 2

lemma total (x : Delta 3) : x.weights 0 + x.weights 1 + x.weights 2 + x.weights 3 = 1 := by
  have h := x.total_of_fintype
  rwa [Fin.sum_univ_four] at h

lemma weight_nn (j : Fin 4) (x : Delta 3) (k : Fin 3) : 0 ≤ weight j x k := by
  have h : x.weights 0 ≤ 1 := Convexity.StdSimplex.weights_apply_le_one x 0
  have h0 := x.weights_nonneg k.succ
  unfold weight
  split
  · have hs := total x
    have h1 := x.weights_nonneg 1
    have h2 := x.weights_nonneg 2
    have h3 := x.weights_nonneg 3
    fin_cases k <;> linarith!
  · split <;> linarith

lemma weight_sum (j : Fin 4) (x : Delta 3) :
    ∑ k : Fin 3, weight j x k = 1 - x.weights 0 := by
  have h := total x
  fin_cases j <;> simp (config := {decide := true}) [weight, Fin.sum_univ_succ] <;> linarith!

def coord (i j : Fin 4) (x : Delta 3) (k : Fin 4) : ℝ :=
  x.weights 0 / 4 + Fin.insertNth (α := fun _ => ℝ) i 0 (weight j x) k

def tet (i j : Fin 4) : C(Delta 3,Delta 3) where
  toFun x := Convexity.StdSimplex.ofFun (coord i j x) (by
      intro k
      have h := x.weights_nonneg 0
      unfold coord
      induction k using i.succAboveCases
      · rw [Fin.insertNth_apply_same]; positivity
      · rw [Fin.insertNth_apply_succAbove]; exact add_nonneg (by positivity) (weight_nn _ _ _))
    (by
      simp only [coord, Finset.sum_add_distrib]
      rw [Fin.sum_univ_succAbove _ i]
      simp [weight_sum]; ring)
  continuous_toFun := by
    rw [Convexity.StdSimplex.continuous_iff_weights]
    intro k
    have hc (l : Fin 4) : Continuous (fun a : Delta 3 => a.weights l) :=
      Convexity.StdSimplex.continuous_weights_apply ℝ l
    change Continuous fun x : Delta 3 => coord i j x k
    unfold coord
    induction k using i.succAboveCases
    · simp only [Fin.insertNth_apply_same]
      continuity
    · simp only [Fin.insertNth_apply_succAbove,weight]
      split_ifs <;> continuity

lemma tet_apply (i j : Fin 4) (x : Delta 3) (k : Fin 4) :
    (tet i j x).weights k = coord i j x k := rfl

end ModHom.Mesh.Tetra
