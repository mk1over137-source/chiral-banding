module

public import ChiralBand.Joint.CapHomologySmall

@[expose] public section

-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045

noncomputable section
namespace CapHomology.Mesh

def δ {n : ℕ} (i : Fin (n+2)) : C(Delta n, Delta (n+1)) :=
  ⟨Convexity.StdSimplex.map i.succAbove, Convexity.StdSimplex.continuous_map ℝ _⟩

/-- Homothety with center vertex i and ratio 1/2. -/
def outer {n : ℕ} (i : Fin (n+1)) : C(Delta n, Delta n) where
  toFun x := Convexity.StdSimplex.ofFun (fun j => (x.weights j + if i = j then 1 else 0) / 2)
    (by
      intro j
      have hx := x.weights_nonneg j
      split <;> positivity)
    (by
      rw [← Finset.sum_div,Finset.sum_add_distrib,x.total_of_fintype]
      norm_num)
  continuous_toFun := by
    rw [Convexity.StdSimplex.continuous_iff_weights]
    intro j
    change Continuous fun x : Delta n => (x.weights j + if i = j then 1 else 0) / 2
    exact ((Convexity.StdSimplex.continuous_weights_apply ℝ j).add continuous_const).div_const _

lemma outer_apply {n : ℕ} (i : Fin (n+1)) (x : Delta n) (j : Fin (n+1)) :
    (outer i x).weights j = (x.weights j + if i = j then 1 else 0) / 2 := rfl

/-- The triangle [m01,m02,m12]. Reverse the order of the three opposite
midpoints to give identical ordered shared faces. Its coefficient will be -1. -/
def middle : C(Delta 2, Delta 2) where
  toFun x := Convexity.StdSimplex.ofFun (fun j => (1 - x.weights j.rev) / 2)
    (by
      intro j
      exact div_nonneg (sub_nonneg.mpr (x.weights_apply_le_one _)) (by norm_num))
    (by
      have hx : ∑ j : Fin 3, x.weights j.rev = 1 :=
        (Equiv.sum_comp Fin.revPerm x.weights).trans x.total_of_fintype
      rw [← Finset.sum_div,Finset.sum_sub_distrib,hx]
      norm_num)
  continuous_toFun := by
    rw [Convexity.StdSimplex.continuous_iff_weights]
    intro j
    change Continuous fun x : Delta 2 => (1 - x.weights j.rev) / 2
    exact (continuous_const.sub
      (Convexity.StdSimplex.continuous_weights_apply ℝ j.rev)).div_const _

lemma middle_apply (x : Delta 2) (j : Fin 3) : (middle x).weights j = (1 - x.weights j.rev) / 2 := rfl

def edge (i : Fin 2) : C(Delta 1, Delta 1) := outer i

def tri (i : Fin 4) : C(Delta 2, Delta 2) := ![outer 0,outer 1,outer 2,middle] i

lemma outer_contract {n : ℕ} (i : Fin (n+1)) (u v : Delta n) :
    dist (outer i u) (outer i v) ≤ (1/2 : ℝ) * dist u v := by
  rw [Convexity.StdSimplex.dist_eq,Convexity.StdSimplex.dist_eq,dist_pi_le_iff (by positivity)]
  intro j
  have h := dist_le_pi_dist ⇑u.weights ⇑v.weights j
  rw [Real.dist_eq] at h
  rw [outer_apply,outer_apply,Real.dist_eq,← sub_div,add_sub_add_right_eq_sub,
    abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

lemma middle_contract (u v : Delta 2) :
    dist (middle u) (middle v) ≤ (1/2 : ℝ) * dist u v := by
  rw [Convexity.StdSimplex.dist_eq,Convexity.StdSimplex.dist_eq,dist_pi_le_iff (by positivity)]
  intro j
  have h := dist_le_pi_dist ⇑u.weights ⇑v.weights j.rev
  rw [Real.dist_eq] at h
  rw [middle_apply,middle_apply,Real.dist_eq,← sub_div,sub_sub_sub_cancel_left,
    abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2),abs_sub_comm]
  linarith

lemma edge_contract (i : Fin 2) (u v : Delta 1) :
    dist (edge i u) (edge i v) ≤ (1/2 : ℝ) * dist u v := outer_contract i u v

lemma tri_contract (i : Fin 4) (u v : Delta 2) :
    dist (tri i u) (tri i v) ≤ (1/2 : ℝ) * dist u v := by
  fin_cases i
  · exact outer_contract 0 u v
  · exact outer_contract 1 u v
  · exact outer_contract 2 u v
  · exact middle_contract u v

lemma δ_apply {n : ℕ} (i : Fin (n+2)) (x : Delta n) (j : Fin (n+2)) :
    (δ i x).weights j = ∑ k : Fin (n+1), if i.succAbove k = j then x.weights k else 0 := by
  exact Convexity.StdSimplex.map_apply _ _ _

lemma δ_one (i : Fin 2) (x : Delta 0) (j : Fin 2) :
    (δ i x).weights j = if i.succAbove 0 = j then x.weights 0 else 0 := by
  rw [δ_apply,Fin.sum_univ_one]

lemma δ_two (i : Fin 3) (x : Delta 1) (j : Fin 3) :
    (δ i x).weights j = (if i.succAbove 0 = j then x.weights 0 else 0) +
      (if i.succAbove 1 = j then x.weights 1 else 0) := by
  rw [δ_apply,Fin.sum_univ_two]

lemma tri_0 : tri 0 = outer 0 := rfl
lemma tri_1 : tri 1 = outer 1 := rfl
lemma tri_2 : tri 2 = outer 2 := rfl
lemma tri_3 : tri 3 = middle := rfl

lemma edge_face_01 : (edge 0).comp (δ 1) = δ 1 := by
  apply ContinuousMap.ext
  intro x
  apply Convexity.StdSimplex.ext_weights
  intro j
  have h : x.weights 0 = 1 := by simpa using x.total_of_fintype
  fin_cases j <;> simp (config := {decide := true}) [edge,outer_apply,δ_one,h]

lemma edge_face_10 : (edge 1).comp (δ 0) = δ 0 := by
  apply ContinuousMap.ext
  intro x
  apply Convexity.StdSimplex.ext_weights
  intro j
  have h : x.weights 0 = 1 := by simpa using x.total_of_fintype
  fin_cases j <;> simp (config := {decide := true}) [edge,outer_apply,δ_one,h]

lemma edge_join : (edge 0).comp (δ 0) = (edge 1).comp (δ 1) := by
  apply ContinuousMap.ext
  intro x
  apply Convexity.StdSimplex.ext_weights
  intro j
  have h : x.weights 0 = 1 := by simpa using x.total_of_fintype
  fin_cases j <;> simp (config := {decide := true}) [edge,outer_apply,δ_one,h]

lemma tri_face_00 : (tri 0).comp (δ 0) = (tri 3).comp (δ 2) := by
  apply ContinuousMap.ext
  intro x
  apply Convexity.StdSimplex.ext_weights
  intro j
  have h : x.weights 0 + x.weights 1 = 1 := by simpa [Fin.sum_univ_two] using x.total_of_fintype
  fin_cases j <;> simp (config := {decide := true}) [tri_0,tri_3,outer_apply,middle_apply,δ_two]
  all_goals linarith

lemma tri_face_01 : (tri 0).comp (δ 1) = (δ 1).comp (edge 0) := by
  apply ContinuousMap.ext
  intro x
  apply Convexity.StdSimplex.ext_weights
  intro j
  fin_cases j <;> simp (config := {decide := true}) [tri_0,edge,outer_apply,δ_two]

lemma tri_face_02 : (tri 0).comp (δ 2) = (δ 2).comp (edge 0) := by
  apply ContinuousMap.ext
  intro x
  apply Convexity.StdSimplex.ext_weights
  intro j
  fin_cases j <;> simp (config := {decide := true}) [tri_0,edge,outer_apply,δ_two]

lemma tri_face_10 : (tri 1).comp (δ 0) = (δ 0).comp (edge 0) := by
  apply ContinuousMap.ext
  intro x
  apply Convexity.StdSimplex.ext_weights
  intro j
  fin_cases j <;> simp (config := {decide := true}) [tri_1,edge,outer_apply,δ_two]

lemma tri_face_11 : (tri 1).comp (δ 1) = (tri 3).comp (δ 1) := by
  apply ContinuousMap.ext
  intro x
  apply Convexity.StdSimplex.ext_weights
  intro j
  have h : x.weights 0 + x.weights 1 = 1 := by simpa [Fin.sum_univ_two] using x.total_of_fintype
  fin_cases j <;> simp (config := {decide := true}) [tri_1,tri_3,outer_apply,middle_apply,δ_two]
  all_goals linarith

lemma tri_face_12 : (tri 1).comp (δ 2) = (δ 2).comp (edge 1) := by
  apply ContinuousMap.ext
  intro x
  apply Convexity.StdSimplex.ext_weights
  intro j
  fin_cases j <;> simp (config := {decide := true}) [tri_1,edge,outer_apply,δ_two]

lemma tri_face_20 : (tri 2).comp (δ 0) = (δ 0).comp (edge 1) := by
  apply ContinuousMap.ext
  intro x
  apply Convexity.StdSimplex.ext_weights
  intro j
  fin_cases j <;> simp (config := {decide := true}) [tri_2,edge,outer_apply,δ_two]

lemma tri_face_21 : (tri 2).comp (δ 1) = (δ 1).comp (edge 1) := by
  apply ContinuousMap.ext
  intro x
  apply Convexity.StdSimplex.ext_weights
  intro j
  fin_cases j <;> simp (config := {decide := true}) [tri_2,edge,outer_apply,δ_two]

lemma tri_face_22 : (tri 2).comp (δ 2) = (tri 3).comp (δ 0) := by
  apply ContinuousMap.ext
  intro x
  apply Convexity.StdSimplex.ext_weights
  intro j
  have h : x.weights 0 + x.weights 1 = 1 := by simpa [Fin.sum_univ_two] using x.total_of_fintype
  fin_cases j <;> simp (config := {decide := true}) [tri_2,tri_3,outer_apply,middle_apply,δ_two]
  all_goals linarith

end CapHomology.Mesh
