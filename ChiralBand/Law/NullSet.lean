-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import Mathlib

@[expose] public section

/-! Bad parameters are few.

A system `F (y, a) = 0` with more equations than unknowns `y`, that can be
solved for the parameters `a`, has a solution only for parameters `a` in a set
of smaller dimension (`bad_dim`). -/

noncomputable section

namespace Chiral.Generic

open Module Topology MeasureTheory

variable {E P C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]

/-- Near a regular solution the solution set has the expected dimension. -/
theorem zero_dim {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {F : X → C} {Z : Set X}
    (h : ∀ x ∈ Z, F x = 0 ∧ ∃ F' : X →L[ℝ] C, HasStrictFDerivAt F F' x ∧ Function.Surjective F') :
    dimH Z ≤ ((finrank ℝ X - finrank ℝ C : ℕ) : ENNReal) := by
  by_contra c
  obtain ⟨x, hx, k⟩ := exists_mem_nhdsWithin_lt_dimH_of_lt_dimH (not_le.1 c)
  obtain ⟨h0, F', hF, on⟩ := h x hx
  have r : F'.range = ⊤ := LinearMap.range_eq_top.2 on
  let g := hF.implicitFunction F F' r (F x)
  obtain ⟨K, s, hs, lip⟩ := (hF.to_implicitFunction r).exists_lipschitzOnWith
  let φ := hF.implicitToOpenPartialHomeomorph F F' r
  have tend : Filter.Tendsto (fun y ↦ (φ y).2) (𝓝 x) (𝓝 0) := by
    have := (φ.continuousAt (hF.mem_implicitToOpenPartialHomeomorph_source r)).tendsto
    have e : φ x = (F x, 0) := hF.implicitToOpenPartialHomeomorph_self r
    rw [e] at this
    exact (continuous_snd.tendsto _).comp this
  have ev : ∀ᶠ y in 𝓝 x, g (φ y).2 = y ∨ F y ≠ 0 := by
    filter_upwards [hF.eq_implicitFunction r] with y hy
    by_cases c : F y = 0
    · left
      change hF.implicitFunction F F' r (F x) _ = y
      rw [h0, ← c]
      exact hy
    · exact Or.inr c
  have small : Z ∩ {y | g (φ y).2 = y ∧ (φ y).2 ∈ s} ∈ 𝓝[Z] x := by
    refine Filter.inter_mem self_mem_nhdsWithin ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Filter.inter_mem ev (tend hs)),
      self_mem_nhdsWithin] with y hy hZ
    exact ⟨hy.1.resolve_right (not_not.2 (h y hZ).1), hy.2⟩
  refine absurd (k _ small) (not_lt.2 ?_)
  have sub : Z ∩ {y | g (φ y).2 = y ∧ (φ y).2 ∈ s} ⊆ g '' s := fun y hy ↦ ⟨_, hy.2.2, hy.2.1⟩
  refine (dimH_mono sub).trans (lip.dimH_image_le.trans ((dimH_mono (Set.subset_univ _)).trans ?_))
  rw [Real.dimH_univ_eq_finrank]
  have := F'.toLinearMap.finrank_range_add_finrank_ker
  have r' : finrank ℝ F'.toLinearMap.range = finrank ℝ C := by
    rw [show F'.toLinearMap.range = ⊤ from r, finrank_top]
  rw [r'] at this
  have e : finrank ℝ F'.ker = finrank ℝ X - finrank ℝ C := by omega
  rw [e]

/-- Parameters for which an overdetermined system has a solution. -/
theorem bad_dim {F : E × P → C} {Z : Set (E × P)}
    (h : ∀ x ∈ Z, F x = 0 ∧ ∃ F' : E × P →L[ℝ] C, HasStrictFDerivAt F F' x ∧
      Function.Surjective fun a ↦ F' (0, a)) (lt : finrank ℝ E < finrank ℝ C)
    (hP : 0 < finrank ℝ P) :
    dimH (Prod.snd '' Z) < finrank ℝ P := by
  have key : dimH Z ≤ ((finrank ℝ (E × P) - finrank ℝ C : ℕ) : ENNReal) := by
    refine zero_dim (F := F) fun x hx ↦ ?_
    obtain ⟨a, F', b, c⟩ := h x hx
    refine ⟨a, F', b, fun y ↦ ?_⟩
    obtain ⟨t, ht⟩ := c y
    exact ⟨_, ht⟩
  refine (LipschitzWith.prod_snd.dimH_image_le Z).trans_lt (key.trans_lt ?_)
  · rw [finrank_prod]
    exact_mod_cast (by omega : finrank ℝ E + finrank ℝ P - finrank ℝ C < finrank ℝ P)

/-- Good parameters are dense. -/
theorem good_dense {S : Set P} (h : dimH S < finrank ℝ P) {U : Set P} (hU : IsOpen U)
    (ne : U.Nonempty) : ∃ a ∈ U, a ∉ S := by
  obtain ⟨a, ha, hU'⟩ := (dense_compl_of_dimH_lt_finrank h).inter_open_nonempty U hU ne
  exact ⟨a, ha, hU'⟩

end Chiral.Generic
