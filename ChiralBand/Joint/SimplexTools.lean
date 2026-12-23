-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import Mathlib
public import TauCeti.Geometry.Convex.ConvexSpace.ContractibleSpaceStdSimplex
public import TauCeti.Geometry.Convex.ConvexSpace.LocallyPathConnectedSpaceStdSimplex

@[expose] public section

/-! Coordinates and the coordinate metric on the standard simplex. -/

noncomputable section
namespace Convexity.StdSimplex
variable {ι κ : Type*} [Fintype ι]

/-- The metric of the coordinates, with the given topology. -/
instance coordinateMetric : MetricSpace (StdSimplex ℝ ι) :=
  (isEmbedding_toFun_comp_weights ℝ ι).comapMetricSpace _

theorem dist_eq (x y : StdSimplex ℝ ι) : dist x y = dist (⇑x.weights) (⇑y.weights) := rfl

/-- The point with given coordinates. -/
def ofFun (f : ι → ℝ) (h : ∀ i, 0 ≤ f i) (hs : ∑ i, f i = 1) : StdSimplex ℝ ι where
  weights := Finsupp.equivFunOnFinite.symm f
  nonneg i := h i
  total := by simpa [Finsupp.sum_fintype] using hs

@[simp] theorem ofFun_weights (f : ι → ℝ) (h : ∀ i, 0 ≤ f i) (hs : ∑ i, f i = 1) (i : ι) :
    (ofFun f h hs).weights i = f i := rfl

theorem map_apply [DecidableEq κ] (f : ι → κ) (x : StdSimplex ℝ ι) (j : κ) :
    (map f x).weights j = ∑ i, if f i = j then x.weights i else 0 := by
  rw [weights_map, Finsupp.mapDomain, Finsupp.sum_fintype _ _ (by simp), sum_apply]
  simp [Finsupp.single_apply, eq_comm]

theorem continuous_iff_weights {T : Type*} [TopologicalSpace T] {g : T → StdSimplex ℝ ι} :
    Continuous g ↔ ∀ i, Continuous fun t => (g t).weights i := by
  rw [(isEmbedding_toFun_comp_weights ℝ ι).continuous_iff, continuous_pi_iff]
  rfl

theorem ext_weights {x y : StdSimplex ℝ ι} (h : ∀ i, x.weights i = y.weights i) : x = y :=
  StdSimplex.ext (Finsupp.ext h)

theorem line_one (t : unitInterval) : (homeomorphI.symm t).weights 1 = t := by
  rw [← homeomorphI_apply_coe, Homeomorph.apply_symm_apply]

theorem line_zero (t : unitInterval) : (homeomorphI.symm t).weights 0 = 1 - t := by
  rw [eq_sub_iff_add_eq, ← line_one t, total_fin_two]

end Convexity.StdSimplex
