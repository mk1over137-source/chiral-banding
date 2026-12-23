-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.AxesCover

@[expose] public section

noncomputable section
namespace Chiral.Axes
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology
open FreePlug FreePlug.A2 Pinch

theorem pathO : PathConnectedSpace O := by
  have p : PathConnectedSpace A2.U := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_compl_singleton_of_one_lt_rank (Module.one_lt_rank_of_one_lt_finrank
      (show 1 < Module.finrank ℝ ℂ by simp)) 0)
  apply pathConnectedSpace_iff_univ.mpr
  simpa [Set.image_univ,Proj.overlap.surjective.range_eq] using
    (pathConnectedSpace_iff_univ.mp p).image Proj.overlap.continuous

theorem conn : Module.finrank ℚ ((seq O).X₁.homology 0) = 1 := by
  have := pathO
  exact (homologyIso (interX O).toHomotopyEquiv 0).toLinearEquiv.finrank_eq.trans
    ((zeroIso (TopCat.of (O × O))).toLinearEquiv.finrank_eq.trans (Module.finrank_self ℚ))

theorem deltaZero : (exactX O).δ 1 0 rfl = 0 := by
  have := pathO
  have d : Module.finrank ℚ ((chains (TopCat.of O)).homology 0) = 1 :=
    (zeroIso (TopCat.of O)).toLinearEquiv.finrank_eq.trans (Module.finrank_self ℚ)
  let f := homologyMap (seq O).f 0
  let k := (exactX O).δ 1 0 rfl
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change k x = 0
  by_contra hx
  apply neX O 0 d
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  change f y = 0
  obtain ⟨t,rfl⟩ := exists_smul_eq_of_finrank_eq_one conn hx y
  have h : f (k x) = 0 := ConcreteCategory.congr_hom ((exactX O).δ_comp 1 0 rfl) x
  rw [map_smul,h,smul_zero]

end Chiral.Axes
