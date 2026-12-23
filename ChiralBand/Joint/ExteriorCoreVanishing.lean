-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.ExteriorCoreMap
public import ChiralBand.Joint.ExteriorCoreOverlap
public import ChiralBand.Joint.PunctureMV

@[expose] public section

/-! The marked torus class vanishes if the inclusion `F.i` of the exterior is injective on
second homology modulo three (`marked_of_mono`). `exterior_mono` reduces this injectivity to
that of a punctured lens space and of a comparison map for an open cover. Both conditions are
verified in Joint/TorusSolved.lean. -/
noncomputable section
namespace Dual.Filling
open CategoryTheory CategoryTheory.Limits HomologicalComplex ModHom Exterior.Singular
open CapHomology (S1)
open CapHomology.RealHandle (point)

variable {X : Type} [TopologicalSpace X] {D : Polar} {j : C(S1 × S1,X)} (F : Filling D j)

theorem filled_zero :
    homologyMap (singular.map (TopCat.ofHom j)) 2 ≫
      homologyMap (singular.map (TopCat.ofHom F.i)) 2 = 0 := by
  have h : TopCat.Homotopy (TopCat.ofHom j ≫ TopCat.ofHom F.i)
      (TopCat.ofHom longitudeProj ≫ TopCat.ofHom F.core) := F.seamHomotopy.symm
  rw [← homologyMap_comp,← singular.map_comp]
  refine (TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor h Q 2).trans ?_
  change homologyMap (singular.map (TopCat.ofHom longitudeProj ≫ TopCat.ofHom F.core)) 2 = 0
  rw [singular.map_comp,homologyMap_comp]
  have e : homologyMap (singular.map (TopCat.ofHom F.core)) 2 = 0 := circleZero.eq_of_src _ _
  rw [e,Limits.comp_zero]

theorem marked_of_mono (hi : Mono (homologyMap (singular.map (TopCat.ofHom F.i)) 2))
    (r : Path CapHomology.RealHandle.point CapHomology.RealHandle.point) : markedClass j r = 0 := by
  apply marked_zero _ r
  rw [← cancel_mono (homologyMap (singular.map (TopCat.ofHom F.i)) 2), F.filled_zero,
    Limits.zero_comp]

variable [CompactSpace X]

theorem base_mono : Mono (homologyMap (singular.map (TopCat.ofHom F.base)) 2) := by
  have h : F.back.comp F.base = ContinuousMap.id X :=
    ContinuousMap.ext (fun x => F.back_base x)
  have hi : (F.back.comp F.base).Homotopic (ContinuousMap.id X) := by rw [h]
  have m : Mono (homologyMap (singular.map (TopCat.ofHom F.base)) 2 ≫
      homologyMap (singular.map (TopCat.ofHom F.back)) 2) := by
    rw [homology_comp _ _ hi]
    infer_instance
  exact mono_of_mono _ (homologyMap (singular.map (TopCat.ofHom F.back)) 2)

theorem exterior_mono (hp : Mono (homologyMap (singular.map (Cuts.into F.p)) 2))
    (hm : Mono (homologyMap (OpenCover.comparison F.U F.V) 2)) :
    Mono (homologyMap (singular.map (TopCat.ofHom F.i)) 2) := by
  have hu := Puncture.into_mono F.U F.V hm (circleZero.of_iso (homologyIso F.overlapEquiv 2))
  have hb := F.base_mono
  have e : TopCat.ofHom F.i = TopCat.ofHom F.base ≫ OpenCover.into F.U ≫ Cuts.into F.p := rfl
  rw [e,singular.map_comp,singular.map_comp,homologyMap_comp,homologyMap_comp]
  infer_instance

end Dual.Filling
