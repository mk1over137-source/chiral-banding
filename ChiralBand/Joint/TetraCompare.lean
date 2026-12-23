-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.TetraLocal
public import ChiralBand.Joint.ExteriorCoreSmall
public import ChiralBand.Joint.PunctureCompare

@[expose] public section

/-! Tetrahedral subdivision proves that a cycle small for a two-set open cover
which bounds in the full complex already bounds in the small complex. -/
noncomputable section
namespace ModHom.OpenCover
open CategoryTheory CategoryTheory.Limits HomologicalComplex Filter Mesh.Tetra

variable {X : Type} [TopologicalSpace X] (U V : Set X)

lemma locally (hU : IsOpen U) (hV : IsOpen V) (cov : U ∪ V = Set.univ) :
    LocallyLifts (comparison U V) (𝟙 _) := by
  intro x
  have hx : x ∈ U ∪ V := cov.symm ▸ Set.mem_univ x
  rcases hx with hx|hx
  · refine ⟨U,hU,hx,?_⟩
    intro z hz
    exact throughPiece _ (𝟙 _) (into U) Topology.IsEmbedding.subtypeVal
      (pushout.inl _ _) (pushout.inl_desc _ _ _) z (fun u => ⟨⟨_,hz u⟩,rfl⟩)
  · refine ⟨V,hV,hx,?_⟩
    intro z hz
    exact throughPiece _ (𝟙 _) (into V) Topology.IsEmbedding.subtypeVal
      (pushout.inr _ _) (pushout.inr_desc _ _ _) z (fun u => ⟨⟨_,hz u⟩,rfl⟩)

theorem mono (hU : IsOpen U) (hV : IsOpen V) (cov : U ∪ V = Set.univ) :
    Mono (homologyMap (comparison U V) 2) := by
  apply Puncture.compare
  intro x
  let p := comparison U V
  have hg : ∀ᶠ k in atTop,
      (iterate (TopCat.of X) k ≫ singular.map (𝟙 _)).f 3 (x (1 : ZMod 3)) ∈
        LinearMap.range (p.f 3).hom :=
    lift_chain p (𝟙 _) (locally U V hU hV cov) _
  obtain ⟨k,y,hy⟩ := hg.exists
  obtain ⟨g,hg',comm⟩ := restrict_subdivision U V raise (@raise_nat) k
  refine ⟨iterate (TopCat.of X) k,g,hg',comm,
    ModuleCat.ofHom ((LinearMap.id : ZMod 3 →ₗ[ZMod 3] ZMod 3).smulRight y),?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  change p.f 3 ((1 : ZMod 3) • y) = _
  rw [one_smul]
  rw [singular.map_id, Category.comp_id] at hy
  exact hy

end ModHom.OpenCover
