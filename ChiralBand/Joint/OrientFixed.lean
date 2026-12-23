-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.OrientHandle
public import ChiralBand.Joint.OrientShrink

@[expose] public section

/-! Trace orientation reduces to two maps independent of the band witness.
The first is the fixed branched projection of L(9,1). The second is the
coordinate reflection on the compactified Euclidean three-space. -/
noncomputable section
namespace Chiral.Orient
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open SphereBand LensTower LensBranch TorusChart Relative Cap LocalForm
open CapHomology hiding Deck

def projection : C(L9,Space) := ⟨baseProjection,continuous_transport _⟩
def reflection : C(Space,Space) := ⟨reflectSpace,reflectSpace.continuous⟩

theorem end_maps (R : SmoothData) :
    R.left.Homotopic projection ∧ R.right.Homotopic (reflection.comp projection) := by
  refine ⟨(R.f_id.comp (ContinuousMap.Homotopic.refl projection)).symm,?_⟩
  let g : C(Space,Space) := ⟨R.g,R.g.continuous⟩
  have e : g.comp R.right = reflection.comp projection :=
    ContinuousMap.ext fun x => R.g.apply_symm_apply (reflectSpace (baseProjection x))
  rw [← e]
  exact R.g_id.comp (ContinuousMap.Homotopic.refl R.right)

theorem maps_homotopic {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X,Y)}
    (h : f.Homotopic g) :
    homologyMap (inc f) 3 = homologyMap (inc g) 3 := by
  obtain ⟨H⟩ := h
  have K : TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g) := H
  exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor K Q 3

theorem trace_evaluation (R : SmoothData) :
    ∃ k : C(R.surgery.W,Space),
      homologyMap (inc R.surgery.first.incoming) 3 ≫ homologyMap (inc k) 3 =
        homologyMap (inc projection) 3 ∧
      homologyMap (inc R.surgery.second.incoming) 3 ≫ homologyMap (inc k) 3 =
        homologyMap (inc projection) 3 ≫ homologyMap (inc reflection) 3 := by
  obtain ⟨k,hf,hg⟩ := trace_extension R
  obtain ⟨a,b⟩ := end_maps R
  refine ⟨k,?_,?_⟩
  · unfold inc
    rw [← homologyMap_comp,← singular.map_comp]
    exact maps_homotopic (hf.trans a)
  · unfold inc
    rw [← homologyMap_comp,← singular.map_comp,← homologyMap_comp,← singular.map_comp]
    exact maps_homotopic (hg.trans b)

theorem trace_opposition (R : SmoothData)
    (hπ : Mono (homologyMap (inc projection) 3))
    (hρ : homologyMap (inc reflection) 3 = -𝟙 (H3 Space)) :
    homologyMap (inc R.surgery.first.incoming) 3 =
      -homologyMap (inc R.surgery.second.incoming) 3 := by
  obtain ⟨k,hf,hg⟩ := trace_evaluation R
  let u := homologyMap (inc R.surgery.first.incoming) 3
  let v := homologyMap (inc k) 3
  have : IsIso u := incoming_iso _
  have hv : Mono v := by
    have h : v = inv u ≫ homologyMap (inc projection) 3 := by
      rw [← hf]
      exact (IsIso.inv_hom_id_assoc u v).symm
    rw [h]
    infer_instance
  rw [← cancel_mono v,Preadditive.neg_comp]
  unfold v
  rw [hf,hg,hρ,Preadditive.comp_neg,Category.comp_id,neg_neg]

theorem opposite_of_degrees (R : SmoothData)
    (hπ : Mono (homologyMap (inc projection) 3))
    (hρ : homologyMap (inc reflection) 3 = -𝟙 (H3 Space))
    (z : Cn L9 3) (hz : bd z = 0) : Opposite (bottom R.surgery.trace) z hz := by
  change seamClass z hz ≫ homologyMap (inc R.surgery.first.incoming) 3 =
    -(seamClass z hz ≫ homologyMap (inc R.surgery.second.incoming) 3)
  rw [trace_opposition R hπ hρ,Preadditive.comp_neg]

end Chiral.Orient
