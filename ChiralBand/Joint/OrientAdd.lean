-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.OrientFixed

@[expose] public section

/-! Two sums of pushforwards agreeing locally as unordered pairs of
continuous maps agree on rational homology. -/
noncomputable section
namespace Chiral.Orient
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology Relative

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem sum_push (U T : Set X) (hU : IsOpen U) (hT : IsOpen T) (cov : U ∪ T = Set.univ)
    (f g h k : C(X,Y))
    (a : ∀ x ∈ U, f x = h x ∧ g x = k x)
    (b : ∀ x ∈ T, f x = k x ∧ g x = h x) :
    homologyMap (inc f) 3 + homologyMap (inc g) 3 =
      homologyMap (inc h) 3 + homologyMap (inc k) 3 := by
  have e (S : Set X) (p q : C(X,Y)) (he : ∀ x ∈ S, p x = q x) :
      singular.map (OpenCover.into S) ≫ inc p = singular.map (OpenCover.into S) ≫ inc q := by
    unfold inc
    rw [← singular.map_comp,← singular.map_comp]
    apply congrArg singular.map
    ext x
    exact he x.val x.property
  have r : OpenCover.comparison U T ≫ (inc f + inc g) =
      OpenCover.comparison U T ≫ (inc h + inc k) := by
    unfold OpenCover.comparison
    apply pushout.hom_ext
    · rw [← Category.assoc,← Category.assoc,pushout.inl_desc,Preadditive.comp_add,
        Preadditive.comp_add,e U f h (fun x hx => (a x hx).1),e U g k (fun x hx => (a x hx).2)]
    · rw [← Category.assoc,← Category.assoc,pushout.inr_desc,Preadditive.comp_add,
        Preadditive.comp_add,e T f k (fun x hx => (b x hx).1),e T g h (fun x hx => (b x hx).2),
        add_comm]
  have := OpenCover.epi_all U T hU hT cov 3
  rw [← homologyMap_add,← homologyMap_add,← cancel_epi (homologyMap (OpenCover.comparison U T) 3),
    ← homologyMap_comp,← homologyMap_comp,r]

end Chiral.Orient
