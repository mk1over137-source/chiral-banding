-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.BordismCapEval
public import ChiralBand.Joint.BordismSequence
public import ChiralBand.Joint.CapMeshOpen

@[expose] public section

/-! A point-normalized singular 2-cocycle and the mixed cap pairing on
a sum of two 4-chains. The summands need not be closed individually. -/
noncomputable section
namespace Chiral.Relative
open CategoryTheory CategoryTheory.Limits AlgebraicTopology HomologicalComplex CapHomology AW

variable {B Y Z : Type} [TopologicalSpace B] [TopologicalSpace Y] [TopologicalSpace Z]

theorem push_const_zero (B : Type) [TopologicalSpace B] (p : Y) :
    FundamentalPair.push (ContinuousMap.const B p) = 0 := by
  let a := TopCat.ofHom (ContinuousMap.const B ())
  let b := TopCat.ofHom (ContinuousMap.const Unit p)
  have h : IsZero (H2 Unit) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace V 2 Q (TopCat.of Unit)
      (by decide)
  have hz : homologyMap (singular.map a) 2 = 0 := h.eq_of_tgt _ _
  change (homologyMap (singular.map (a ≫ b)) 2).hom = _
  rw [singular.map_comp,homologyMap_comp,hz,Limits.zero_comp]
  rfl

theorem exists_normalized (φ : Module.Dual ℚ (H2 Y)) (p : Y) :
    ∃ a, Rep a φ ∧ ∀ (B : Type) [TopologicalSpace B],
      (inc (ContinuousMap.const B p)).f 2 ≫ a = 0 := by
  let c := ContinuousMap.const Y p
  obtain ⟨a,ha⟩ := exists_rep φ
  refine ⟨a - (inc c).f 2 ≫ a,?_,?_⟩
  · have hr : Rep ((inc c).f 2 ≫ a) ((FundamentalPair.push c).dualMap φ) := ha.pull c
    rw [show FundamentalPair.push c = 0 from push_const_zero _ _] at hr
    intro z
    change a _ - ((inc c).f 2 ≫ a) _ = _
    rw [ha z,hr z]
    simp
  · intro B _
    have h : (inc (ContinuousMap.const B p)).f 2 ≫ (inc c).f 2 =
        (inc (ContinuousMap.const B p)).f 2 := by
      unfold inc
      rw [← comp_f,← singular.map_comp]
      rfl
    rw [Preadditive.comp_sub,← Category.assoc,h,sub_self]

theorem normalized_on (f : C(B,Y)) (p : Y) (U : Set B)
    (hf : ∀ x ∈ U, f x = p) {a : (chains (TopCat.of Y)).X 2 ⟶ Q}
    (h : ∀ (X : Type) [TopologicalSpace X], (inc (ContinuousMap.const X p)).f 2 ≫ a = 0) :
    (singular.map (OpenCover.into U)).f 2 ≫ (inc f).f 2 ≫ a = 0 := by
  have he : OpenCover.into U ≫ TopCat.ofHom f = TopCat.ofHom (ContinuousMap.const ↥U p) := by
    ext x
    exact hf x x.prop
  unfold inc
  rw [← Category.assoc,← comp_f,← singular.map_comp,he]
  exact h _

theorem cap4_zero (Y : TopCat.{0}) : cap4 (Y := Y) 0 = 0 := by
  simpa using cap4_smul (Y := Y) 0 (0 : (chains Y).X 2 ⟶ Q)

theorem capMap_mixed (t : Q ⟶ (chains (TopCat.of B)).X 4)
    (ht : t ≫ (chains (TopCat.of B)).d 4 3 = 0)
    (f : C(B,Y)) (g : C(B,Z)) (p : Y) (q : Z) (U V : Set B)
    (hf : ∀ x ∈ U, f x = p) (hg : ∀ x ∈ V, g x = q)
    (u : Q ⟶ (chains (TopCat.of ↥U)).X 4) (v : Q ⟶ (chains (TopCat.of ↥V)).X 4)
    (h : t = u ≫ (singular.map (OpenCover.into U)).f 4 +
      v ≫ (singular.map (OpenCover.into V)).f 4)
    (φ : Module.Dual ℚ (H2 Y)) (ψ : Module.Dual ℚ (H2 Z)) :
    (FundamentalPair.push g).dualMap ψ
      (capMap t ht ((FundamentalPair.push f).dualMap φ)) = 0 := by
  obtain ⟨a,ha,za⟩ := exists_normalized φ p
  obtain ⟨b,hb,zb⟩ := exists_normalized ψ q
  have hu := normalized_on f p U hf za
  have hv := normalized_on g q V hg zb
  rw [capMap_eval t ht (ha.pull f) (hb.pull g),h,Preadditive.add_comp,
    Category.assoc u,Category.assoc v,cap4_natural,cap4_natural,hu,cap4_zero,
    Limits.zero_comp,Limits.comp_zero,zero_add,Category.assoc v,Category.assoc,hv,
    Limits.comp_zero,Limits.comp_zero]
  rfl

end Chiral.Relative
