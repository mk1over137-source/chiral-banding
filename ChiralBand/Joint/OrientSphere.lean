-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.OrientCircle

@[expose] public section

/-! The antipodal cover computes the top and next homology of the three-sphere.
Rational transfer gives the corresponding bounds on both lens spaces. -/
noncomputable section
namespace Chiral.Orient
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CapHomology LensTower
open CapHomology.SphereCuts

theorem sphere_shift (n : ℕ) (hn : n ≠ 0) :
    Nonempty ((chains (TopCat.of S3)).homology (n+2) ≅ (chains (TopCat.of S1)).homology n) := by
  obtain ⟨_,b,c,_⟩ := Mesh.smallSpheres_proved
  have : Fact (Module.finrank ℝ LensTower.V = 3 + 1) := ⟨dimV⟩
  have : Fact (Module.finrank ℝ (R 3) = 2 + 1) := ⟨by simp [R]⟩
  exact ⟨punctureShift 3 c (n+1) (by omega) ≪≫ homologyIso (overlapEquiv 3 c) (n+1) ≪≫
    punctureShift 2 b n hn ≪≫ homologyIso (overlapEquiv 2 b) n⟩

theorem sphere_four : IsZero ((chains (TopCat.of S3)).homology 4) :=
  (circle_high 1 one_ne_zero).of_iso (sphere_shift 2 (by decide)).some

theorem sphere_three : AtMost ((chains (TopCat.of S3)).homology 3) 1 := by
  obtain ⟨a,_,_,ha,_⟩ := Mesh.smallSpheres_proved
  exact (circleBound a ha).transport (sphere_shift 1 one_ne_zero).some

theorem descent {E X G : Type} [TopologicalSpace E] [TopologicalSpace X] [Group G]
    [MulAction G E] [Finite G] {p : E → X} (hp : IsQuotientCoveringMap p G) :
    Epi (homologyMap (singular.map (CapHomology.quotientMap hp)) 3) := by
  let := Fintype.ofFinite G
  let d := quotientDeck hp
  have hc : d.transfer ≫ singular.map (CapHomology.quotientMap hp) = 𝟙 _ :=
    d.transfer_projection
  have hs : Epi (homologyMap d.transfer 3 ≫
      homologyMap (singular.map (CapHomology.quotientMap hp)) 3) := by
    erw [← homologyMap_comp,hc,homologyMap_id]
    change Epi (𝟙 (H3 X))
    infer_instance
  exact epi_of_epi (homologyMap d.transfer 3) _

theorem lens_bound {X G : Type} [TopologicalSpace X] [Group G] [MulAction G S3] [Finite G]
    {p : S3 → X} (hp : IsQuotientCoveringMap p G) : AtMost (H3 X) 1 := by
  have := descent hp
  exact sphere_three.quotient (homologyMap (singular.map (CapHomology.quotientMap hp)) 3)

theorem lens_three : AtMost ((chains (TopCat.of L3)).homology 3) 1 := lens_bound covering3

theorem lens_nine : AtMost ((chains (TopCat.of L9)).homology 3) 1 := lens_bound covering9

end Chiral.Orient
