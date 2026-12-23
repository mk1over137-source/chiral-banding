-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.CylinderBounds
public import ChiralBand.Joint.PlugCover

@[expose] public section

/-! Bounds for the second Betti numbers of the free plug and its quotient. `upperBound` bounds
the plug by three, given bounds for its two parts. The projection to the quotient is surjective
on rational second homology by transfer, so the same bound holds there (`lowerBound`). -/
noncomputable section
namespace FreePlug
open Chiral CapHomology GlueCover DoubleCyl
open CategoryTheory CategoryTheory.Limits HomologicalComplex

theorem upperBound (hP : AtMost (H2 Plane) 1) (hS : AtMost (H2 Shell) 2) :
    AtMost (H2 Upper) 3 :=
  DoubleCyl.bound (seams inner) (seams face) seamH1 hS hP

theorem transfer_epi {E X G : Type} [TopologicalSpace E] [TopologicalSpace X] [Group G]
    [MulAction G E] [Finite G] {p : E → X} (hp : IsQuotientCoveringMap p G) :
    Epi (homologyMap (singular.map (CapHomology.quotientMap hp)) 2) := by
  let := Fintype.ofFinite G
  let d := quotientDeck hp
  have hc : d.transfer ≫ singular.map (CapHomology.quotientMap hp) = 𝟙 _ :=
    d.transfer_projection
  have hs : Epi (homologyMap d.transfer 2 ≫
      homologyMap (singular.map (CapHomology.quotientMap hp)) 2) := by
    erw [← homologyMap_comp,hc,homologyMap_id]
    change Epi (𝟙 (H2 X))
    infer_instance
  exact epi_of_epi (homologyMap d.transfer 2) _

theorem surjective : Function.Surjective (induced π) :=
  (ModuleCat.epi_iff_surjective _).mp (transfer_epi (quotCover inner_map face_map))

theorem lowerBound (h : AtMost (H2 Upper) 3) : AtMost (H2 Lower) 3 := by
  have := h.finite
  exact ⟨Module.Finite.of_surjective _ surjective,
    (LinearMap.finrank_le_finrank_of_surjective surjective).trans h.rank⟩

end FreePlug
