-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.CylinderTransfer

@[expose] public section

/-! For a finite quotient covering whose deck transformations act as
the identity on rational singular homology in degree n, the inverse of
the induced map in this degree is the normalized transfer. -/
noncomputable section
namespace CapHomology.Deck
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology

variable {E X : SSet.{0}} {p : E ⟶ X} {G : Type} [Group G] [Fintype G]
    (d : Deck p G)

theorem projection_transfer_eq :
    SSet.chainComplexMap p Q ≫ d.transfer =
      (Fintype.card G : ℚ)⁻¹ • ∑ g : G, SSet.chainComplexMap (d.deck g) Q := by
  apply HomologicalComplex.Hom.ext
  funext n
  change (SSet.chainComplexMap p Q).f n ≫ d.transferF n =
    (HomologicalComplex.eval V (.down ℕ) n).map
      ((Fintype.card G : ℚ)⁻¹ • ∑ g : G, SSet.chainComplexMap (d.deck g) Q)
  rw [d.projection_transferF,Functor.map_smul,Functor.map_sum]
  rfl

def transferIso (n : ℕ)
    (h : ∀ g : G, homologyMap (SSet.chainComplexMap (d.deck g) Q) n = 𝟙 _) :
    (E.chainComplex Q).homology n ≅ (X.chainComplex Q).homology n where
  hom := homologyMap (SSet.chainComplexMap p Q) n
  inv := homologyMap d.transfer n
  inv_hom_id := by rw [← homologyMap_comp,d.transfer_projection,homologyMap_id]
  hom_inv_id := by
    rw [← homologyMap_comp,d.projection_transfer_eq]
    change (homologyFunctor V (.down ℕ) n).map _ = _
    rw [Functor.map_smul,Functor.map_sum]
    change (Fintype.card G : ℚ)⁻¹ •
      ∑ g : G, homologyMap (SSet.chainComplexMap (d.deck g) Q) n = _
    simp only [h,Finset.sum_const,Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℚ,inv_smul_smul₀]
    exact_mod_cast (Fintype.card_ne_zero (α := G))

end CapHomology.Deck
