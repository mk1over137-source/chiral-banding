-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.CapHomologySmall

@[expose] public section

noncomputable section
namespace CapHomology.Mesh
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Simplicial

/-- Two natural degrees of a subdivision operator. The homotopy and all higher degrees are
constructed in Joint/CapMeshHomotopy.lean. -/
structure Operators where
  one (X : TopCat.{0}) : (chains X).X 1 ⟶ (chains X).X 1
  two (X : TopCat.{0}) : (chains X).X 2 ⟶ (chains X).X 2
  d₁ (X : TopCat.{0}) : one X ≫ (chains X).d 1 0 = (chains X).d 1 0
  d₂ (X : TopCat.{0}) : two X ≫ (chains X).d 2 1 = (chains X).d 2 1 ≫ one X
  nat₁ {X Y : TopCat.{0}} (f : X ⟶ Y) :
    one X ≫ (singular.map f).f 1 = (singular.map f).f 1 ≫ one Y
  nat₂ {X Y : TopCat.{0}} (f : X ⟶ Y) :
    two X ≫ (singular.map f).f 2 = (singular.map f).f 2 ≫ two Y
  fine₁ (X : Type) [MetricSpace X] (z : Cuts.S X _⦋1⦌) :
    (Cuts.S X).ιChainComplex z ≫ one (TopCat.of X) ∈ pieces z (1/2)
  fine₂ (X : Type) [MetricSpace X] (z : Cuts.S X _⦋2⦌) :
    (Cuts.S X).ιChainComplex z ≫ two (TopCat.of X) ∈ pieces z (1/2)

end CapHomology.Mesh
