-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.MarkedExterior
public import ChiralBand.Joint.CharacterHandles
public import ChiralBand.Joint.LensTowerCyclic
public import ChiralBand.Joint.RealHandleHausdorff
public import Mathlib.Data.Rat.Floor

@[expose] public section

/-! A space with a two-handle description from each end, and the condition that its
fundamental group maps onto a group of order three (`HasCharacter`). -/
noncomputable section
namespace Chiral
open CapHomology CapHomology.RealHandle LensTower LensTower.Cyclic

/-- Topological data, with a two-handle description from each end. -/
structure TwoEnded where
  W : Type
  [top : TopologicalSpace W]
  A : Bool → Adjunction W L9 1

attribute [instance] TwoEnded.top

namespace TwoEnded
variable (T : TwoEnded)

instance connected : PathConnectedSpace T.W := HandleChart.connected (T.A false)
instance locally : LocallyPathConnectedSpace T.W := HandleChart.locally (T.A false)

def HasCharacter : Prop :=
  ∃ (b : T.W) (χ : FundamentalGroup T.W b →* Deck), Function.Surjective χ

end TwoEnded

end Chiral
