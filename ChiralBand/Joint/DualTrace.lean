-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.DualForward
public import ChiralBand.Joint.DualBackward
public import ChiralBand.Joint.DualReverse
public import ChiralBand.Joint.DualPolar
public import ChiralBand.Joint.CharacterTrace

@[expose] public section

/-!
# From two distance-one fillings to the trace

The trace is the actual quotient of the incoming collar and one handle. The dual attachment is
constructed on this same quotient, so `trace` has a two-handle description from each end. The
character of the trace is obtained in Joint/TorusSolved.lean, and the rank bounds for the
trace and its three-sheeted cover are in Joint/CharacterHandles.lean.
-/
noncomputable section
namespace Dual
open CapHomology (S1)
open CapHomology.RealHandle LensTower LensTower.Cyclic Chiral Topology
open scoped unitInterval

structure Pair where
  X : Type
  [top : TopologicalSpace X]
  [compact : CompactSpace X]
  j : C(S1 × S1,X)
  F : Filling standard j
  G : Filling standard (swap j)

attribute [instance] Pair.top Pair.compact

namespace Pair
variable (M : Pair)

abbrev W := Ordinary.Trace M.F.a

instance haus : T2Space M.W := Ordinary.hausdorff M.F.a M.F.emb

def first : Adjunction M.W L9 1 := Ordinary.adjunction M.F.a M.F.emb

def common : Block M.j M.W := Forward.block M.F M.first rfl

def second : Adjunction M.W L9 1 := Backward.adjunction M.G M.common.reverse

def trace : TwoEnded where
  W := M.W
  A := fun t ↦ if t then M.second else M.first

theorem exterior_paths (x : M.X) (u : I) :
    M.second.collar (M.G.i x,u) = M.first.collar (M.F.i x,σ u) := by
  rw [second,Backward.collar_exterior]
  rfl

end Pair
end Dual
