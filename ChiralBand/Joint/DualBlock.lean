-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.DualData
public import ChiralBand.Joint.RadialSwap

@[expose] public section

noncomputable section
namespace Dual
open CapHomology CapHomology.RealHandle LensTower Topology
open scoped unitInterval
variable {X : Type} [TopologicalSpace X]

structure Block (j : C(S1 × S1,X)) (W : Type) [TopologicalSpace W] where
  p : C(X × I,W)
  h : C(S1 × S1 × I × I,W)
  inj : Function.Injective p
  cover : ∀ w, (∃ z, p z = w) ∨ (∃ z, h z = w)
  seam : ∀ x u s t a b, p (x,u) = h (s,t,a,b) ↔ x = j (s,t) ∧ a = 1 ∧ b = hi u
  eq : ∀ s t a b s' t' a' b', h (s,t,a,b) = h (s',t',a',b') ↔
    a = a' ∧ b = b' ∧ (a = 0 ∨ s = s') ∧ (b = 0 ∨ t = t')

end Dual
