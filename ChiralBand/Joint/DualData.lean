-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.RealHandleHausdorff

@[expose] public section

noncomputable section
namespace Dual
open CapHomology CapHomology.RealHandle LensTower Topology
open scoped unitInterval

structure Polar where
  q : C(S1 × I, Disk)
  onto : Function.Surjective q
  eq : ∀ s a s' a', q (s,a) = q (s',a') ↔ a = a' ∧ (a = 0 ∨ s = s')

variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W]

/-- A filling of the exterior in the indicated marking. -/
structure Filling (D : Polar) (j : C(S1 × S1,X)) where
  i : C(X,L9)
  a : C(Face 1,L9)
  inj : Function.Injective i
  emb : IsEmbedding a
  cover : ∀ y, (∃ x, i x = y) ∨ (∃ z, a z = y)
  seam : ∀ x s t r, i x = a ((0,D.q (s,r)),t) ↔ x = j (s,t) ∧ r = 1

end Dual
