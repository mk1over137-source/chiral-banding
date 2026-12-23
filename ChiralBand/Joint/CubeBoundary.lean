-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.EdgeWeight

@[expose] public section

/-!
# Weights on singular edges

A `Weight` assigns to each singular edge an element of `ZMod 3`, with equal sums along the two
routes across every singular square. `cup` is the product of two weights on a square. The
products are applied to the marked torus of the exterior in Joint/TorusTest.lean.
-/
noncomputable section
namespace Exterior
open scoped unitInterval
open FreeAddCommGroup
variable {X : Type} [TopologicalSpace X]
abbrev Edge (X : Type) [TopologicalSpace X] := C(I,X)
abbrev Sq (X : Type) [TopologicalSpace X] := C(I × I,X)

def horiz (s : Sq X) (y : I) : Edge X := ⟨fun t ↦ s (t,y),by fun_prop⟩
def vert (s : Sq X) (x : I) : Edge X := ⟨fun t ↦ s (x,t),by fun_prop⟩

structure Weight (X : Type) [TopologicalSpace X] where
  w : Edge X → ZMod 3
  closed : ∀ s : Sq X, w (horiz s 0) + w (vert s 1) = w (vert s 0) + w (horiz s 1)
  zero : ∀ x, w (.const I x) = 0

namespace Weight
variable (a b : Weight X)

def cup (s : Sq X) : ZMod 3 :=
  a.w (horiz s 0) * b.w (vert s 1) - a.w (vert s 0) * b.w (horiz s 1)

end Weight
end Exterior
