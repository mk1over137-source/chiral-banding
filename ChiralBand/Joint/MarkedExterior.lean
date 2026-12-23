-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.CubeBoundary
public import ChiralBand.Joint.EdgeKernels
public import ChiralBand.Joint.AttachCircle
public import ChiralBand.Joint.HandleChart

@[expose] public section

/-!
# Extending a character over a handle attachment

A character on the lens space gives a weight on the edges of a space over it (`weight`).
If the character is surjective and its weight on an attaching longitude is zero, then the
space with the handle attached has a surjective character (`extend`).
The character of the trace is obtained from this in TorusTest.lean.
-/
noncomputable section
namespace Exterior
open CapHomology CapHomology.RealHandle LensTower LensTower.Cyclic
open scoped unitInterval ContinuousMap

variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W]

def weight {b : L9} (χ : FundamentalGroup L9 b →* Deck) (f : C(X,L9)) : Weight X where
  w := EdgeWeight.w χ f
  closed := EdgeWeight.square χ f
  zero x := congrArg Multiplicative.toAdd (Cyclic.wt_refl χ (f x))

/-- The two directions on a marked boundary square become attaching
longitudes in the two fillings. A choice of path represents one full turn. -/
structure Longitude (B : Adjunction W L9 1) (a : Edge X) where
  f : C(X,L9)
  d : Disk
  t : S1
  along : ∃ p : Path (B.attachingCircle d t) (B.attachingCircle d t),
    p.toContinuousMap = f.comp a ∧ Path.Homotopic.Quotient.mk p =
    (FundamentalGroup.map (B.attachingCircle d) t
      (PiHandle.generator (ContinuousMap.HomotopyEquiv.refl S1) t)).toPath

theorem extend {B : Adjunction W L9 1} {a : Edge X} (u : Longitude B a)
    (χ : FundamentalGroup L9 (B.attachingCircle u.d u.t) →* Deck)
    (hχ : Function.Surjective χ) (hz : (weight χ u.f).w a = 0) :
    ∃ (b : W) (ψ : FundamentalGroup W b →* Deck), Function.Surjective ψ := by
  have := HandleChart.locally B
  exact B.characterOfAttachingCircle (HandleChart.chartsU B) u.d u.t
    (EdgeWeight.power χ u.f a hχ _ u.along hz)

end Exterior
