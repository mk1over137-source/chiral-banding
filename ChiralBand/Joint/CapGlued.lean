-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.CapRim
public import ChiralBand.Joint.GlueCoverTwo
public import ChiralBand.Joint.CylinderEquiv
public import ChiralBand.Joint.CylinderSplit

@[expose] public section

/-! Two copies of the marked free cap on the specific trace obtained
from a smooth band. No manifold, cycle or bordism hypothesis is needed. -/
noncomputable section
namespace Chiral.Cap
open Topology LensTower LensTower.Cyclic FreePlug GlueCover DoubleCyl

variable (R : SmoothData) {b : R.surgery.trace.W}
  (χ : FundamentalGroup R.surgery.trace.W b →* Deck) (hs : Function.Surjective χ)

def ends (i : Fin 2) : C(L3,Total χ) := (liftEnd R.surgery.trace χ hs i).choose

theorem squares : Cartesian (both (ends R χ hs)) (both (bottom R.surgery.trace))
    (two lens) (drop R.surgery.trace χ) :=
  bothCartesian (fun i => (liftEnd R.surgery.trace χ hs i).choose_spec)

abbrev Base := D (both (bottom R.surgery.trace)) (two lowRim)
abbrev Top := D (both (ends R χ hs)) (two rim)

def projection : C(Top R χ hs,Base R) :=
  GlueCover.project (squares R χ hs) capSquare.two

theorem lowerHaus : T2Space Lower := by infer_instance
attribute [local instance] lowerHaus

theorem baseCompact : CompactSpace (Base R) := by
  have := traceCompact R
  infer_instance
theorem baseHaus : T2Space (Base R) := by
  have := traceHaus R
  infer_instance
theorem totalCompact : CompactSpace (Top R χ hs) := by
  have := traceCompact R
  have := topCompact R.surgery.trace χ
  infer_instance
theorem totalHaus : T2Space (Top R χ hs) := by
  have := traceHaus R
  have := topHaus R.surgery.trace χ
  infer_instance

theorem covering : IsCoveringMap (projection R χ hs) := by
  have := traceCompact R
  have := traceHaus R
  have := topCompact R.surgery.trace χ
  have := topHaus R.surgery.trace χ
  exact GlueCover.cover (squares R χ hs) capSquare.two
    (HandleChart.cyclicCover (R.surgery.trace.A false) χ) (twoCover FreePlug.covering)

theorem degree (x : Base R) : Nat.card (projection R χ hs ⁻¹' {x}) = 3 :=
  GlueCover.degree (squares R χ hs) capSquare.two (Cyclic.degree χ)
    (twoDegree (q := FreePlug.π) FreePlug.degree) x

end Chiral.Cap
