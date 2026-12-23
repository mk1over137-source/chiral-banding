-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PillowCarry
public import ChiralBand.Joint.PillowTaper

@[expose] public section

/-!
# The second marked-tangle chart in the actual band box

The incoming and outgoing charts have the same entire boundary map
after exchanging the two circle coordinates. The wall-fixing adjustment
is made before applying the incoming chart. This accounts for the
specific widening used in the smooth band chart.
-/
noncomputable section
namespace Pillow
open CapHomology (S1)
open CapHomology.RealHandle Topology
open scoped unitInterval ComplexConjugate

open Set Chiral SphereBand

variable (R : SmoothData)

def alignment : Alignment R :=
  ⟨(realign R).choose,(realign R).choose_spec.1,(realign R).choose_spec.2.1,
    (realign R).choose_spec.2.2⟩

def chart2 : Ball ≃ₜ ↥R.ball := (alignment R).chart

theorem chart2_wall (p : Ball) : (chart2 R p).val ∈ R.exterior ↔ p ∈ wall :=
  (alignment R).chart_wall p

theorem chart2_branch (p : Ball) :
    (chart2 R p).val ∈ includeSet R.J ↔ p ∈ branch :=
  (alignment R).chart_branch p

theorem chart2_boundary (z : Torus) :
    chart2 R (boundary z.swap) = chart R (boundary z) :=
  (alignment R).chart_boundary z

end Pillow
