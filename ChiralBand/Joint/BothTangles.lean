-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.SlitAtlas
public import ChiralBand.Joint.SlitTangle

@[expose] public section

/-! Both actual marked solid tori from a band witness. No lifting,
monodromy, local chart or marking hypotheses occur in this result. -/
noncomputable section
namespace Chiral.SmoothData
open SphereBand LensTower MatchBoundary Topology Set
open CapHomology (S1)
open scoped unitInterval

def tangles (R : SmoothData) : Slices R := by
  have := Pillow.regularLocal
  exact ⟨R.back,Pillow.chart2_boundary R,
    R.front.slice R.left R.before Pillow.regularAtlas Pillow.half Pillow.half_open
      Pillow.half_mem Pillow.half_eq,
    R.back.slice R.right R.after Pillow.regularAtlas Pillow.half Pillow.half_open
      Pillow.half_mem Pillow.half_eq⟩

end Chiral.SmoothData
