-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.BranchMono

@[expose] public section

/-! The actual trace reverses the two marked end classes. Every lower
cap packet closes to one global class with both prescribed pinches.
Its sign test is independent of the end and the covering character. -/
noncomputable section
namespace Chiral.Branch
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open SphereBand LensTower Relative Orient
open CapHomology hiding Deck
open Topology Set
open Cap LocalForm LensTower.Cyclic

theorem glued_caps (R : SmoothData) (z : Cn L9 3) (hz : bd z = 0)
    (a : Cn FreePlug.Lower 4) (ha : bd a = send lowRim z) :
    ∃ u : H4 (Cap.Base R),
      (∀ i, push4 (basePinch R i) u = closedSector lowRim z hz a ha) ∧
      ∀ (b : R.surgery.trace.W) (χ : FundamentalGroup R.surgery.trace.W b →* Deck)
        (hs : Function.Surjective χ) (d : Directions),
        (∀ i, tests (piece R χ hs u i) d) ↔
          PositiveSector (closedSector lowRim z hz a ha) d := by
  obtain ⟨u,hu⟩ := glued (bottom R.surgery.trace) lowRim z hz a ha
    (opposite_of_degrees R projection_mono reflection_sign z hz)
  refine ⟨u,hu,fun b χ hs d => ⟨fun h => ?_,fun h i => ?_⟩⟩
  · exact (end_tests_iff R χ hs u _ 0 (hu 0) d).mp (h 0)
  · exact (end_tests_iff R χ hs u _ i (hu i) d).mpr h

end Chiral.Branch
