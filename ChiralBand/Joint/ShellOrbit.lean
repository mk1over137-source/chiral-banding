-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.ShellPair
public import ChiralBand.Joint.ShellTurn

@[expose] public section

/-! A nonzero class from a pair of charts moves to a complementary summand. -/
noncomputable section
namespace FreePlug.A2
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology
open Chiral Chiral.Calibration Chiral.Pinch DoubleCyl LensTower

theorem independent_charts {h : H} (ne : h ≠ 1) :
    Function.Injective (CapCover.raw (firstPair h) (nextPair h)) := by
  apply raw_inj
  · exact OpenCover.mono_all _ _ 2 ((panel_open _).union (panel_open _))
      ((panel_open _).union (panel_open _)) (covers ne)
  · rw [meet ne]
    exact (panelVanishing h).h₂

theorem turn_moves {h : H} (ne : h ≠ 1) :
    ∃ x : H2 X, induced (turn h) x ≠ x := by
  have nn : Nontrivial (H2 ↥(firstPair h)) := Module.nontrivial_of_finrank_pos
    (show 0 < Module.finrank ℚ (H2 ↥(firstPair h)) by rw [firstPair,two_charts ne.symm]; decide)
  obtain ⟨x,hx⟩ := exists_ne (0 : H2 ↥(firstPair h))
  let i := inclusion (firstPair h)
  let j := inclusion (nextPair h)
  refine ⟨induced i x,fun e => hx ?_⟩
  have eq : induced j (induced (nextTurn h) x) = induced i x := by
    rw [induced_comp]
    rw [induced_comp] at e
    exact e
  have he : CapCover.raw (firstPair h) (nextPair h) (x,0) =
      CapCover.raw (firstPair h) (nextPair h) (0,induced (nextTurn h) x) := by
    change induced i x + induced j 0 = induced i 0 + induced j (induced (nextTurn h) x)
    rw [map_zero,map_zero,add_zero,zero_add,eq]
  exact (Prod.mk.inj (independent_charts ne he)).1

end FreePlug.A2
