-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.CapCompatibility
public import ChiralBand.Joint.CylinderTransfer

@[expose] public section

/-! The numerical bounds use no manifold data on either capped space. -/
noncomputable section
namespace Chiral.Cap
open CapHomology LensTower LensTower.Cyclic FreePlug GlueCover DoubleCyl Module
open Calibration

theorem twice {A : Type} [TopologicalSpace A] (h : AtMost (H2 A) 3) :
    AtMost (H2 (Fin 2 × A)) 6 := by
  have := h.finite
  refine ⟨Module.Finite.equiv (splitTwo A).symm,?_⟩
  rw [(splitTwo A).finrank_eq,finrank_prod]
  exact Nat.add_le_add h.rank h.rank

variable (R : SmoothData) {b : R.surgery.trace.W}
  (χ : FundamentalGroup R.surgery.trace.W b →* Deck) (hs : Function.Surjective χ)

theorem spaces (h : AtMost (H2 Upper) 3) :
    AtMost (H2 (Base R)) 7 ∧ AtMost (H2 (Top R χ hs)) 9 := by
  have := Cyclic.pathConnected χ hs
  obtain ⟨d,u⟩ := (R.surgery.trace.A false).rankBounds
    (HandleChart.cyclicCover (R.surgery.trace.A false) χ) (Cyclic.degree χ)
  exact ⟨DoubleCyl.bound _ _ (CapCover.copies 2 1 Mesh.lens_nine.h₁) d
    (twice (lowerBound h)), DoubleCyl.bound _ _ (CapCover.copies 2 1 Mesh.lens_three.h₁)
      u (twice h)⟩

end Chiral.Cap
