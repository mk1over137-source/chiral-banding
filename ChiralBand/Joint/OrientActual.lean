-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.OrientGlobal
public import ChiralBand.Joint.GlobalCriterion

@[expose] public section

/-! An identical signed lower cap suffices at both ends. Its one positivity
test is independent of the choice of character on the trace. -/
noncomputable section
namespace Chiral.Orient
open Pinch Relative FreePlug LensTower Cap LocalForm
open CapHomology hiding Deck
open LensTower.Cyclic

variable (R : SmoothData) {b : R.surgery.trace.W}
  (χ : FundamentalGroup R.surgery.trace.W b →* Deck) (hs : Function.Surjective χ)
  (u : H4 (Cap.Base R)) (v : H4 (Cone lowRim))

def PositiveSector (d : Directions) : Prop :=
  ∀ x : Calibration.V 3, x ≠ 0 → 0 < sqr v (coneDescend (tripleMap d x))

theorem end_tests_iff (i : Fin 2) (e : push4 (basePinch R i) u = v) (d : Directions) :
    tests (piece R χ hs u i) d ↔ PositiveSector v d := by
  rw [tests_iff, PositiveSector]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro _
  rw [← evaluate_piece]
  have h := cone_descend_eval R χ hs u i (tripleMap d x) (tripleMap d x)
  rw [e] at h
  change sqr v (coneDescend (tripleMap d x)) = sqr (piece R χ hs u i) (tripleMap d x) / 3 at h
  rw [h,div_pos_iff_of_pos_right (by norm_num : (0:ℚ) < 3)]

end Chiral.Orient
