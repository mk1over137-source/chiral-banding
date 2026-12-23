-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.GlobalPolar
public import ChiralBand.Joint.GlobalPair
public import ChiralBand.Joint.PinchSplit

@[expose] public section

/-! The tests on the six directions hold exactly when the form is positive on every linear
combination of them whose coefficients are not all zero (`positive_iff`). -/
noncomputable section
namespace Chiral
open Module LensTower LensTower.Cyclic Relative Calibration
open CapHomology hiding Deck

namespace LocalForm

theorem polynomial_zero {v : H4 (Pinch.Cone FreePlug.rim)} (d : Directions) :
    polynomial v d 0 = 0 := by simp [polynomial,block]

variable (R : SmoothData) {b : R.surgery.trace.W}
  (χ : FundamentalGroup R.surgery.trace.W b →* Deck) (hs : Function.Surjective χ)
  (u : H4 (Cap.Base R))

theorem positive_iff (d : Fin 2 → Directions) :
    (∀ i, tests (piece R χ hs u i) (d i)) ↔
      ∀ x, x ≠ 0 → 0 < sqr u (embedBoth R d x) := by
  constructor
  · intro h x hx
    rw [global_polynomial R χ hs]
    apply div_pos _ (by norm_num)
    have pos (i : Fin 2) := (tests_iff _ _).mp (h i)
    by_cases e : x.1 = 0
    · have e' : x.2 ≠ 0 := fun k => hx (Prod.ext e k)
      rw [e,polynomial_zero,zero_add]
      exact pos 1 _ e'
    by_cases f : x.2 = 0
    · rw [f,polynomial_zero,add_zero]
      exact pos 0 _ e
    exact add_pos (pos 0 _ e) (pos 1 _ f)
  intro h i
  apply (tests_iff _ _).mpr
  intro x hx
  fin_cases i
  · have hz := h (x,0) (fun e => hx (congrArg Prod.fst e))
    rw [global_polynomial R χ hs] at hz
    simp only [polynomial_zero,add_zero] at hz
    exact (div_pos_iff_of_pos_right (by norm_num : (0:ℚ) < 3)).mp hz
  · have hz := h (0,x) (fun e => hx (congrArg Prod.snd e))
    rw [global_polynomial R χ hs] at hz
    simp only [polynomial_zero,zero_add] at hz
    exact (div_pos_iff_of_pos_right (by norm_num : (0:ℚ) < 3)).mp hz

end LocalForm
open LocalForm

end Chiral
