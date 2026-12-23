-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.GlobalSquare

@[expose] public section

/-! A positive leading entry and a positive binary determinant suffice
for the shell block. The projective direction is orthogonal to both. -/
namespace Chiral.LocalForm

def block (a b c s : ℚ) (x : Calibration.V 3) :=
  a * x 0 ^ 2 + (c - a - b) * x 0 * x 1 + b * x 1 ^ 2 + s * x 2 ^ 2

theorem block_pos (a b c s : ℚ) (ha : 0 < a) (hdet : (c-a-b)^2 < 4*a*b)
    (hs : 0 < s) (x : Calibration.V 3) (hx : x ≠ 0) : 0 < block a b c s x := by
  by_cases h1 : x 1 = 0
  · simp only [block,h1,mul_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,add_zero]
    by_cases h0 : x 0 = 0
    · have h2 : x 2 ≠ 0 := by
        intro h2
        apply hx
        funext i
        fin_cases i
        · exact h0
        · exact h1
        · exact h2
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le (sq_nonneg _))
        (mul_pos hs (sq_pos_of_ne_zero h2))
    exact add_pos_of_pos_of_nonneg (mul_pos ha (sq_pos_of_ne_zero h0))
      (mul_nonneg hs.le (sq_nonneg _))
  have h4 : 0 < 4*a := by positivity
  apply pos_of_mul_pos_right _ h4.le
  rw [show 4*a * block a b c s x =
      (2*a*x 0 + (c-a-b)*x 1)^2 + (4*a*b - (c-a-b)^2)*x 1^2 + 4*a*s*x 2^2 by
    unfold block
    ring]
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sub_pos.mpr hdet) (sq_pos_of_ne_zero h1)))
    (mul_nonneg (mul_pos h4 hs).le (sq_nonneg _))

theorem block_iff (a b c s : ℚ) :
    (0 < a ∧ (c-a-b)^2 < 4*a*b ∧ 0 < s) ↔ ∀ x, x ≠ 0 → 0 < block a b c s x := by
  constructor
  · rintro ⟨ha,hd,hs⟩
    exact block_pos a b c s ha hd hs
  intro h
  have ha : 0 < a := by
    have h0 : (![1,0,0] : Calibration.V 3) ≠ 0 := fun e =>
      one_ne_zero (congrFun e 0)
    simpa [block] using h _ h0
  have hs : 0 < s := by
    have h2 : (![0,0,1] : Calibration.V 3) ≠ 0 := fun e =>
      one_ne_zero (congrFun e 2)
    simpa [block] using h _ h2
  refine ⟨ha,?_,hs⟩
  have hv : (![-(c-a-b),2*a,0] : Calibration.V 3) ≠ 0 := by
    intro e
    have : 2*a = 0 := congrFun e 1
    linarith
  have hp := h _ hv
  rw [show block a b c s ![-(c-a-b),2*a,0] = a * (4*a*b - (c-a-b)^2) by
    simp [block]
    ring] at hp
  exact sub_pos.mp (pos_of_mul_pos_right hp ha.le)

end Chiral.LocalForm
