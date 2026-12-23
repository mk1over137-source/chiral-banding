-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PowerStep

@[expose] public section

/-! Raising either complex coordinate to a natural power multiplies the
induced map on H₃ by that power, relative to the original pair. -/
noncomputable section
namespace FreePlug.Power
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology
open LensTower Chiral.Relative Chiral.Orient Detect
open scoped ComplexConjugate unitInterval

variable (s : Bool) (x y : C(S3,ℂ)) (p : ∀ w, y w = 0 → ‖x w‖ = 1)

theorem negate {a : ∀ w, y w = 0 → (-x) w ≠ 0}
    {b : ∀ w, y w = 0 → flat (-x) w ≠ 0} (e : ∀ w, y w = 0 → ‖x w‖ = 1) :
    pushThree (wrap s (-x) y a) = pushThree (wrap s (flat (-x)) y b) := by
  have h (w : S3) (q : y w = 0) : ‖(-x) w‖ = 1 := by simp [e w q]
  simpa only [pow_one] using (to_flat s (-x) y 1 (a := by simpa only [pow_one] using a)
    (b := by simpa only [pow_one] using b) h)

include p in
theorem power (n : ℕ) (hx : ∀ w, y w = 0 → x w ≠ 0) (hn : ∀ w, y w = 0 → (x^n) w ≠ 0) :
    pushThree (wrap s (x^n) y hn) = n • pushThree (wrap s x y hx) := by
  induction n with
  | zero => simpa using trivial s y
  | succ n ih =>
    have u (w : S3) (e : y w = 0) : (x^n) w ≠ 0 := pow_ne_zero _ (hx w e)
    have v (w : S3) (e : y w = 0) : (flat x^n) w ≠ 0 := pow_ne_zero _ (flat_ne x y p w e)
    have k (w : S3) (e : y w = 0) : ‖(-x) w‖ = 1 := by simp [p w e]
    have b := flat_ne (-x) y k
    have h := separate s x y _ _ v b
      (fun w e => by rw [pow_apply,show flat x w = 1 from blend_end (x w) e,one_pow])
      (fun w e => blend_end _ e)
    have hn' (w : S3) (e : y w = 0) : (-(x^(n+1))) w ≠ 0 := neg_ne_zero.mpr (hn w e)
    have a (w : S3) (e : y w = 0) : (-x) w ≠ 0 := neg_ne_zero.mpr (hx w e)
    rw [← to_flat s x y n (a := u) p,← negate s x y (a := a) p,← to_neg s x y (a := hx),
      ← step s x y n p (a := hn'),← to_neg s (x^(n+1)) y (a := hn),ih u] at h
    exact h.trans (succ_nsmul _ _).symm

end FreePlug.Power
