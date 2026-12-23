-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PowerSplit

@[expose] public section

/-! Splitting off one factor in a coordinate power. -/
noncomputable section
namespace FreePlug.Power
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology
open LensTower Chiral.Relative Chiral.Orient Detect
open scoped ComplexConjugate unitInterval

def flat (x : C(S3,ℂ)) : C(S3,ℂ) :=
  ⟨fun w => blend 1 (x w),blend_cont.comp (continuous_const.prodMk x.continuous)⟩

variable (s : Bool) (x y : C(S3,ℂ))

theorem flat_ne (h : ∀ w, y w = 0 → ‖x w‖ = 1) : ∀ w, y w = 0 → flat x w ≠ 0 :=
  fun w e => blend_ne 1 _ (h w e)

theorem to_flat (n : ℕ) {a : ∀ w, y w = 0 → (x^n) w ≠ 0}
    {b : ∀ w, y w = 0 → (flat x^n) w ≠ 0} (p : ∀ w, y w = 0 → ‖x w‖ = 1) :
    pushThree (wrap s (x^n) y a) = pushThree (wrap s (flat x^n) y b) := by
  apply vary _ _ _ _ _ _ (fun q => (blend q.1 (x q.2))^n)
    ((blend_cont.comp (continuous_fst.prodMk (x.continuous.comp continuous_snd))).pow n)
  · exact fun t w e => pow_ne_zero _ (blend_ne _ _ (p w e))
  · intro w; simp [blend_start]
  · intro w; rfl

theorem to_neg {a : ∀ w, y w = 0 → x w ≠ 0}
    {b : ∀ w, y w = 0 → (-x) w ≠ 0} :
    pushThree (wrap s x y a) = pushThree (wrap s (-x) y b) := by
  let p := PathConnectedSpace.somePath (1 : Circle) (-1)
  apply vary _ _ _ _ _ _ (fun q => (p q.1 : ℂ) * x q.2) (by fun_prop)
  · exact fun t w e => mul_ne_zero (Circle.coe_ne_zero _) (a _ e)
  · intro w; simp
  · intro w; simp

theorem step (n : ℕ) (p : ∀ w, y w = 0 → ‖x w‖ = 1)
    {a : ∀ w, y w = 0 → (-(x^(n+1))) w ≠ 0}
    {b : ∀ w, y w = 0 → (flat x ^ n * flat (-x)) w ≠ 0} :
    pushThree (wrap s (-(x^(n+1))) y a) =
      pushThree (wrap s (flat x ^ n * flat (-x)) y b) := by
  apply vary _ _ _ _ _ _ (fun q => (blend q.1 (x q.2))^n * blend q.1 (-x q.2))
    (((blend_cont.comp (continuous_fst.prodMk (x.continuous.comp continuous_snd))).pow n).mul
      (blend_cont.comp (continuous_fst.prodMk (x.continuous.comp continuous_snd).neg)))
  · exact fun t w e => mul_ne_zero (pow_ne_zero _ (blend_ne _ _ (p w e)))
      (blend_ne _ _ (by rw [norm_neg,p w e]))
  · intro w; simp [blend_start,pow_succ]
  · intro w; rfl

end FreePlug.Power
