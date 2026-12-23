-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.LowerResolution
public import ChiralBand.Joint.OrientAdd

@[expose] public section

/-! Compress a degree-one function on the unit circle so that all
variation occurs in a prescribed half-plane. -/
noncomputable section
namespace FreePlug.Power
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology
open LensTower Chiral.Relative Chiral.Orient Detect
open scoped ComplexConjugate unitInterval

def cut (w : ℂ) : ℝ := min 1 (max 0 (2 + 4*w.re))

def blend (t : I) (w : ℂ) : ℂ := w + (t.val * cut w : ℝ) * (1-w)

@[fun_prop] theorem blend_cont : Continuous (fun p : I × ℂ => blend p.1 p.2) := by
  unfold blend cut
  fun_prop

theorem blend_start (w : ℂ) : blend 0 w = w := by simp [blend]

theorem blend_end (w : ℂ) (h : 0 < 2 + 4*w.re - 1) : blend 1 w = 1 := by
  have hc : cut w = 1 := min_eq_left ((show 1 ≤ 2 + 4*w.re by linarith).trans (le_max_right _ _))
  simp [blend,hc]

theorem blend_ne (t : I) (w : ℂ) (h : ‖w‖ = 1) : blend t w ≠ 0 := by
  intro he
  let r := t.val * cut w
  change w + (r:ℂ) * (1-w) = 0 at he
  have hr : r ≠ 1 := by
    intro e
    simp [e] at he
  have hw : w.im = 0 := by
    have e := congrArg Complex.im he
    simp at e
    apply (mul_eq_zero.mp (show (r-1)*w.im = 0 by linarith)).resolve_left (sub_ne_zero.mpr hr)
  have m : w = 1 ∨ w = -1 := by
    have g := Complex.sq_norm w
    rw [h,Complex.normSq_apply,hw] at g
    have d : (w.re - 1) * (w.re + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp d with e|e
    · exact Or.inl (Complex.ext (by simp; linarith) (by simp [hw]))
    · exact Or.inr (Complex.ext (by simp; linarith) (by simp [hw]))
  rcases m with rfl|rfl
  · simp at he
  · norm_num [r,cut] at he

end FreePlug.Power
