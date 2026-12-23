-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.JointWindow
public import ChiralBand.Joint.JointAffine

@[expose] public section

/-! All interior points of the cubic shell, including the entire ramification set. -/
noncomputable section
namespace Chiral.Joint
open Topology Set LensTower FreePlug
open scoped unitInterval

def exchange (x : S3) : S3 := ⟨!₂[x.val 1,x.val 0],(Puncture.sphere_iff _).mpr
  ((add_comm _ _).trans ((Puncture.sphere_iff _).mp x.prop))⟩

theorem exchange_cont : Continuous exchange := by
  apply Continuous.subtype_mk
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun x : S3 => x.val 1)
    fun_prop
  · change Continuous (fun x : S3 => x.val 0)
    fun_prop

def exchangePair (p : Shell) : Shell := ⟨(exchange p.val.1,p.val.2),by
  change p.val.2.2 ^ 3 = 1 - (cutoff (height p) : ℂ) +
    (cutoff (height p) : ℂ) * (p.val.1.val 1 * p.val.1.val 0)
  rw [mul_comm (p.val.1.val 1)]
  exact p.prop⟩

def swapShell : Shell ≃ₜ Shell where
  toFun := exchangePair
  invFun := exchangePair
  left_inv _ := Subtype.ext (Prod.ext (s3_eq rfl rfl) rfl)
  right_inv _ := Subtype.ext (Prod.ext (s3_eq rfl rfl) rfl)
  continuous_toFun := Continuous.subtype_mk
    ((exchange_cont.comp continuous_subtypeVal.fst).prodMk continuous_subtypeVal.snd) _
  continuous_invFun := Continuous.subtype_mk
    ((exchange_cont.comp continuous_subtypeVal.fst).prodMk continuous_subtypeVal.snd) _

theorem shellCharts : ShellCharts := by
  intro p ht hu
  by_cases hz : p.val.2.2 = 0
  · have he : (0 : ℂ) = 1 - (cutoff (height p) : ℂ) +
        (cutoff (height p) : ℂ) * (p.val.1.val 0 * p.val.1.val 1) := by
      simpa only [rhs,hz,zero_pow (by decide : 3 ≠ 0)] using
        (show p.val.2.2 ^ 3 = rhs p.val.1 (height p) from p.prop)
    obtain ⟨a,b⟩ := cutoff_bounds (height p)
    have hs : 0 < cutoff (height p) := lt_of_le_of_ne a (by
      intro e
      simp [e.symm] at he)
    rcases b.eq_or_lt with e|h
    · simp only [e,Complex.ofReal_one,sub_self,one_mul,zero_add] at he
      have norm := (Puncture.sphere_iff _).mp p.val.1.prop
      rcases mul_eq_zero.mp he.symm with h|h
      · apply chart_up swapShell.isOpenEmbedding
        refine wide_chart _ ⟨⟨ht,hu⟩,hs,?_⟩
        change 1 < 2 * ‖p.val.1.val 1‖ ^ 2
        rw [h,norm_zero] at norm
        linarith
      · refine wide_chart _ ⟨⟨ht,hu⟩,hs,?_⟩
        rw [h,norm_zero] at norm
        linarith
    · exact middle_chart p ⟨hs,h⟩
  · exact regular_chart p ht hu hz

end Chiral.Joint
