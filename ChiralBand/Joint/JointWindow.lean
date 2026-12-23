-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.JointPhase

@[expose] public section

/-! Parametrize the first-coordinate patch by an open set of phase, root and time. -/
noncomputable section
namespace Chiral.Joint
open Topology Set LensTower FreePlug
open scoped unitInterval

def wide : Set Shell := {p | height p ∈ Ioo (0 : I) 1 ∧ 0 < cutoff (height p) ∧
  1 < 2 * ‖p.val.1.val 0‖ ^ 2}

theorem wide_open : IsOpen wide := by
  refine (isOpen_Ioo.preimage height_cont).inter
    ((isOpen_lt continuous_const (cutoff_continuous.comp height_cont)).inter
      (isOpen_lt continuous_const (by fun_prop : Continuous fun p : Shell => 2 * ‖p.val.1.val 0‖ ^ 2)))

abbrev major (p : ↥wide) := p.val.val.1.val 0

theorem major_pos (p : ↥wide) : 0 < ‖major p‖ := by
  apply norm_pos_iff.mpr
  intro e
  have h : 1 < 2 * ‖major p‖ ^ 2 := p.prop.2.2
  norm_num [e] at h

theorem major_scale (p : ↥wide) : (‖major p‖ : ℂ) ≠ 0 :=
  by exact_mod_cast (major_pos p).ne'

def readPhase (p : ↥wide) : Circle :=
  ⟨major p / (‖major p‖ : ℂ),mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div,Complex.norm_of_nonneg (major_pos p).le,div_self (major_pos p).ne'])⟩

def readParams (p : ↥wide) : ↥active :=
  ⟨((readPhase p,p.val.val.2.2),⟨height p.val,p.prop.1⟩),p.prop.2.1⟩

theorem read_desired (p : ↥wide) :
    desired (readParams p) = major p * p.val.val.1.val 1 :=
  (desired_eq _ _ _).mpr p.val.prop

def readWindow (p : ↥wide) : ↥window := ⟨readParams p,by
  change 4 * ‖desired (readParams p)‖ ^ 2 < 1
  rw [read_desired]
  exact (radius_recover _ p.prop.2.2).1⟩

theorem readWindow_cont : Continuous readWindow := by
  have c : Continuous readPhase := Continuous.subtype_mk
    (Continuous.div (by unfold major; fun_prop) (by unfold major; fun_prop) major_scale) _
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact (c.prodMk (by fun_prop)).prodMk (Continuous.subtype_mk (by fun_prop) _)

def leading (p : ↥window) : ℂ := p.val.val.1.1.val * (radius (desired p.val) : ℂ)

theorem leading_norm (p : ↥window) : ‖leading p‖ = radius (desired p.val) := by
  rw [leading,norm_mul,mem_sphere_zero_iff_norm.mp p.val.val.1.1.prop,one_mul,
    Complex.norm_of_nonneg (radius_pos _).le]

theorem leading_ne (p : ↥window) : leading p ≠ 0 :=
  norm_pos_iff.mp ((leading_norm p).symm ▸ radius_pos _)

theorem leading_cont : Continuous leading :=
  Continuous.mul (by fun_prop) (Complex.continuous_ofReal.comp
    (radius_cont.comp (desired_cont.comp continuous_subtypeVal)))

def spherePair (p : ↥window) : S3 :=
  ⟨!₂[leading p,desired p.val / leading p],(Puncture.sphere_iff _).mpr (by
    change ‖leading p‖ ^ 2 + ‖desired p.val / leading p‖ ^ 2 = 1
    rw [norm_div,leading_norm]
    exact (radius_ident p.prop).1)⟩

theorem spherePair_cont : Continuous spherePair := by
  apply Continuous.subtype_mk
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact leading_cont
  · exact Continuous.div (desired_cont.comp continuous_subtypeVal) leading_cont leading_ne

def writeWindow (p : ↥window) : ↥wide := by
  refine ⟨⟨(spherePair p,p.val.val.2.val,p.val.val.1.2),?_⟩,
    p.val.val.2.prop,p.val.prop,?_⟩
  · exact (desired_eq p.val (leading p) (desired p.val / leading p)).mp
      (mul_div_cancel₀ _ (leading_ne p)).symm
  · change 1 < 2 * ‖leading p‖ ^ 2
    rw [leading_norm]
    exact (radius_ident p.prop).2

theorem writeWindow_cont : Continuous writeWindow := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact spherePair_cont.prodMk ((by fun_prop : Continuous fun p : ↥window => p.val.val.2.val).prodMk
    (by fun_prop))

theorem leading_read (p : ↥wide) : leading (readWindow p) = major p := by
  change major p / (‖major p‖ : ℂ) * (radius (desired (readParams p)) : ℂ) = _
  rw [read_desired,(radius_recover _ p.prop.2.2).2]
  exact div_mul_cancel₀ _ (major_scale p)

theorem write_read (p : ↥wide) : writeWindow (readWindow p) = p := by
  refine Subtype.ext (Subtype.ext (Prod.ext (s3_eq (leading_read p) ?_) rfl))
  change desired (readParams p) / leading (readWindow p) = p.val.val.1.val 1
  rw [read_desired,leading_read,mul_div_cancel_left₀ _ (norm_pos_iff.mp (major_pos p))]

theorem read_write (p : ↥window) : readWindow (writeWindow p) = p := by
  refine Subtype.ext (Subtype.ext (Prod.ext (Prod.ext (Subtype.ext ?_) rfl) rfl))
  change leading p / (‖leading p‖ : ℂ) = p.val.val.1.1.val
  rw [leading_norm,leading,mul_div_cancel_right₀ _ (show (radius (desired p.val) : ℂ) ≠ 0 by
    exact_mod_cast (radius_pos _).ne')]

def phaseHomeo : ↥wide ≃ₜ ↥window where
  toFun := readWindow
  invFun := writeWindow
  left_inv := write_read
  right_inv := read_write
  continuous_toFun := readWindow_cont
  continuous_invFun := writeWindow_cont

theorem wide_chart (p : Shell) (h : p ∈ wide) : HasChart p :=
  chart_down wide_open.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    (chart_up phaseHomeo.isOpenEmbedding ⟨p,h⟩ (window_chart _))

end Chiral.Joint
