-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.HopfPLine

@[expose] public section

/-! The projection away from the third axis on each attaching sphere
strictly factors through the same Hopf map. -/
noncomputable section
namespace Chiral.Pinch.Hopf
open FreePlug FreePlug.Surfaces LensTower Proj

theorem pair_ne (x : A2.P) : (x.val 0,x.val 1) ≠ (0 : ℂ × ℂ) :=
  fun e => x.prop (A2.veq (congrArg Prod.fst e) (congrArg Prod.snd e))

theorem hopf_back (x : A2.P) :
    hopf (Detect.back x) = point (x.val 0) (x.val 1) (pair_ne x) := by
  apply point_eq_iff.mpr
  change (‖x.val‖⁻¹ • x.val 0) * x.val 1 = x.val 0 * (‖x.val‖⁻¹ • x.val 1)
  rw [smul_mul_assoc,mul_smul_comm]

theorem face_ne (j : Fin 3) (x : S3) : (faceVec j x 0,faceVec j x 1) ≠ (0 : ℂ × ℂ) := by
  intro e
  fin_cases j
  · have h : (2:ℂ) = 0 := congrArg Prod.fst e
    norm_num at h
  · have h : (2:ℂ) = 0 := congrArg Prod.snd e
    norm_num at h
  · exact unit_ne x e

def facePair (j : Fin 3) : C(S3,A2.P) :=
  ⟨fun x => ⟨!₂[faceVec j x 0,faceVec j x 1],by
    intro e
    exact face_ne j x (Prod.ext (congrArg (fun v : V => v 0) e) (congrArg (fun v : V => v 1) e))⟩,by
    apply Continuous.subtype_mk
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop⟩

def bound : C(Seams,S3) :=
  ⟨fun z => Detect.back (facePair z.1 z.2),
    continuous_prod_of_discrete_left.mpr fun i => Detect.back.continuous.comp
      (facePair i).continuous⟩

theorem square (x : Seams) : retract (seams face x) = hopf (bound x) := by
  change retract (face x.1 x.2) = hopf (Detect.back (facePair x.1 x.2))
  rw [hopf_back]
  rfl

theorem bound_two (x : S3) : bound (2,x) = x := by
  have e : facePair 2 x = Detect.unitIn x := Subtype.ext (A2.veq rfl rfl)
  change Detect.back (facePair 2 x) = x
  rw [e]
  exact Subtype.ext (show ‖x.val‖⁻¹ • x.val = x.val by
    rw [mem_sphere_zero_iff_norm.mp x.prop,inv_one,one_smul])

end Chiral.Pinch.Hopf
