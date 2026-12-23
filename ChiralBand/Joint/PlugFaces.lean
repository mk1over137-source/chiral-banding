-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PlugPlane
public import ChiralBand.Joint.FreePlugShell

@[expose] public section

noncomputable section
namespace FreePlug
open Topology LensTower

def faceVec (i : Fin 3) (x : S3) : F := fun j => ![2,x.val 0,x.val 1] (j-i)

@[simp] theorem coord0 (x : S3) : faceVec 0 x 0 = 2 := rfl
@[simp] theorem coord1 (x : S3) : faceVec 0 x 1 = x.val 0 := rfl
@[simp] theorem coord2 (x : S3) : faceVec 0 x 2 = x.val 1 := rfl
@[simp] theorem coord3 (x : S3) : faceVec 1 x 0 = x.val 1 := rfl
@[simp] theorem coord4 (x : S3) : faceVec 1 x 1 = 2 := rfl
@[simp] theorem coord5 (x : S3) : faceVec 1 x 2 = x.val 0 := rfl
@[simp] theorem coord6 (x : S3) : faceVec 2 x 0 = x.val 0 := rfl
@[simp] theorem coord7 (x : S3) : faceVec 2 x 1 = x.val 1 := rfl
@[simp] theorem coord8 (x : S3) : faceVec 2 x 2 = 2 := rfl

theorem face_mem (i : Fin 3) (x : S3) : faceVec i x ∈ FrameSet := by
  have b (j : Fin 2) : ‖x.val j‖ ≤ 1 := (PiLp.norm_apply_le x.val j).trans_eq
    (mem_sphere_zero_iff_norm.mp x.prop)
  apply (frame_iff _).mpr
  constructor
  · intro j
    change ‖(![(2:ℂ),x.val 0,x.val 1] (j-i))‖ ≤ 2
    generalize j-i = k
    fin_cases k <;> norm_num <;> linarith [b 0,b 1]
  · have s := (Puncture.sphere_iff _).mp x.prop
    rw [Fin.sum_univ_three]
    fin_cases i <;> simp <;> norm_num <;> linarith

def faceRep (i : Fin 3) (x : S3) : Frame := ⟨faceVec i x,face_mem i x⟩
def face (i : Fin 3) : C(S3,Plane) where
  toFun x := q (faceRep i x)
  continuous_toFun := by
    apply quotient.continuous.comp (f := faceRep i)
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    unfold faceVec
    generalize j-i = k
    fin_cases k <;> simp <;> fun_prop

theorem face_equiv (i : Fin 3) (h : H) (x : S3) :
    h • face i x = face i (twist h x) := by
  apply (qeq (diag h (faceRep i x)) (faceRep i (twist h x))).mpr
  refine ⟨rootCircle h ^ i.val,Subtype.ext ?_⟩
  funext j
  change (↑(rootCircle h ^ i.val) : ℂ) * faceVec i (twist h x) j =
    root h ^ j.val * faceVec i x j
  rw [Circle.coe_pow]
  change root h ^ i.val * _ = _
  have p : root h ^ 4 = root h := by rw [show (4:ℕ) = 3+1 from rfl,pow_succ,root_cube,one_mul]
  fin_cases i <;> fin_cases j <;>
    simp [twist_left,twist_right] <;>
    ring_nf <;> simp [root_cube,p]

end FreePlug
