-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PillowArcs

@[expose] public section

/-! Real-axis-preserving coordinates on the transverse disk. -/
noncomputable section
namespace Pillow
open CapHomology (S1)
open CapHomology.RealHandle Topology
open scoped unitInterval ComplexConjugate

open CapHomology.RealHandle.Ordinary

def asCore : ↥PlaneDisk ≃ₜ ↥Core :=
  Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype (fun z => by
    change z ∈ PlaneDisk ↔ Complex.orthonormalBasisOneI.repr z ∈ Core
    rw [PlaneDisk,Core,mem_closedBall_zero_iff,mem_closedBall_zero_iff,
      Complex.orthonormalBasisOneI.repr.norm_map])

def cart : ↥PlaneDisk ≃ₜ J × J :=
  asCore.trans (Dual.diskSquare.some.trans square)

theorem cart_polar (z : S1) (r : I) :
    plain (cart (asCore.symm (polar z r))) = pre (z,r) := by
  change plain (square (Dual.diskSquare.some (asCore (asCore.symm (polar z r))))) = _
  rw [asCore.apply_symm_apply]
  exact square_apply (z,r)

theorem cart_norm (w : PlaneDisk) : ‖plain (cart w)‖ = ‖w.val‖ := by
  obtain ⟨p,rfl⟩ := asCore.symm.surjective w
  obtain ⟨z,r,rfl⟩ := polar_onto p
  rw [cart_polar,pre_norm]
  change r.val = ‖Complex.orthonormalBasisOneI.repr.symm (polar z r).val‖
  rw [Complex.orthonormalBasisOneI.repr.symm.norm_map,norm_polar]

abbrev c := scale 0
theorem c_pos : 0 < c := scale_pos 0
theorem c_lt : c < 1 := by unfold c; nlinarith [scale_sq 0]

def cRadius : I := ⟨c,c_pos.le,c_lt.le⟩

theorem tip_unit (b : Bool) : unit (PiHandle.roundCircle (tip b)) = ((sign b).val,0) := by
  have h := square_apply (tip b,1)
  rw [tip_square] at h
  change ((sign b).val,(0:ℝ)) = (1:ℝ) • unit (PiHandle.roundCircle (tip b)) at h
  rwa [one_smul,eq_comm] at h

theorem foot_polar (b : Bool) : asCore.symm (polar (tip b) cRadius) = foot b := by
  apply Subtype.ext
  change Complex.orthonormalBasisOneI.repr.symm (c • (tip b).val) = _
  rw [map_smul]
  change c • (PiHandle.roundCircle (tip b) : ℂ) = _
  apply Complex.ext
  · rw [Complex.smul_re,smul_eq_mul]
    change c * x (PiHandle.roundCircle (tip b)) = if b then c else -c
    rw [tip_x]
    cases b <;> simp [sign]
  · rw [Complex.smul_im,smul_eq_mul]
    change c * y (PiHandle.roundCircle (tip b)) = 0
    rw [tip_y,mul_zero]

theorem cart_foot (b : Bool) : plain (cart (foot b)) = (c * (sign b).val,0) := by
  rw [← foot_polar,cart_polar]
  change c • unit (PiHandle.roundCircle (tip b)) = _
  rw [tip_unit]
  exact Prod.ext rfl (mul_zero _)

end Pillow
