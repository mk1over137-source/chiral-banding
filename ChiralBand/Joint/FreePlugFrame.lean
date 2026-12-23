-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.FreePlugRoot

@[expose] public section

/-! A compact part of the projective plane with three axis neighborhoods
removed. Representatives have squared length five and squared coordinates
at most four. The circle identifies points on a common line. -/
noncomputable section
namespace FreePlug
open Topology Metric LensTower
open scoped ComplexConjugate

abbrev F := Fin 3 → ℂ
def FrameSet : Set F := {v | ‖v‖ ≤ 2 ∧ ∑ i, ‖v i‖ ^ 2 = 5}
abbrev Frame := ↥FrameSet

theorem frame_iff (v : F) : v ∈ FrameSet ↔ (∀ i, ‖v i‖ ≤ 2) ∧ ∑ i, ‖v i‖ ^ 2 = 5 := by
  simp only [FrameSet,Set.mem_ofPred_eq,pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]

instance : CompactSpace Frame := by
  apply isCompact_iff_compactSpace.mp
  change IsCompact ({v : F | ‖v‖ ≤ 2} ∩ {v | ∑ i, ‖v i‖ ^ 2 = 5})
  have h : {v : F | ‖v‖ ≤ 2} = closedBall (0 : F) 2 := by ext; simp
  rw [h]
  exact (isCompact_closedBall _ _).inter_right (isClosed_eq (by fun_prop) continuous_const)

def phase (g : Circle) (x : Frame) : Frame :=
  ⟨fun i => (g : ℂ)*x.val i, (frame_iff _).mpr (by
    simp only [norm_mul,g.norm_coe,one_mul]; exact (frame_iff _).mp x.prop)⟩

instance : MulAction Circle Frame where
  smul := phase
  one_smul x := by
    change phase 1 x = x
    apply Subtype.ext
    funext i
    simp [phase]
  mul_smul g h x := by
    change phase (g*h) x = phase g (phase h x)
    apply Subtype.ext
    funext i
    simp [phase,mul_assoc]

instance : ProperSMul Circle Frame where
  isProperMap_smul_pair := by
    apply Continuous.isProperMap
    change Continuous (fun x : Circle × Frame => (phase x.1 x.2,x.2))
    unfold phase
    apply Continuous.prodMk _ continuous_snd
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact (continuous_subtypeVal.comp continuous_fst).mul ((continuous_apply i).comp (continuous_subtypeVal.comp continuous_snd))

abbrev Plane := Quotient (MulAction.orbitRel Circle Frame)
def q : Frame → Plane := Quotient.mk _

theorem quotient : IsQuotientMap q :=
  isQuotientMap_quotient_mk'

theorem qeq (x y : Frame) : q x = q y ↔ ∃ g : Circle, phase g y = x := Quotient.eq

end FreePlug
