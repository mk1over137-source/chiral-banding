-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PinchPlane

@[expose] public section

/-! The map `planeIn` from the punctured plane to the projective plane is injective. -/
noncomputable section
namespace Chiral.Pinch
open DoubleCyl FreePlug FreePlug.Surfaces LensTower Topology Metric
open scoped unitInterval

theorem planeIn_injective : Function.Injective planeIn := by
  intro x y h
  obtain ⟨v,rfl⟩ := FreePlug.quotient.surjective x
  obtain ⟨w,rfl⟩ := FreePlug.quotient.surjective y
  obtain ⟨z,hz⟩ := (Projectivization.mk_eq_mk_iff' ℂ v.val w.val
    (frame_ne_zero v) (frame_ne_zero w)).mp h
  have hv := ((frame_iff _).mp v.prop).2
  have hw := ((frame_iff _).mp w.prop).2
  rw [← hz] at hv
  simp only [Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,← Finset.mul_sum,hw] at hv
  have hu : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
  exact (qeq v w).mpr ⟨⟨z,mem_sphere_zero_iff_norm.mpr hu⟩,Subtype.ext hz⟩

end Chiral.Pinch
