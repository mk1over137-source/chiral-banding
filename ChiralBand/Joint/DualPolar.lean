-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.DualData

@[expose] public section

/-!
# Polar coordinates on the square

The square has a compact convex realization in the Euclidean plane with
nonempty interior. Gauge rescaling identifies it with the round closed
disk, so the usual polar coordinates give the required quotient map.
-/
noncomputable section
namespace Dual
open CapHomology CapHomology.RealHandle CapHomology.RealHandle.Ordinary
open scoped unitInterval

theorem diskSquare : Nonempty (↥Core ≃ₜ Disk) := by
  let e : SphereCuts.R 2 ≃L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.equiv (Fin 2) ℝ).trans (LinearEquiv.finTwoArrow ℝ ℝ).toContinuousLinearEquiv
  let S := e.toHomeomorph ⁻¹' (I ×ˢ I)
  have c : Convex ℝ S :=
    ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)).linear_preimage e.toLinearMap
  have k : IsCompact S := e.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)
  have n : (interior S).Nonempty := by
    unfold S
    rw [← e.toHomeomorph.preimage_interior, interior_prod_eq]
    refine ⟨e.toHomeomorph.symm (1/2,1/2),?_⟩
    rw [Set.mem_preimage, e.toHomeomorph.apply_symm_apply]
    norm_num [unitInterval, interior_Icc]
  obtain ⟨g,_,hg,_⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall c n k.isBounded
  rw [k.isClosed.closure_eq] at hg
  let f : ↥S ≃ₜ ↥Core := (g.image S).trans (Homeomorph.setCongr hg)
  let p : ↥S ≃ₜ ↥(I ×ˢ I) := e.toHomeomorph.subtype (fun _ ↦ Iff.rfl)
  exact ⟨f.symm.trans (p.trans (Homeomorph.Set.prod I I))⟩

/-- A concrete choice of angular and radial coordinates for the transverse square. -/
def standard : Polar where
  q := ⟨fun z ↦ diskSquare.some (polar z.1 z.2), by unfold polar; fun_prop⟩
  onto := by
    intro x
    obtain ⟨y,rfl⟩ := diskSquare.some.surjective x
    obtain ⟨s,a,rfl⟩ := polar_onto y
    exact ⟨(s,a),rfl⟩
  eq := by
    intro s a s' a'
    exact diskSquare.some.injective.eq_iff.trans (polar_eq s s' a a')

end Dual
