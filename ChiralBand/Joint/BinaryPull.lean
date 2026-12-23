-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.BinaryMap

@[expose] public section

/-! The projections detect the two axes, so a rank bound of two suffices
to compute the whole pullback to the product. The class on the Hopf cone
can be chosen nonzero on the cap independently of this bound. -/
noncomputable section
namespace Chiral.Pinch.Hopf.Binary
open FreePlug LensTower Topology
open CategoryTheory HomologicalComplex CapHomology
open Relative LocalForm DoubleCyl

def axes : H2 ↥Proj.line × H2 ↥Proj.line →ₗ[ℚ] H2 (↥Proj.line × ↥Proj.line) :=
  (induced left).coprod (induced right)

theorem projection_id (x : H2 ↥Proj.line) :
    induced (ContinuousMap.id ↥Proj.line) x = x := by
  have e : TopCat.ofHom (ContinuousMap.id ↥Proj.line) = 𝟙 _ := rfl
  unfold induced
  rw [e,singular.map_id,homologyMap_id]
  rfl

theorem projections (x : H2 ↥Proj.line × H2 ↥Proj.line) :
    (induced ContinuousMap.fst (axes x),induced ContinuousMap.snd (axes x)) = x := by
  have zero : induced (ContinuousMap.const ↥Proj.line p) = 0 := push_const_zero _ _
  change (induced ContinuousMap.fst (induced left x.1 + induced right x.2),
    induced ContinuousMap.snd (induced left x.1 + induced right x.2)) = x
  rw [map_add,map_add,induced_comp,induced_comp,induced_comp,induced_comp]
  change (induced (ContinuousMap.id _) x.1 + induced (ContinuousMap.const _ p) x.2,
    induced (ContinuousMap.const _ p) x.1 + induced (ContinuousMap.id _) x.2) = x
  rw [projection_id,projection_id,zero,LinearMap.zero_apply,LinearMap.zero_apply,
    add_zero,zero_add]

theorem axes_onto (h : AtMost (H2 (↥Proj.line × ↥Proj.line)) 2) :
    Function.Surjective axes := by
  have hs : Function.LeftInverse
      (fun z => (induced ContinuousMap.fst z, induced ContinuousMap.snd z)) axes := projections
  have hi := hs.injective
  have := h.finite
  have := Module.finite_of_finrank_eq_succ Proj.line_rank
  have eq : Module.finrank ℚ (H2 ↥Proj.line × H2 ↥Proj.line) =
      Module.finrank ℚ (H2 (↥Proj.line × ↥Proj.line)) := by
    refine le_antisymm (LinearMap.finrank_le_finrank_of_injective hi) ?_
    rw [Module.finrank_prod,Proj.line_rank]
    exact h.rank
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp hi

theorem pull_F (h : AtMost (H2 (↥Proj.line × ↥Proj.line)) 2) (φ : Dual (Cone hopf)) :
    pull F φ = pull ContinuousMap.fst (pull (includeCap hopf) φ) +
      pull ContinuousMap.snd (pull (includeCap hopf) φ) := by
  refine LinearMap.ext fun z => ?_
  obtain ⟨x,rfl⟩ := axes_onto h z
  change φ (induced F (axes x)) =
    φ (induced (includeCap hopf) (induced ContinuousMap.fst (axes x))) +
    φ (induced (includeCap hopf) (induced ContinuousMap.snd (axes x)))
  have e : induced ContinuousMap.fst (axes x) = x.1 := congrArg Prod.fst (projections x)
  have f : induced ContinuousMap.snd (axes x) = x.2 := congrArg Prod.snd (projections x)
  rw [e,f]
  change φ (induced F (induced left x.1 + induced right x.2)) = _
  rw [map_add,induced_comp,induced_comp,F_left,F_right,map_add]

theorem exists_nonzero : ∃ φ : Dual (Cone hopf), pull (includeCap hopf) φ ≠ 0 := by
  have := Module.finite_of_finrank_eq_succ Proj.line_rank
  have : Nontrivial (H2 ↥Proj.line) := Module.finrank_pos_iff.mp (by rw [Proj.line_rank]; decide)
  obtain ⟨x,hx⟩ := exists_ne (0 : H2 ↥Proj.line)
  have hi := (includeCap_bijective hopf PlanePatch.sphere_bounds.1).injective
  have ne : induced (includeCap hopf) x ≠ 0 := fun e => hx (hi (e.trans (map_zero _).symm))
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_ne_zero ℚ ne
  exact ⟨φ,fun e => hφ (LinearMap.congr_fun e x)⟩

end Chiral.Pinch.Hopf.Binary
