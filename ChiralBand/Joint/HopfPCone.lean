-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.HopfPBack

@[expose] public section

/-! The map `collapse` from the coned projective patch to the mapping cone of the Hopf map.
It is `retract` on the patch and `bound` on the seams. -/
noncomputable section
namespace Chiral.Pinch.Hopf
open FreePlug FreePlug.Surfaces LensTower Proj
open DoubleCyl LocalForm Relative

def collapse : C(PlaneCone,Cone hopf) :=
  desc (pt Seams) (seams face) (ContinuousMap.const _ (vertex hopf))
    ((includeCap hopf).comp retract)
    ⟨fun z => mid (pt S3) hopf (bound z.1,z.2),
      (mid_cont _ _).comp ((bound.continuous.comp continuous_fst).prodMk continuous_snd)⟩
    (by intro z; rw [ContinuousMap.coe_mk,mid_zero]; rfl)
    (by intro z; rw [ContinuousMap.coe_mk,mid_one,ContinuousMap.comp_apply,square]; rfl)

end Chiral.Pinch.Hopf
