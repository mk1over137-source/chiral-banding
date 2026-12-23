-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.NaturalTransfer
public import ChiralBand.Joint.PinchIso
public import ChiralBand.Joint.CapTarget

@[expose] public section

/-! Descent of the degree-two pairing under the pinched cone projection.
The homology equivalence determines the downstairs functionals uniquely.
Their pairing is divided by the covering degree. -/
noncomputable section
namespace Chiral.Cap
open LensTower LensTower.Cyclic FreePlug Pinch Relative
open CategoryTheory
open CapHomology hiding Deck

/-- The unique extension through the isomorphism in degree two. -/
def coneDescend : Module.Dual ℚ (H2 (Cone rim)) →ₗ[ℚ] Module.Dual ℚ (H2 (Cone lowRim)) :=
  coneIso.symm.toLinearMap.dualMap

theorem pull_coneDescend (φ : Module.Dual ℚ (H2 (Cone rim))) :
    (FundamentalPair.push coneProjection).dualMap (coneDescend φ) = φ := by
  apply LinearMap.ext
  intro x
  change φ (coneIso.symm (FundamentalPair.push coneProjection x)) = φ x
  rw [← coneIso_apply,coneIso.symm_apply_apply]

variable (R : SmoothData) {b : R.surgery.trace.W}
  (χ : FundamentalGroup R.surgery.trace.W b →* Deck) (hs : Function.Surjective χ)
  (u : H4 (Base R)) (i : Fin 2)

theorem cone_descend_eval (φ ψ : Module.Dual ℚ (H2 (Cone rim))) :
    coneDescend ψ (capH4 (Cone lowRim) (push4 (basePinch R i) u) (coneDescend φ)) =
      ψ (capH4 (Cone rim) (push4 (topPinch R χ hs i) (transfer4 R χ hs u)) φ) / 3 := by
  have h := cone_eval4 R χ hs u i (coneDescend φ) (coneDescend ψ)
  rw [pull_coneDescend,pull_coneDescend] at h
  rw [h]
  ring

def pinchedDual : Module.Dual ℚ (H2 (Cone rim)) →ₗ[ℚ] Module.Dual ℚ (H2 (Base R)) :=
  (FundamentalPair.push (basePinch R i)).dualMap.comp coneDescend

theorem pinched_eval (φ ψ : Module.Dual ℚ (H2 (Cone rim))) :
    pinchedDual R i ψ (capH4 (Base R) u (pinchedDual R i φ)) =
      ψ (capH4 (Cone rim) (push4 (topPinch R χ hs i) (transfer4 R χ hs u)) φ) / 3 := by
  rw [← cone_descend_eval]
  exact (capH4_push_eval (basePinch R i) u (coneDescend φ) (coneDescend ψ)).symm

end Chiral.Cap
