-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PowerBalance
public import ChiralBand.Joint.HopfPSector
public import ChiralBand.Joint.FaceSum
public import ChiralBand.Joint.LocalLiftSign

@[expose] public section

/-! Work with the evaluation of a rational homology class at 1. -/
noncomputable section
namespace Chiral.Join
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology
open FreePlug LensTower Pinch Relative Orient DoubleCyl LocalLift Detect
open scoped unitInterval

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def value (z : Cn X 3) (hz : bd z = 0) : H3 X := (seamClass z hz).hom 1

theorem rep (u : H3 X) : ∃ (z : Cn X 3) (hz : bd z = 0), value z hz = u := by
  let K := chains (TopCat.of X)
  let e : Q ⟶ K.homology 3 := ModuleCat.ofHom ((LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight u)
  let z := CategoryTheory.Projective.factorThru e (K.homologyπ 3)
  have hz : (z ≫ K.iCycles 3) ≫ K.d 3 2 = 0 := by
    rw [Category.assoc,iCycles_d,Limits.comp_zero]
  refine ⟨z ≫ K.iCycles 3,hz,?_⟩
  have he : K.liftCycles (z ≫ K.iCycles 3) 2 (ChainComplex.next_nat_succ 2) hz = z := by
    rw [← cancel_mono (K.iCycles 3),liftCycles_i]
  have eq : seamClass (z ≫ K.iCycles 3) hz = e := by
    unfold seamClass
    erw [he]
    exact CategoryTheory.Projective.factorThru_comp e _
  unfold value
  rw [eq]
  exact one_smul ℚ u

theorem by_one {e f : Q ⟶ H3 X} (h : e.hom 1 = f.hom 1) : e = f :=
  ModuleCat.hom_ext (LinearMap.ext_ring h)

theorem move (f : C(X,Y)) (z : Cn X 3) (hz : bd z = 0) (hf : bd (send f z) = 0) :
    value (send f z) hf = pushThree f (value z hz) := by
  unfold value
  rw [seam_natural f z hz]
  rfl

theorem match_of (u v : Cn X 3) (hu : bd u = 0) (hv : bd v = 0)
    (e : value u hu = value v hv) : ∃ a : Cn X 4, bd a = u - v := by
  have h : bd (u-v) = 0 := by rw [bd_sub,hu,hv,sub_zero]
  rw [bounds_iff _ h,seam_sub u hu v hv,sub_eq_zero]
  exact by_one e

end Chiral.Join
