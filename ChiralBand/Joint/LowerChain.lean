-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.LowerOuter
public import ChiralBand.Joint.FaceSum

@[expose] public section

/-! The third homology class of a pushed-forward cycle is the image of the class of the
cycle (`seam_natural`). -/
noncomputable section
namespace Chiral.Orient
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CapHomology Relative Cap FreePlug LensTower

theorem seam_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (z : Cn X 3) (hz : bd z = 0) (he : bd (send f z) = 0) :
    seamClass (send f z) he = seamClass z hz ≫ homologyMap (inc f) 3 := by
  let K := chains (TopCat.of Y)
  let l := (chains (TopCat.of X)).liftCycles z 2 (ChainComplex.next_nat_succ 2) hz
  have e : K.liftCycles (send f z) 2 (ChainComplex.next_nat_succ 2) he =
      l ≫ cyclesMap (inc f) 3 := by
    unfold l
    erw [← cancel_mono (K.iCycles 3),liftCycles_i,Category.assoc,cyclesMap_i,
      ← Category.assoc,liftCycles_i]
    rfl
  unfold seamClass
  rw [e,Category.assoc,← homologyπ_naturality,← Category.assoc]

end Chiral.Orient
