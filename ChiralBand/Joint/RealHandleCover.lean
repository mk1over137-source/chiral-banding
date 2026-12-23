-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.RealHandleRegions

@[expose] public section

/-! # The handle cover and its rank bound

A polar adjunction gives the two open sets, their homotopy types (`cover`) and the
bound on second homology (`rank`). -/
noncomputable section
open Topology unitInterval
namespace CapHomology.RealHandle

namespace Adjunction
variable {W L : Type} [TopologicalSpace W] [TopologicalSpace L] {k : ℕ} (A : Adjunction W L k)

theorem collarEquiv : Nonempty (ContinuousMap.HomotopyEquiv A.U L) := by
  obtain ⟨H,_⟩ := A.spineRetract
  refine ⟨A.proj,A.spine,⟨H⟩,?_⟩
  have h : A.proj.comp A.spine = ContinuousMap.id _ := by
    ext1 x
    exact A.proj_spine x
  rw [h]

include A in
theorem cover : HandleCover W L k :=
  ⟨A.U,A.V,A.openU,A.openV,A.union,A.collarEquiv,⟨A.interiorEquiv⟩,⟨A.overlapEquiv⟩⟩

include A in
theorem rank (v : EndVanishing (chains (TopCat.of L))) :
    AtMost ((chains (TopCat.of W)).homology 2) k :=
  A.cover.handleRank v (componentBound k)

variable (B : Adjunction W L 1)

theorem contractV : ContractibleSpace B.V := B.interiorEquiv.contractibleSpace

def oneOverlap : ContinuousMap.HomotopyEquiv ↥(B.U ∩ B.V : Set W) S1 :=
  B.overlapEquiv.trans ((Homeomorph.prodComm _ _).trans
    (Homeomorph.prodUnique _ (Fin 1))).toHomotopyEquiv

end Adjunction
end CapHomology.RealHandle

