-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.RealHandleCover
public import ChiralBand.Joint.PiHandle
public import ChiralBand.Joint.SpineLift
public import ChiralBand.Joint.TrivialLift

@[expose] public section

/-!
A single two-handle presented downstairs suffices for both rank bounds.
The lifted three-sheeted space need not be given any handle structure.
-/
noncomputable section
namespace CapHomology.RealHandle.Adjunction
open LensTower Chiral
open scoped unitInterval ContinuousMap

theorem pathConnectedOfEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace Y] (e : X ≃ₕ Y) : PathConnectedSpace X := by
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  obtain ⟨H⟩ := e.left_inv
  let h (x : X) : Path (e.invFun (e x)) x :=
    ⟨⟨fun t ↦ H (t, x), by fun_prop⟩, H.apply_zero x, H.apply_one x⟩
  refine ⟨⟨e.invFun y⟩, fun a b ↦ ⟨?_⟩⟩
  exact (h a).symm.trans (((PathConnectedSpace.somePath (e a) (e b)).map
    e.invFun.continuous).trans (h b))

variable {W E : Type} [TopologicalSpace W] [TopologicalSpace E]
  (A : Adjunction W L9 1)

def incoming : C(L9, W) := (PiHandle.incl A.U).comp A.spine

def ontoEnd : ↥A.U ≃ₕ L9 := by
  refine ⟨A.proj,A.spine,⟨A.spineRetract.choose⟩,?_⟩
  have h : A.proj.comp A.spine = ContinuousMap.id _ :=
    ContinuousMap.ext A.proj_spine
  rw [h]

theorem eitherSide (x : W) : x ∈ A.U ∨ x ∈ A.V :=
  show x ∈ A.U ∪ A.V by rw [A.union]; exact Set.mem_univ _

theorem handleSimplyConnected : IsSimplyConnected A.V := by
  have := A.contractV
  exact inferInstanceAs (SimplyConnectedSpace ↥A.V)

open Cuts SphereCuts in
theorem overlapConnected : IsPathConnected (A.U ∩ A.V) := by
  have : PathConnectedSpace S1 :=
    isPathConnected_iff_pathConnectedSpace.mp
      (isPathConnected_sphere (Module.one_lt_rank_of_one_lt_finrank
        (show 1 < Module.finrank ℝ (R 2) by simp [R])) (0 : R 2) (zero_le_one))
  exact isPathConnected_iff_pathConnectedSpace.mpr (pathConnectedOfEquiv A.oneOverlap)

theorem endOnto (x : L9) : Function.Surjective (FundamentalGroup.map A.incoming x) :=
  PiHandle.end_surjective A.U A.V A.openU A.openV A.eitherSide
    A.handleSimplyConnected A.overlapConnected A.ontoEnd.symm x

include A in
theorem pullHandle [PathConnectedSpace E] {p : E → W} (hp : IsCoveringMap p)
    (hd : ∀ w, Nat.card (p ⁻¹' {w}) = 3) : HandleCover E L3 3 := by
  obtain ⟨x⟩ := (inferInstance : Nonempty L9)
  obtain ⟨e,_⟩ := Pull.lensRestriction A.incoming hp hd x (A.endOnto x)
  obtain ⟨H,fix⟩ := A.spineRetract
  obtain ⟨h⟩ := Pull.ofRetraction hp A.U A.incoming A.proj A.spine
    (fun _ ↦ rfl) A.proj_spine H fix
  obtain ⟨v,m⟩ := TrivialLift.twoSets hp hd A.U A.V A.contractV ⟨A.oneOverlap⟩
  exact ⟨p ⁻¹' A.U, p ⁻¹' A.V, A.openU.preimage hp.continuous, A.openV.preimage hp.continuous,
    by rw [← Set.preimage_union, A.union, Set.preimage_univ],
    ⟨h.trans e.symm.toHomotopyEquiv⟩, v, m⟩

include A in
theorem rankBounds [PathConnectedSpace E] {p : E → W} (hp : IsCoveringMap p)
    (hd : ∀ w, Nat.card (p ⁻¹' {w}) = 3) :
    AtMost (H2 W) 1 ∧ AtMost (H2 E) 3 :=
  ⟨A.rank Mesh.lens_nine, (A.pullHandle hp hd).handleRank Mesh.lens_three (componentBound 3)⟩

end CapHomology.RealHandle.Adjunction
