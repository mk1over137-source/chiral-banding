-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.DetectFilling

@[expose] public section

/-! Every path component of the complement meets the marked boundary.
Lifting to the full inverse image of that boundary connects every sheet. -/
noncomputable section
namespace DetectBoundary
open Set Topology MatchBoundary PiHandle
open scoped unitInterval

variable {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace W]

theorem local_cover [LocallyPathConnectedSpace W] {p : X → W} (hp : IsCoveringMap p) :
    LocallyPathConnectedSpace X := by
  apply locallyPathConnectedSpace_iff_isOpen_pathComponentIn.mpr
  intro x S hS
  rw [isOpen_iff_forall_mem_open]
  intro y hy
  obtain ⟨e,hey,_⟩ := hp.isLocalHomeomorph y
  let := e.open_target.locallyPathConnectedSpace
  let := e.toHomeomorphSourceTarget.symm.isQuotientMap.locallyPathConnectedSpace
  let D := (Subtype.val : e.source → X) ⁻¹' S
  let a : e.source := ⟨y,hey⟩
  have ha : a ∈ D := show y ∈ S from pathComponentIn_subset hy
  refine ⟨Subtype.val '' pathComponentIn D a, ?_,
    e.open_source.isOpenMap_subtypeVal _ ((hS.preimage continuous_subtypeVal).pathComponentIn a),
    ⟨a,mem_pathComponentIn_self ha,rfl⟩⟩
  rintro _ ⟨b,hb,rfl⟩
  have j : JoinedIn D a b := hb
  exact JoinedIn.trans hy ((j.map continuous_subtypeVal.continuousOn).mono (image_preimage_subset _ _))

theorem reaches [ConnectedSpace W] [LocallyPathConnectedSpace W] {U V : Set W}
    (hu : IsOpen U) (hv : IsOpen V) (cover : ∀ w, w ∈ U ∨ w ∈ V)
    (m : C(Z,↥U)) (o : Z) (r : C(↥(punctured U V), ↥(range m)))
    (H : ((incl (range m)).comp r).Homotopic (incl (punctured U V)))
    (x : U) : ∃ z, Joined x (m z) := by
  by_cases hit : ∃ y, y ∈ pathComponentIn U x.val ∧ y ∈ V
  · obtain ⟨y,hy,hv'⟩ := hit
    let a : ↥(punctured U V) := ⟨⟨y,pathComponentIn_subset hy⟩,hv'⟩
    obtain ⟨z,hz⟩ := (r a).prop
    refine ⟨z,?_⟩
    rw [hz]
    have hxy : Joined x a.val := (joinedIn_iff_joined x.prop a.val.prop).mp hy
    exact hxy.trans ⟨(H.some.evalAt a).symm⟩
  · have hc : IsClosed (pathComponentIn U x.val) := by
      rw [← isOpen_compl_iff,isOpen_iff_forall_mem_open]
      intro y hy
      rcases cover y with h | h
      · refine ⟨pathComponentIn U y,?_,hu.pathComponentIn y,mem_pathComponentIn_self h⟩
        exact fun _ hz hz' => hy (JoinedIn.trans hz' (JoinedIn.symm hz))
      · exact ⟨V,fun z hz hz' => hit ⟨z,hz',hz⟩,hv,h⟩
    have he := (show IsClopen (pathComponentIn U x.val) from ⟨hc,hu.pathComponentIn _⟩).eq_univ
      ⟨x.val,mem_pathComponentIn_self x.prop⟩
    exact ⟨o,(joinedIn_iff_joined x.prop (m o).prop).mp (by change (m o).val ∈ pathComponentIn U x.val; rw [he]; trivial)⟩

theorem lift_connected [PathConnectedSpace Z] (p : C(X,Y)) (hp : IsCoveringMap p)
    (i : C(Z,X)) (m : C(Z,Y)) (sat : ∀ x, p x ∈ range m → x ∈ range i)
    (reach : ∀ x : Y, ∃ z, Joined x (m z)) : PathConnectedSpace X := by
  have conn (x : X) : ∃ z, Joined x (i z) := by
    obtain ⟨z,⟨a⟩⟩ := reach (p x)
    let l := hp.liftPath a.toContinuousMap x a.source
    have he : p (l 1) = m z := (congrFun (hp.liftPath_lifts a.toContinuousMap x a.source) 1).trans a.target
    obtain ⟨w,hw⟩ := sat _ ⟨z,he.symm⟩
    exact ⟨w,⟨⟨l,hp.liftPath_zero _ _ _,hw.symm⟩⟩⟩
  refine ⟨⟨i (Classical.arbitrary Z)⟩, fun x y => ?_⟩
  obtain ⟨z,hz⟩ := conn x
  obtain ⟨w,hw⟩ := conn y
  exact hz.trans (((PathConnectedSpace.joined z w).map i.continuous).trans hw.symm)

end DetectBoundary
