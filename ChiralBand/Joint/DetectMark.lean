-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.DetectBoundary
public import ChiralBand.Joint.MatchBranch

@[expose] public section

/-! Restricting a two-sheeted cover to a marked boundary. It suffices
that every regular boundary point has another preimage on the marking. -/
noncomputable section
namespace DetectBoundary
open Set Topology MatchBoundary PiHandle DetectCover

variable {X Z W : Type} [TopologicalSpace X] [TopologicalSpace Z] [TopologicalSpace W]

theorem boundary_cover (p : C(X,W)) (hp : IsCoveringMap p)
    (two : ∀ x, Nat.card (p ⁻¹' {x}) = 2) (i : C(Z,X)) (hi : IsEmbedding i)
    (m : C(Z,W)) (h : p.comp i = m) (pair : ∀ z, ∃ w ≠ z, m w = m z) :
    IsCoveringMap (rangeFactorization m) := by
  subst m
  let S := range (p.comp i)
  let j : Z → p ⁻¹' S := fun z => ⟨i z,z,rfl⟩
  have hj : IsEmbedding j := hi.codRestrict (p ⁻¹' S) (fun z => ⟨z,rfl⟩)
  have hs : Function.Surjective j := by
    rintro ⟨x,z,hz⟩
    obtain ⟨w,hw,hwz⟩ := pair z
    let a : p ⁻¹' {p x} := ⟨i z,hz⟩
    let b : p ⁻¹' {p x} := ⟨i w,hwz.trans hz⟩
    let c : p ⁻¹' {p x} := ⟨x,rfl⟩
    have hba : b ≠ a := fun e => hw (hi.injective (congrArg Subtype.val e))
    by_cases hca : c = a
    · exact ⟨z,Subtype.ext (congrArg (Subtype.val : (p ⁻¹' {p x}) → X) hca.symm)⟩
    · have hbc := ((Nat.card_eq_two_iff' a).mp (two _)).unique hba hca
      exact ⟨w,Subtype.ext (congrArg (Subtype.val : (p ⁻¹' {p x}) → X) hbc)⟩
  exact (hp.restrictPreimage S).comp_homeomorph (hj.toHomeomorphOfSurjective hs)

theorem cut_cover [CompactSpace Z] [T2Space X] (f : C(X,W)) (U : Set W)
    (hf : Double f U) (i : C(Z,X)) (hi : Function.Injective i)
    (m : C(Z,W)) (h : f.comp i = m)
    (pair : ∀ z, ∃ w ≠ z, cut m U w = cut m U z) :
    IsCoveringMap (rangeFactorization (cut m U)) := by
  refine boundary_cover _ hf.sheets hf.two (liftMark f U i m h) ?_ _ (marked_cut f U i m h) pair
  apply IsEmbedding.of_comp (liftMark f U i m h).continuous continuous_subtypeVal
  exact (i.continuous.isClosedEmbedding hi).isEmbedding.comp IsEmbedding.subtypeVal

theorem of_double [CompactSpace Z] [LocallyPathConnectedSpace Z] [T2Space X]
    [SimplyConnectedSpace W] (f : C(X,W)) (U : Set W) (hu : IsOpen U)
    (hf : Double f U) (i : C(Z,X)) (hi : Function.Injective i)
    (m : C(Z,W)) (h : f.comp i = m) (hz : PreconnectedSpace ↥(m ⁻¹' U))
    (o : ↥(m ⁻¹' U)) (pair : ∀ z, ∃ w ≠ z, cut m U w = cut m U z)
    (charts : LocalCharts ↥U) (V : Set W) (hv : IsOpen V)
    (cover : ∀ w, w ∈ U ∨ w ∈ V)
    (r : C(↥(punctured U V), ↥(range (cut m U))))
    (H : ((incl (range (cut m U))).comp r).Homotopic (incl (punctured U V))) :
    Detects (cut m U) o := by
  let := hf.path
  let := hf.localPath
  have hs : Function.Surjective (cut f U) := by
    intro x
    obtain ⟨a⟩ := (Nat.card_pos_iff.mp (show 0 < Nat.card (cut f U ⁻¹' {x}) by
      rw [hf.two]; decide)).1
    exact ⟨a.val,a.prop⟩
  let := hs.pathConnectedSpace (cut f U).continuous
  let := (hf.sheets.isQuotientMap hs).locallyPathConnectedSpace
  let := (hu.preimage m.continuous).locallyPathConnectedSpace
  let : ConnectedSpace ↥(m ⁻¹' U) := { toPreconnectedSpace := hz, toNonempty := ⟨o⟩ }
  let : PathConnectedSpace ↥(m ⁻¹' U) := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  exact detect_local hu hv cover charts (cut m U) o (cut_cover f U hf i hi m h pair) r H

end DetectBoundary
