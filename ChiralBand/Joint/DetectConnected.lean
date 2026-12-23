-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.DetectRim
public import ChiralBand.Joint.PunctureRetract
public import ChiralBand.Joint.DetectPaths

@[expose] public section

noncomputable section
namespace DetectBoundary
open Chiral SphereBand Set Topology MatchBoundary CapHomology
open LensTower (L9)
open scoped LensTower

theorem swap_range {X : Type} [TopologicalSpace X] (k : C(S1 × S1,X)) :
    range k = range (Dual.swap k) := by
  ext x
  exact ⟨fun ⟨z,hz⟩ => ⟨z.swap,hz⟩,fun ⟨z,hz⟩ => ⟨z.swap,hz⟩⟩

theorem paths_of_homotopy (R : SmoothData) (p : C(L9,Space)) (A : Set Space)
    (hp : IsDouble A p) (reg : ∀ b : R.exterior, b ∈ R.regular ↔ b.val ∉ A)
    {j : C(S1 × S1, ↥(p ⁻¹' R.exterior))}
    (F : Dual.Filling Dual.standard j) (hF : ∀ x, F.i x = x.val)
    (i : C(S1 × S1, ↥(p ⁻¹' R.exterior))) (hi : range i = range j)
    (m : C(S1 × S1, ↥R.exterior)) (h : (cut p R.exterior).comp i = m)
    (hz : PreconnectedSpace ↥(m ⁻¹' R.regular)) (o : ↥(m ⁻¹' R.regular))
    (near : ((Subtype.val : R.exterior → Space) ⁻¹' R.ball ⊆ range m) →
      ∃ V : Set ↥R.exterior, IsOpen V ∧ (∀ w, w ∈ R.regular ∨ w ∈ V) ∧
      ∃ r : C(↥(punctured R.regular V), ↥(range (cut m R.regular))),
        ((PiHandle.incl (range (cut m R.regular))).comp r).Homotopic
          (PiHandle.incl (punctured R.regular V))) :
    PathConnectedSpace ↥(cut p R.exterior ⁻¹' R.regular) ∧
    LocallyPathConnectedSpace ↥(cut p R.exterior ⁻¹' R.regular) := by
  let := R.exterior_contractible
  let := R.exterior_locally
  let := R.openRegular.locallyPathConnectedSpace
  have hc : IsCoveringMap (cut (cut p R.exterior) R.regular) :=
    IsCoveringMapOn.isCoveringMap_restrictPreimage _
      ((hp.2.2.1.restrictPreimage _).mono fun b hb => (reg b).mp hb)
  refine ⟨?_,local_cover hc⟩
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨by simp⟩
  let := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) S1
  let := (R.openRegular.preimage m.continuous).locallyPathConnectedSpace
  let : ConnectedSpace ↥(m ⁻¹' R.regular) := { toPreconnectedSpace := hz, toNonempty := ⟨o⟩ }
  let : PathConnectedSpace ↥(m ⁻¹' R.regular) := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  have hj (x : ↥(p ⁻¹' R.exterior)) : x ∈ range i ↔ p x.val ∉ interior R.exterior :=
    hi.symm ▸ in_marking _ _ F hF hp.2.1 x
  have rim : (Subtype.val : R.exterior → Space) ⁻¹' R.ball ⊆ range m := by
    intro y hy
    obtain ⟨w,hw⟩ := hp.1.surjective y.val
    let a : ↥(p ⁻¹' R.exterior) := ⟨w,show p w ∈ R.exterior from hw.symm ▸ y.prop⟩
    have ha : p a.val = y.val := hw
    obtain ⟨z,hz⟩ := (hj a).mpr (by rw [ha]; exact R.ball_away hy)
    exact ⟨z,by rw [← h,ContinuousMap.comp_apply,hz]; exact Subtype.ext ha⟩
  obtain ⟨V,hv,cover,r,H⟩ := near rim
  apply lift_connected _ hc (liftMark _ _ i m h) (cut m R.regular) _
    (reaches R.openRegular hv cover _ o r H)
  rintro x ⟨z,hz⟩
  have he : m z.val = cut p R.exterior x.val := congrArg Subtype.val hz
  have ht' : p (i z.val).val = p x.val.val :=
    congrArg Subtype.val ((DFunLike.congr_fun h z.val).trans he)
  have hx := (hj _).mp (mem_range_self (f := i) z.val)
  obtain ⟨w,hw⟩ := (hj x.val).mpr (by rw [← ht']; exact hx)
  have hwm : m w ∈ R.regular := by
    rw [← h,ContinuousMap.comp_apply,hw]
    exact x.prop
  exact ⟨⟨w,hwm⟩,Subtype.ext hw⟩

end DetectBoundary
