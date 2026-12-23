-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.DetectMark
public import ChiralBand.Joint.FillingPull

@[expose] public section

/-!
# The torus in a filling is saturated over the boundary

The solid torus away from its seam projects outside the exterior.
On the other side, the complement of the compact solid torus is open
and hence projects to the interior. These two facts identify the seam
in every fiber without any extra assumption on the marking.
-/
noncomputable section
namespace DetectBoundary
open Set Topology MatchBoundary PiHandle DetectCover CapHomology CapHomology.RealHandle
open LensTower (L9)
open scoped unitInterval LensTower

variable {Y : Type} [TopologicalSpace Y] (p : C(L9,Y)) (D : Set Y)
  {P : Dual.Polar} {j : C(S1 × S1, ↥(p ⁻¹' D))} (F : Dual.Filling P j)
  (hF : ∀ x, F.i x = x.val)

include hF in
theorem at_seam (s t : S1) (r : I) :
    p (F.a ((0,P.q (s,r)),t)) ∈ D ↔ r = 1 := by
  constructor
  · intro h
    let x : ↥(p ⁻¹' D) := ⟨F.a ((0,P.q (s,r)),t),h⟩
    exact ((F.seam x s t r).mp (hF x)).2
  · rintro rfl
    rw [← F.along, hF]
    exact (j (s,t)).prop

include hF in
theorem outside_interior (z : S1 × S1) : p (j z).val ∉ interior D := by
  obtain ⟨s,t⟩ := z
  let g : C(I,Y) := ⟨fun r => p (F.a ((0,P.q (s,r)),t)),
    p.continuous.comp (F.a.continuous.comp ((continuous_const.prodMk
      (P.q.continuous.comp (continuous_const.prodMk continuous_id))).prodMk continuous_const))⟩
  intro h
  have hm : (1 : I) ∈ g ⁻¹' interior D := by
    change p (F.a ((0,P.q (s,1)),t)) ∈ interior D
    rwa [← F.along,hF]
  have he : g ⁻¹' interior D = {1} := by
    ext u
    exact ⟨fun hu => (at_seam p D F hF s t u).mp (interior_subset hu),
      fun hu => (show u = 1 from hu).symm ▸ hm⟩
  have hc : IsClopen (g ⁻¹' interior D) :=
    ⟨he.symm ▸ isClosed_singleton, isOpen_interior.preimage g.continuous⟩
  have h0 : (0 : I) ∈ g ⁻¹' interior D := (hc.eq_univ ⟨_,hm⟩).symm ▸ mem_univ _
  exact zero_ne_one ((at_seam p D F hF s t 0).mp (interior_subset h0))

include hF in
theorem in_marking (hop : IsOpenMap p) (x : ↥(p ⁻¹' D)) :
    x ∈ range j ↔ p x.val ∉ interior D := by
  constructor
  · rintro ⟨z,rfl⟩
    exact outside_interior p D F hF z
  · intro hn
    have hx : x.val ∈ range F.a := by
      by_contra hx
      have ho := hop _ (isCompact_range F.a.continuous).isClosed.isOpen_compl
      have sub : p '' (range F.a)ᶜ ⊆ D := by
        rintro _ ⟨v,hv,rfl⟩
        rcases F.cover v with ⟨w,rfl⟩ | h
        · rw [hF]
          exact w.prop
        · exact (hv h).elim
      exact hn ((interior_maximal sub ho) ⟨_,hx,rfl⟩)
    obtain ⟨⟨⟨k,d⟩,t⟩,he⟩ := hx
    obtain ⟨⟨s,r⟩,rfl⟩ := P.onto d
    rw [Subsingleton.elim k 0] at he
    exact ⟨(s,t),((F.seam x s t r).mp ((hF x).trans he.symm)).1.symm⟩

include hF in
theorem pair_filling (hop : IsOpenMap p) (U : Set ↥D) (hf : Double (cut p D) U)
    (m : C(S1 × S1,↥D)) (h : (cut p D).comp j = m) :
    ∀ z, ∃ w ≠ z, cut m U w = cut m U z := by
  subst m
  intro z
  let u := cut ((cut p D).comp j) U z
  let a : cut (cut p D) U ⁻¹' {u} := ⟨⟨j z.val,z.prop⟩,rfl⟩
  obtain ⟨b,hb,-⟩ := (Nat.card_eq_two_iff' a).mp (hf.two u)
  have he : cut p D b.val.val = cut p D (j z.val) := congrArg Subtype.val
    (show cut (cut p D) U b.val = u from b.prop)
  have hx : p b.val.val.val = p (j z.val).val := congrArg Subtype.val he
  have hm : b.val.val ∈ range j := (in_marking p D F hF hop _).mpr
    (hx.symm ▸ outside_interior p D F hF z.val)
  obtain ⟨w,hw⟩ := hm
  refine ⟨⟨w,show cut p D (j w) ∈ U from hw.symm ▸ b.val.prop⟩,?_,?_⟩
  · intro e
    apply hb
    exact Subtype.ext (Subtype.ext (hw.symm.trans (congrArg j (congrArg Subtype.val e))))
  · exact Subtype.ext ((congrArg (cut p D) hw).trans he)

include hF in
theorem of_filling [SimplyConnectedSpace ↥D] (hop : IsOpenMap p)
    (U : Set ↥D) (hu : IsOpen U) (hf : Double (cut p D) U)
    (m : C(S1 × S1,↥D)) (h : (cut p D).comp j = m) (hz : PreconnectedSpace ↥(m ⁻¹' U))
    (o : ↥(m ⁻¹' U)) (charts : LocalCharts ↥U) (V : Set ↥D) (hv : IsOpen V)
    (cover : ∀ w, w ∈ U ∨ w ∈ V)
    (r : C(↥(punctured U V), ↥(range (cut m U))))
    (H : ((incl (range (cut m U))).comp r).Homotopic (incl (punctured U V))) :
    Detects (cut m U) o := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨by simp⟩
  let := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) S1
  exact of_double _ U hu hf j (Dual.torus_injective F) m h hz o
    (pair_filling p D F hF hop U hf m h) charts V hv cover r H

end DetectBoundary
