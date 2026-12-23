-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.BoxCollarExpand
public import ChiralBand.Joint.DetectCollar

@[expose] public section

/-!
# The exterior collar from a straightened box chart

Only the behavior of the chart on and outside the original box is used.
In particular the transverse coordinates of each of the four straight
trajectories stay constant. The level formula identifies the half-open
collar with a relatively open part of the exterior.
-/
noncomputable section
namespace Chiral.SmoothData
open Set Topology SphereBand BandCharts ChiralBand BoxCollar
open scoped unitInterval

theorem collarStraight (R : SmoothData) (e : OpenPartialHomeomorph A E3)
    (hs : box R.a ⊆ e.source) (he : Set.EqOn e R.e (box R.a))
    (hk : ∀ p ∈ e.source, p ∉ interior (box R.a) →
      (e p ∈ R.K ↔ p.1.2 ∈ ({0,1} : Set ℝ) ∧ p.2 = 0)) :
    DetectBoundary.Collar R.regular ((Subtype.val : R.exterior → SphereBand.Space) ⁻¹' R.ball) := by
  have hreg : e '' box R.a = R.region := he.image_eq
  have ext (p : A) (hp : p ∈ e.source) :
      (↑(e p) : SphereBand.Space) ∈ R.exterior ↔ 0 ≤ level R.a p := by
    change (↑(e p) : SphereBand.Space) ∉ (↑) '' interior R.region ↔ _
    rw [OnePoint.coe_injective.mem_set_image,← hreg,← BoxCollar.exterior R.ha p]
    by_cases h : p ∈ box R.a
    · exact not_congr (chart_interior hs h)
    · have ho : e p ∉ e '' box R.a := by
        rintro ⟨q,hq,eq⟩
        exact h (e.injOn (hs hq) hp eq ▸ hq)
      exact iff_of_true (fun hi => ho (interior_subset hi)) (fun hi => h (interior_subset hi))
  let S := frontier (box R.a)
  let B := (Subtype.val : R.exterior → SphereBand.Space) ⁻¹' R.ball
  have incl : S ⊆ box R.a := (BoxCollar.closed R.a).frontier_subset
  have comp : IsCompact S := (BoxCollar.compact R.a).of_isClosed_subset isClosed_frontier incl
  have : CompactSpace ↥S := isCompact_iff_compactSpace.mp comp
  have lev (p : S) : level R.a p.val = 0 := by
    simpa using (level_eq R.ha (show (0:ℝ) ≤ 0 from le_rfl) p.val).mpr p.property
  let edge : C(↥S,↥B) := by
    refine ⟨fun p => ⟨⟨↑(e p.val),?_⟩,?_⟩,?_⟩
    · exact (ext p.val (hs (incl p.property))).mpr (lev p).ge
    · exact mem_image_of_mem _ (show e p.val ∈ R.region by
        rw [← hreg]; exact mem_image_of_mem _ (incl p.property))
    · have hc := (e.continuousOn.mono (incl.trans hs)).domRestrict
      exact ((OnePoint.continuous_coe.comp hc).subtype_mk _).subtype_mk _
  have bij : Function.Bijective edge := by
    constructor
    · intro p q h
      have hh : (↑(e p.val) : SphereBand.Space) = ↑(e q.val) :=
        congrArg (fun z : B => z.val.val) h
      exact Subtype.ext (e.injOn (hs (incl p.property)) (hs (incl q.property))
        (OnePoint.coe_injective hh))
    · intro y
      have hy : y.val.val ∈ (↑) '' R.region := y.property
      rw [← hreg] at hy
      obtain ⟨_,⟨p,hp,rfl⟩,eq⟩ := hy
      have hx := (ext p (hs hp)).mp (eq.symm ▸ y.val.property)
      have hm : p ∈ S := by
        rw [show S = _ from (BoxCollar.closed R.a).frontier_eq]
        exact ⟨hp,(BoxCollar.exterior R.ha p).mpr hx⟩
      exact ⟨⟨p,hm⟩,Subtype.ext (Subtype.ext eq)⟩
  let start : ↥S ≃ₜ ↥B := (Equiv.ofBijective edge bij).toHomeomorphOfContinuousClosed
    edge.continuous edge.continuous.isClosedMap
  have : CompactSpace ↥B := start.compactSpace
  obtain ⟨δ,hδ,hsub⟩ := thickness e.open_source hs
  let time (t : I) := δ*t.val
  have nonneg (t : I) : 0 ≤ time t := mul_nonneg hδ.le t.property.1
  let coord (z : ↥B × I) := expand (time z.2) (start.symm z.1).val
  have sub (z : ↥B × I) : coord z ∈ e.source :=
    hsub _ (incl (start.symm z.1).property) _ ⟨nonneg z.2,mul_le_of_le_one_right hδ.le z.2.property.2⟩
  have eq (z : ↥B × I) : level R.a (coord z) = time z.2 :=
    (level_eq R.ha (nonneg z.2) _).mpr (start.symm z.1).property
  have cc : Continuous coord := continuous_expand.comp
    (((start.symm.continuous.comp continuous_fst).subtypeVal).prodMk
      (continuous_const.mul continuous_snd.subtypeVal))
  let c : C(↥B × I,↥R.exterior) := by
    refine ⟨fun z => ⟨↑(e (coord z)),(ext _ (sub z)).mpr ((eq z).symm ▸ nonneg z.2)⟩,?_⟩
    exact (OnePoint.continuous_coe.comp (e.continuousOn.comp_continuous cc sub)).subtype_mk _
  have start_eq (z : B) : c (z,0) = z.val := by
    have h : coord (z,0) = (start.symm z).val := by simp [coord,time]
    exact Subtype.ext ((congrArg (fun p => (↑(e p) : SphereBand.Space)) h).trans
      (congrArg (fun x : B => x.val.val) (start.apply_symm_apply z)))
  have ci : Function.Injective c := by
    rintro ⟨z,t⟩ ⟨w,u⟩ h
    have hh : coord (z,t) = coord (w,u) := e.injOn (sub _) (sub _)
      (OnePoint.coe_injective (congrArg Subtype.val h))
    have ht : t = u := Subtype.ext (mul_left_cancel₀ hδ.ne'
      ((eq (z,t)).symm.trans ((congrArg (level R.a) hh).trans (eq (w,u)))))
    subst u
    exact Prod.ext (start.symm.injective (Subtype.ext (inj (nonneg t) hh))) rfl
  have keep (z : B) (t : I) : c (z,t) ∈ R.regular ↔
      ¬ ((start.symm z).val.1.2 ∈ ({0,1} : Set ℝ) ∧ (start.symm z).val.2 = 0) := by
    have ho : coord (z,t) ∉ interior (box R.a) :=
      (BoxCollar.exterior R.ha _).mpr ((eq (z,t)).symm ▸ nonneg t)
    change (↑(e (coord (z,t))) : SphereBand.Space) ∉ (↑) '' R.K ↔ _
    rw [OnePoint.coe_injective.mem_set_image,hk _ (sub _) ho]
    exact not_congr (extent (nonneg t) _)
  refine ⟨c,(c.continuous.isClosedEmbedding ci).isEmbedding,start_eq,?_,?_⟩
  · intro z t
    exact (keep z t).trans ((keep z 0).symm.trans (by rw [start_eq]))
  · let V := e.source ∩ {p | level R.a p < δ}
    have hv : IsOpen V := e.open_source.inter (isOpen_lt (continuous_level R.a) continuous_const)
    have hv' : IsOpen (includeSet (e '' V)) := OnePoint.isOpen_image_coe.mpr
      (e.isOpen_image_of_subset_source hv inter_subset_left)
    have heq : c '' {z | z.2 < 1} =
        (Subtype.val : R.exterior → SphereBand.Space) ⁻¹' includeSet (e '' V) := by
      ext x
      constructor
      · rintro ⟨⟨z,t⟩,ht,rfl⟩
        have ht' : t.val < 1 := ht
        have hm : coord (z,t) ∈ V := ⟨sub _,(eq (z,t)).trans_lt
          (mul_lt_of_lt_one_right hδ ht')⟩
        exact mem_image_of_mem _ (mem_image_of_mem _ hm)
      · rintro ⟨_,⟨p,hp,rfl⟩,h⟩
        have hn := (ext p hp.1).mp (h.symm ▸ x.property)
        obtain ⟨q,hq,he'⟩ := onto R.ha p hn
        have hlt : level R.a p < δ := hp.2
        have hlt' := (div_lt_one hδ).mpr hlt
        let t : I := ⟨level R.a p/δ,div_nonneg hn hδ.le,hlt'.le⟩
        let z : B := start ⟨q,hq⟩
        have ht : time t = level R.a p := mul_div_cancel₀ _ hδ.ne'
        have hc : coord (z,t) = p := by
          change expand (time t) (start.symm (start ⟨q,hq⟩)).val = p
          rw [ht,start.symm_apply_apply]
          exact he'
        exact ⟨(z,t),show t.val < 1 from hlt',Subtype.ext
          ((congrArg (fun v => (↑(e v) : SphereBand.Space)) hc).trans h)⟩
    rw [heq]
    exact hv'.preimage continuous_subtypeVal
end Chiral.SmoothData
