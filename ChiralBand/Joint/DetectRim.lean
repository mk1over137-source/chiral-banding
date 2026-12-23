-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.DetectFilling
public import ChiralBand.Joint.ExactExterior

@[expose] public section

/-! The torus marking projects onto the whole rim of the original box. -/
noncomputable section
namespace Chiral.SmoothData
open SphereBand BandCharts ChiralBand Set Topology MatchBoundary
open CapHomology (S1)

variable (R : SmoothData)

theorem ball_away : R.ball ⊆ (interior R.exterior)ᶜ := by
  have c : Convex ℝ (box R.a) :=
    ((convex_Icc _ _).prod (convex_Icc _ _)).prod (convex_Icc _ _)
  have k : IsCompact (box R.a) := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have n : (interior (box R.a)).Nonempty := by
    refine ⟨((1/2,1/2),0),?_⟩
    simp only [box,interior_prod_eq,interior_Icc,mem_prod,mem_Ioo]
    constructor
    · constructor <;> constructor <;> linarith [R.ha]
    · exact ⟨neg_lt_zero.mpr R.ha,R.ha⟩
  have he : closure (interior (box R.a)) = box R.a :=
    (c.closure_interior_eq_closure_of_nonempty_interior n).trans k.isClosed.closure_eq
  have hc : ContinuousOn R.e (closure (interior (box R.a))) := by
    rw [he]
    exact R.e.continuousOn.mono R.source
  have hs : R.e '' interior (box R.a) ⊆ interior R.region :=
    interior_maximal (image_mono interior_subset)
      (R.e.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans R.source))
  have hi := hc.image_closure.trans (closure_mono hs)
  rw [he] at hi
  rw [exterior, interior_compl, compl_compl]
  exact (image_mono hi).trans (image_closure_subset_closure_image OnePoint.continuous_coe)

theorem rim_marked {j : C(S1 × S1, ↥(R.left ⁻¹' R.exterior))}
    (F : Dual.Filling Dual.standard j) (hF : ∀ x, F.i x = x.val)
    (m : C(S1 × S1, ↥R.exterior)) (h : (cut R.left R.exterior).comp j = m) :
    (Subtype.val : R.exterior → Space) ⁻¹' R.ball ⊆ range m := by
  intro y hy
  obtain ⟨x,hx⟩ := R.before.1.surjective y.val
  let v : ↥(R.left ⁻¹' R.exterior) := ⟨x,show R.left x ∈ R.exterior from
    (show R.left x = y.val from hx).symm ▸ y.prop⟩
  have hv : R.left v.val = y.val := hx
  have hj : v ∈ range j := (DetectBoundary.in_marking _ _ F hF R.before.2.1 v).mpr
    (by rw [hv]; exact R.ball_away hy)
  obtain ⟨z,hz⟩ := hj
  refine ⟨z,?_⟩
  rw [← h,ContinuousMap.comp_apply,hz]
  exact Subtype.ext hv

end Chiral.SmoothData
