-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.ExactExterior

@[expose] public section

/-! Round the actual closed band box without moving its boundary into its interior. -/
noncomputable section
namespace Chiral.SmoothData
open SphereBand BandCharts ChiralBand Set Topology Metric

abbrev Solid := ↥(Metric.closedBall (0 : A) 1)
def origin : Solid := ⟨0,mem_closedBall_self zero_le_one⟩

variable (R : SmoothData)

theorem roundModel : ∃ e : ↥R.ball ≃ₜ Solid,
    ∀ z : ↥R.ball, z.val ∈ R.exterior ↔ ‖(e z).val‖ = 1 := by
  have c : Convex ℝ (box R.a) :=
    ((convex_Icc _ _).prod (convex_Icc _ _)).prod (convex_Icc _ _)
  have k : IsCompact (box R.a) := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have n : (interior (box R.a)).Nonempty := by
    refine ⟨((1/2,1/2),0),?_⟩
    simp only [box,interior_prod_eq,interior_Icc,mem_prod,mem_Ioo]
    constructor
    · constructor <;> constructor <;> linarith [R.ha]
    · exact ⟨neg_lt_zero.mpr R.ha,R.ha⟩
  obtain ⟨g,_,hg,hf⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall c n k.isBounded
  rw [k.isClosed.closure_eq] at hg
  let f : ↥(box R.a) ≃ₜ Solid := (g.image _).trans (Homeomorph.setCongr hg)
  let u : ↥(box R.a) ≃ₜ ↥R.region :=
    R.e.homeomorphOfImageSubsetSource R.source rfl
  let v : ↥R.region ≃ₜ ↥R.ball := OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage _
  let e := u.trans v
  refine ⟨e.symm.trans f,fun z ↦ ?_⟩
  obtain ⟨p,rfl⟩ := e.surjective z
  change (e p).val ∈ R.exterior ↔ ‖(f (e.symm (e p))).val‖ = 1
  rw [e.symm_apply_apply]
  change (↑(R.e p.val) : Space) ∉ (↑) '' interior (R.e '' box R.a) ↔ ‖g p.val‖ = 1
  rw [OnePoint.coe_injective.mem_set_image,chart_interior R.source p.property,
    ← mem_sphere_zero_iff_norm, ← hf, g.injective.mem_set_image,
    k.isClosed.frontier_eq,mem_sdiff]
  exact ⟨fun h ↦ ⟨p.property,h⟩,fun h ↦ h.2⟩

def round : ↥R.ball ≃ₜ Solid := R.roundModel.choose

theorem round_rim (z : R.ball) : z.val ∈ R.exterior ↔ ‖(R.round z).val‖ = 1 :=
  R.roundModel.choose_spec z

def center : Space := (R.round.symm origin).val

theorem center_out : R.center ∉ R.exterior := by
  unfold center
  rw [R.round_rim,R.round.apply_symm_apply]
  simp [origin]

def puncture (x : Space) : ↥({x}ᶜ : Set Space) ≃ₜ E3 := by
  let e : ↥({x}ᶜ : Set Space) ≃ₜ ↥({toSphere x}ᶜ : Set (Metric.sphere
      (0 : EuclideanSpace ℝ (Fin 4)) 1)) := toSphere.subtype fun z ↦ not_congr
    toSphere.injective.eq_iff.symm
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3+1) := ⟨by simp⟩
  let f := stereographic' 3 (toSphere x)
  exact e.trans ((Homeomorph.setCongr (stereographic'_source (n := 3) (toSphere x)).symm).trans
    (f.toHomeomorphSourceTarget.trans ((Homeomorph.setCongr
      (stereographic'_target (n := 3) (toSphere x))).trans (Homeomorph.Set.univ _))))

end Chiral.SmoothData
