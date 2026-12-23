-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.CornerGraph

@[expose] public section

noncomputable section
namespace Chiral.SmoothData
open ChiralBand BandCharts Filter Set Topology
open scoped ContDiff

abbrev EdgeY := ({0,1} : Set ℝ)
abbrev edge (s j : ℝ) : A := ((s,j),0)
def abscissa (R : SmoothData) (y : E3) := (R.e.symm y).1.1

variable (R : SmoothData) {j s : ℝ}

theorem edge_in (hs : s ∈ Icc (0:ℝ) 1) (hj : j ∈ EdgeY) :
    edge s j ∈ box R.a := square_subset_box R.ha ⟨edge_subset ⟨hs,hj⟩,rfl⟩

theorem edge_eq (hs : s ∈ Icc (0:ℝ) 1) (hj : j ∈ EdgeY) :
    R.e (edge s j) = R.b (s,j) := by
  have hp : (s,j) ∈ attachingEdges := ⟨hs,hj⟩
  have he : (widen R.ha).symm ((s,j),0) = edge s j :=
    Prod.ext (Prod.ext (compress_edge _ _ hp) rfl) rfl
  exact he ▸ R.model _ (edge_subset hp)

theorem edge_inv (hs : s ∈ Icc (0:ℝ) 1) (hj : j ∈ EdgeY) :
    R.e.symm (R.b (s,j)) = edge s j :=
  (congrArg R.e.symm (R.edge_eq hs hj).symm).trans (R.e.left_inv (R.source (R.edge_in hs hj)))

theorem abscissa_smooth (hs : s ∈ Icc (0:ℝ) 1) (hj : j ∈ EdgeY) :
    ContDiffAt ℝ ∞ R.abscissa (R.b (s,j)) := by
  let E := (widen R.ha).symm.toOpenPartialHomeomorph.trans R.e
  have he : (E : A → E3) = tube R.b := by
    ext1 x
    change R.e ((widen R.ha).symm x) = _
    rw [R.tube_eq,Function.comp_apply,Homeomorph.apply_symm_apply]
  have ht : (edge s j) ∈ E.source := by
    refine ⟨trivial,?_⟩
    change (widen R.ha).symm ((s,j),0) ∈ R.e.source
    have h : (widen R.ha).symm ((s,j),0) = edge s j :=
      Prod.ext (Prod.ext (compress_edge _ _ ⟨hs,hj⟩) rfl) rfl
    rw [h]
    exact R.source (R.edge_in hs hj)
  have hi := tube_inverse_smooth R.band he (edge_subset (show (s,j) ∈ attachingEdges from
    ⟨hs,hj⟩)) ht
  have eq : R.abscissa = compress R.a ∘ E.symm := by
    ext1 x
    exact (congrArg (fun z : A ↦ z.1.1)
      ((widen R.ha).symm_apply_apply (R.e.symm x))).symm
  rw [eq]
  exact (compress_smooth R.ha.le).contDiffAt.comp _ hi

theorem edge_unique (hs : s ∈ Icc (0:ℝ) 1) (hj : j ∈ EdgeY) :
    ∃ W ∈ 𝓝 (R.b (s,j)), InjOn R.abscissa (W ∩ R.K) :=
  arc_coordinate R.smooth (c := fun r ↦ R.b (r,j))
    (R.band.1.comp (contDiff_id.prodMk contDiff_const))
    (fun _ h ↦ edge_mem R.band ⟨h,hj⟩) hs (R.abscissa_smooth hs hj)
    (fun _ h ↦ congrArg (fun z : A ↦ z.1.1) (R.edge_inv h hj))

theorem corner (hs : s ∈ Icc (0:ℝ) 1) (hj : j ∈ EdgeY) :
    ∃ g : ℝ → ℝ × ℝ, g s = (j,0) ∧
      ∀ᶠ t in 𝓝 s, ContinuousAt g t ∧ R.e ((t,(g t).1),(g t).2) ∈ R.K := by
  obtain ⟨G,h0,hG⟩ := arc_graph R.smooth (c := fun r ↦ R.b (r,j))
    (R.band.1.comp (contDiff_id.prodMk contDiff_const))
    (fun _ h ↦ edge_mem R.band ⟨h,hj⟩) hs (R.abscissa_smooth hs hj)
    (fun _ h ↦ congrArg (fun z : A ↦ z.1.1) (R.edge_inv h hj))
  let f := R.e.symm ∘ G
  have ht : G s ∈ R.e.target := by
    rw [h0,← R.edge_eq hs hj]
    exact R.e.map_source (R.source (R.edge_in hs hj))
  refine ⟨fun t ↦ ((f t).1.2,(f t).2),?_,?_⟩
  · simp only [f,Function.comp_apply,h0,R.edge_inv hs hj,edge]
  filter_upwards [hG,hG.self_of_nhds.1.eventually (R.e.open_target.eventually_mem ht)]
    with t h hh
  have hc : ContinuousAt f t := (R.e.continuousAt_symm hh).comp h.1
  refine ⟨hc.fst.snd.prodMk_nhds hc.snd,?_⟩
  have ha : ((t,(f t).1.2),(f t).2) = f t := Prod.ext (Prod.ext h.2.2.symm rfl) rfl
  rw [ha]
  exact (R.e.right_inv hh).symm ▸ h.2.1

end Chiral.SmoothData
