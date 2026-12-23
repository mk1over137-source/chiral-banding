-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.OrientTrace

@[expose] public section

/-! A compactly supported contraction of the ball in the actual band chart.
The induced map on the compactification is homotopic to the identity. -/
noncomputable section
namespace Chiral.Orient
open Topology Filter Set SphereBand LensTower ChiralBand
open scoped unitInterval

def compress (r : ℝ) (p : I × Space) : Space :=
  OnePoint.map (fun x : E3 => (1 - (p.1 : ℝ) * max 0 (min 1 (r + 1 - ‖x‖))) • x) p.2

theorem continuous_compress (r : ℝ) : Continuous (compress r) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t,x⟩
  induction x using OnePoint.rec with
  | coe x =>
    rw [ContinuousAt,nhds_prod_eq,OnePoint.nhds_coe_eq,prod_map_right,tendsto_map'_iff,
      ← nhds_prod_eq]
    have h : Continuous (fun q : I × E3 =>
        (1 - (q.1 : ℝ) * max 0 (min 1 (r + 1 - ‖q.2‖))) • q.2) := by fun_prop
    exact (OnePoint.continuous_coe.comp h).continuousAt
  | infty =>
    let K := Metric.closedBall (0 : E3) (r+1)
    have hK : IsCompact K := isCompact_closedBall _ _
    have hU := OnePoint.hasBasis_nhds_infty.mem_of_mem (i := K) ⟨hK.isClosed,hK⟩
    apply continuousAt_snd.congr
    filter_upwards [continuousAt_snd.preimage_mem_nhds hU]
    rintro ⟨u,y⟩ hy
    change y ∈ (↑) '' Kᶜ ∪ {(OnePoint.infty : Space)} at hy
    rcases hy with ⟨z,hz,rfl⟩ | (rfl : y = _)
    · have hb : r + 1 - ‖z‖ ≤ 0 := by
        have hh : r + 1 < ‖z‖ := by simpa [K,Metric.mem_closedBall] using hz
        exact sub_nonpos.mpr hh.le
      simp [compress,max_eq_left ((min_le_right _ _).trans hb)]
    · rfl

theorem shrink (R : SmoothData) :
    ∃ c : C(Space,Space), c.Homotopic (ContinuousMap.id Space) ∧
      ∀ x ∈ R.ball, c x = (↑(0 : E3) : Space) := by
  obtain ⟨r,hr⟩ := R.compactRegion.isBounded.exists_norm_le
  let c : C(Space,Space) :=
    ⟨fun y => compress r (1,y),(continuous_compress r).comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨c,ContinuousMap.Homotopic.symm ⟨⟨⟨compress r,continuous_compress r⟩,?_,fun _ => rfl⟩⟩,?_⟩
  · intro x
    change compress r (0,x) = x
    induction x using OnePoint.rec with
    | coe x => simp [compress]
    | infty => rfl
  · rintro _ ⟨x,hx,rfl⟩
    have h : (1 : ℝ) ≤ r + 1 - ‖x‖ := by linarith [hr x hx]
    simp [c,compress,min_eq_left h]

theorem trace_extension (R : SmoothData) :
    ∃ k : C(R.surgery.W,Space),
      (k.comp R.surgery.first.incoming).Homotopic R.left ∧
      (k.comp R.surgery.second.incoming).Homotopic R.right := by
  obtain ⟨c,hc,hv⟩ := shrink R
  have hl (z) : c (R.left (R.surgery.F.a z)) = (↑(0 : E3) : Space) :=
    hv _ (R.tangles.F.a z).property
  have hr (z) : c (R.right (R.surgery.G.a z)) = (↑(0 : E3) : Space) :=
    hv _ (R.tangles.G.a z).property
  obtain ⟨k,h₁,h₂⟩ := extend_trace R.surgery (c.comp R.left) (c.comp R.right) _ hl hr
    (fun x => congrArg c (R.actual_fillings.1 x))
  refine ⟨k,?_,?_⟩
  · rw [h₁]
    exact hc.comp (ContinuousMap.Homotopic.refl R.left)
  · rw [h₂]
    exact hc.comp (ContinuousMap.Homotopic.refl R.right)

end Chiral.Orient
