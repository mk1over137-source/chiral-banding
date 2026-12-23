-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.DetectCover

@[expose] public section

/-! On an open part of a retract of a real normed space, paths with
fixed endpoints in a sufficiently small open neighborhood are homotopic
in the open part. The retraction need not preserve small balls. -/
noncomputable section
namespace DetectBoundary
open Set Metric Topology DetectCover

variable {M W E : Type} [TopologicalSpace M] [TopologicalSpace W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set W}

theorem charts_of_retract [LocallyPathConnectedSpace ↥U] (hu : IsOpen U)
    (e : M ≃ₜ E) (r : C(M,W)) (s : C(W,M)) (h : Function.LeftInverse r s) :
    LocalCharts ↥U := by
  let i : C(↥U,E) := ⟨fun x => e (s x.val),by fun_prop⟩
  let f : C(E,W) := ⟨fun z => r (e.symm z),by fun_prop⟩
  have hi (x : U) : f (i x) = x.val := by
    change r (e.symm (e (s x.val))) = x.val
    rw [e.symm_apply_apply, h x.val]
  intro x
  obtain ⟨d,hd,hsub⟩ := Metric.isOpen_iff.mp (hu.preimage f.continuous) (i x)
    (show f (i x) ∈ U from (hi x).symm ▸ x.prop)
  let D := ball (i x) d
  let := Metric.contractibleSpace_ball (x := i x) hd
  let g : C(↥D,↥U) := ⟨fun z => ⟨f z.val, hsub z.prop⟩,
    (f.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  let S := i ⁻¹' D
  have hx : x ∈ S := mem_ball_self hd
  refine ⟨pathComponentIn S x, (isOpen_ball.preimage i.continuous).pathComponentIn x,
    mem_pathComponentIn_self hx, isPathConnected_pathComponentIn hx, ?_⟩
  intro a b p q hp hq
  have hp' (t) : i (p t) ∈ D := show p t ∈ S from pathComponentIn_subset (hp t)
  have hq' (t) : i (q t) ∈ D := show q t ∈ S from pathComponentIn_subset (hq t)
  let a' : D := ⟨i a, by simpa using hp' 0⟩
  let b' : D := ⟨i b, by simpa using hp' 1⟩
  let lift (u : Path a b) (hu' : ∀ t, i (u t) ∈ D) : Path a' b' :=
    { toFun := fun t => ⟨i (u t),hu' t⟩
      source' := Subtype.ext (congrArg i u.source)
      target' := Subtype.ext (congrArg i u.target) }
  have ha : a = g a' := Subtype.ext (hi a).symm
  have hb : b = g b' := Subtype.ext (hi b).symm
  have hl (u : Path a b) (hu' : ∀ t, i (u t) ∈ D) :
      ((lift u hu').map g.continuous).cast ha hb = u :=
    Path.ext (funext fun t => Subtype.ext (hi (u t)))
  have hm := ((SimplyConnectedSpace.paths_homotopic (lift p hp') (lift q hq')).map g).pathCast ha hb
  rwa [hl, hl] at hm

end DetectBoundary
