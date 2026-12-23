-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Law.Index
public import ChiralBand.Law.HoleStep
public import ChiralBand.Law.Fits
public import ChiralBand.Joint.JointWitness
public import ChiralBand.Joint.JointIndex

@[expose] public section

/-! The capped trace of a band satisfies the signature law, so no band takes
`T(2,9)` to its mirror image. -/

noncomputable section

open Module Topology

namespace Chiral.Fit

open LensTower LensTower.Cyclic FreePlug GlueCover DoubleCyl Chiral.Cap Chiral.Cap.Principal
open Chiral.Carrier Chiral.Generic Chiral.Slab Chiral.Relative Chiral.Links

/-- Invariance of domain in dimension four. -/
theorem domains : Domains := fun _ _ hU c i ↦
  hU.image_of_continuousOn_of_injOn (E := E4) (F := E4) c i rfl

/-- Charts of a space over a charted space. -/
@[reducible] def lifted_charts {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace E4 X] {π : Y → X} (hπ : IsLocalHomeomorph π) : ChartedSpace E4 Y where
  atlas := {e | ∃ y, e = (hπ y).choose.trans (chartAt E4 (π y))}
  chartAt y := (hπ y).choose.trans (chartAt E4 (π y))
  mem_chart_source y := by
    refine ⟨(hπ y).choose_spec.1, ?_⟩
    change (hπ y).choose y ∈ (chartAt E4 (π y)).source
    rw [← congrFun (hπ y).choose_spec.2 y]
    exact mem_chart_source E4 (π y)
  chart_mem_atlas y := ⟨y, rfl⟩

/-- The signature law for the capped trace of a band and its triple cover. -/
theorem capped_law (R : SmoothData) {b : R.surgery.trace.W}
    (χ : FundamentalGroup R.surgery.trace.W b →* Deck) (hs : Function.Surjective χ)
    (u : H4 (Chiral.Cap.Base R)) (v : H4 (Chiral.Cap.Top R χ hs)) (hu : u ≠ 0)
    (push : push4 (projection R χ hs) v = (3 : ℚ) • u) : signature v = 3 * signature u := by
  obtain ⟨charts⟩ := Chiral.Joint.manifoldStep R
  have := Cap.baseCompact R
  have := Cap.baseHaus R
  have := Cap.totalCompact R χ hs
  have := Cap.totalHaus R χ hs
  have := top_connected R χ hs
  obtain ⟨l, r⟩ := capped_ranks R χ hs
  have := l.finite
  have := r.finite
  let _ := Principal.action R χ hs
  have q : IsQuotientCoveringMap (projection R χ hs) Deck := Principal.principal R χ hs
  have hπ : IsLocalHomeomorph (projection R χ hs) := q.isCoveringMap.isLocalHomeomorph
  have : ConnectedSpace (Chiral.Cap.Base R) := (down_onto R χ hs).connectedSpace (projection R χ hs).continuous
  let _ : ChartedSpace E4 (Chiral.Cap.Top R χ hs) := lifted_charts hπ
  obtain ⟨S⟩ := stage R χ hs
  have T := turns_ok R χ hs
  obtain ⟨y⟩ := (inferInstance : Nonempty (Chiral.Cap.Top R χ hs))
  let _ := S.top
  let _ := S.cpt
  let _ := S.charts
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (S.F × Chiral.Box.Sph) := wall_charts
  have : T2Space S.F := T2Space.of_injective_continuous (f := fun a : S.F ↦ S.j 0 (a, 0))
    (fun _ _ e ↦ (Prod.ext_iff.1 (S.j_inj 0 e)).1) (by fun_prop)
  obtain ⟨f, hf⟩ := local_side S domains
  refine index_law (E := E4) (by simp) (projection R χ hs) hπ (projection R χ hs y)
    (fun j ↦ turns R χ hs j y) (fun i j e ↦ T.one i j y e) ?_ (fun o ↦ ?_) hu push
  · ext x
    refine ⟨fun h ↦ T.all y x h.symm, ?_⟩
    rintro ⟨j, rfl⟩
    exact T.foot j y
  · exact hf.law hπ o (by simp) (by simp) (wall (open_slab domains (slab_cont S) (slab_inj S))
      (open_crust domains (slab_cont S) (slab_inj S))) (sheets S domains)

/-- **No band takes `T(2,9)` to its mirror image.** -/
theorem disproof : ¬ (ChiralBand.ConvertibleBySingleSmoothing (ChiralBand.torusKnot 9) (ChiralBand.torusKnot (-9))) := by
  intro hm
  obtain ⟨R, b, χ, hs, u, _, _, _, _, _, _, _, push, low, big, _⟩ := forced_gap hm
  have ne : u ≠ 0 := by
    intro h
    rw [h, signature_zero] at low
    omega
  have eq := capped_law R χ hs u _ ne push
  omega

end Chiral.Fit

