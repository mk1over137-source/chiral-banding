module

public import ChiralBand.Joint.BandCharts
public import ChiralBand.Joint.TorusHomeo
public import ChiralBand.Joint.TorusParam
public import ChiralBand.Joint.LensLocal

@[expose] public section

-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045

noncomputable section
open ChiralBand
open Topology Filter Set

open SphereBand LensTower TorusChart LensBranch BandCharts

namespace Chiral

/-- The exact statement's positive parametrization agrees point by point
with the branch curve of the explicit map from L(9,1). -/
theorem chart_eq (t : ℝ) : chart exactAdjust (↑(torusKnotPoint 9 t)) = standard t := by
  apply Subtype.ext
  ext i
  fin_cases i
  · exact (exact_param t).1
  · exact (exact_param t).2

theorem chart_image : chart exactAdjust '' includeSet (torusKnot 9) = range standard := by
  unfold includeSet torusKnot
  rw [image_image, ← range_comp]
  exact congrArg range (funext chart_eq)

def IsDouble (A : Set Space) (p : L9 → Space) : Prop :=
  IsQuotientMap p ∧ IsOpenMap p ∧ IsCoveringMapOn p Aᶜ ∧
    (∀ x ∈ A, Nat.card (p ⁻¹' {x}) = 1) ∧ (∀ x ∉ A, Nat.card (p ⁻¹' {x}) = 2) ∧
    (∀ x ∈ A, LensBranch.Local.LocalSquare p A x)

theorem over_curve (e : Space ≃ₜ S3) {A : Set Space} (h : e '' A = range standard) :
    IsDouble A (transport e) :=
  ⟨quotient_transport e, open_transport e, transport_cover e h,
    transport_branch_degree e h, transport_regular_degree e h,LensBranch.Local.transport_local e h⟩

lemma trans_image {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (e : X ≃ₜ Y) (f : Y ≃ₜ Z) (s : Set X) : (e.trans f) '' s = f '' (e '' s) :=
  (Set.image_image f e s).symm

lemma symm_im (e : Space ≃ₜ Space) (s : Set Space) : e.symm '' (e '' s) = s := by
  rw [Set.image_image]
  simp

/-- A replacement of two arcs in a common chart, retaining the data that
the end identifications are homotopic to the identity on the sphere. -/
structure Replacement where
  K : Set E3
  J : Set E3
  b : B → E3
  a : ℝ
  ha : 0 < a
  e : OpenPartialHomeomorph A E3
  source : box a ⊆ e.source
  model : ∀ p ∈ square, e ((widen ha).symm (p,0)) = b p
  k_in : e '' box a ∩ K = b '' attachingEdges
  j_in : e '' box a ∩ J = b '' freeEdges
  k_front : frontier (e '' box a) ∩ K = b '' corners
  j_front : frontier (e '' box a) ∩ J = b '' corners
  outside : K \ e '' box a = J \ e '' box a
  f : Space ≃ₜ Space
  g : Space ≃ₜ Space
  f_id : ContinuousMap.Homotopic (ContinuousMap.id Space) ⟨f,f.continuous⟩
  g_id : ContinuousMap.Homotopic (ContinuousMap.id Space) ⟨g,g.continuous⟩
  before : IsDouble (includeSet K) (transport (f.symm.trans (chart exactAdjust)))
  after : IsDouble (includeSet J)
    (transport ((g.trans mirror.onePointCongr.symm).trans (chart exactAdjust)))

end Chiral
