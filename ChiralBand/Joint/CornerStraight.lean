-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.CornerAffine

@[expose] public section

/-! A neighbourhood of the entire closed box can be recharted so that
the original knot consists of exactly two straight strands there. The
recharting fixes every point of the closed box, including its rim. -/
noncomputable section
namespace Chiral.SmoothData
open ChiralBand BandCharts Filter Set Topology
open scoped ContDiff

def strand : Set A := {p | p.1.2 ∈ EdgeY ∧ p.2 = 0}

theorem closedStrand : IsClosed strand :=
  ((isClosed_singleton.union isClosed_singleton).preimage
    (continuous_snd.comp continuous_fst)).inter (isClosed_singleton.preimage continuous_snd)

theorem isolate {j : ℝ} (hj : j ∈ EdgeY) : ∀ᶠ x in 𝓝 j, x ∈ EdgeY → x = j := by
  rcases (show j = 0 ∨ j = 1 from hj) with rfl|rfl
  · filter_upwards [gt_mem_nhds (zero_lt_one : (0:ℝ)<1)] with x hx h
    exact (show x = 0 ∨ x = 1 from h).resolve_right (ne_of_lt hx)
  · filter_upwards [lt_mem_nhds (zero_lt_one : (0:ℝ)<1)] with x hx h
    exact (show x = 0 ∨ x = 1 from h).resolve_left (ne_of_gt hx)

namespace Rails
variable {R : SmoothData} (D : Rails R)

theorem abscissa_eq (p : A) (hp : p ∈ D.extChart.source) :
    R.abscissa (D.extChart p) = p.1.1 :=
  by have h := congrArg (fun u : A ↦ u.1.1) (R.e.left_inv (show D.changeChart p ∈ R.e.source from hp.2)); exact h

theorem near_edge {s j : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hj : j ∈ EdgeY) :
    ∀ᶠ p in 𝓝 (edge s j), D.extChart p ∈ R.K ↔ p ∈ strand := by
  obtain ⟨W,hW,hI⟩ := R.edge_unique hs hj
  have hp := R.edge_in hs hj
  have he : D.extChart (edge s j) = R.b (s,j) := (D.agree hp).trans (R.edge_eq hs hj)
  rw [← he] at hW
  have hs' := D.fixed_source hp
  have h₁ := D.extChart.open_source.eventually_mem hs'
  have h₂ := (D.extChart.continuousAt hs').eventually (show ∀ᶠ y in 𝓝 (D.extChart (edge s j)), y ∈ W from hW)
  have hf : Continuous fun p : A ↦ edge p.1.1 j := by unfold edge; fun_prop
  have hc : ContinuousAt (fun p : A ↦ p.1.1) (edge s j) := by fun_prop
  have hq : ContinuousAt (fun p : A ↦ p.1.2) (edge s j) := by fun_prop
  have ht : ContinuousAt (fun p : A ↦ edge p.1.1 j) (edge s j) := hf.continuousAt
  filter_upwards [h₁,h₂,ht.eventually h₁,ht.eventually h₂,
    hc.eventually (D.along hs hj),hq.eventually (isolate hj)] with p h₁p h₂p h₁e h₂e hk hi
  constructor
  · intro h
    have e : D.extChart p = D.extChart (edge p.1.1 j) :=
      hI ⟨h₂p,h⟩ ⟨h₂e,hk⟩ ((D.abscissa_eq p h₁p).trans (D.abscissa_eq _ h₁e).symm)
    have eq : p = edge p.1.1 j := D.extChart.injOn h₁p h₁e e
    exact eq.symm ▸ (show edge p.1.1 j ∈ strand from ⟨hj,rfl⟩)
  · intro h
    have eq : p = edge p.1.1 j := Prod.ext (Prod.ext rfl (hi h.1)) h.2
    exact (congrArg D.extChart eq).symm ▸ hk

theorem near_box (p : A) (hp : p ∈ box R.a) :
    ∀ᶠ q in 𝓝 p, D.extChart q ∈ R.K ↔ q ∈ strand := by
  by_cases h : p ∈ strand
  · obtain ⟨⟨s,j⟩,z⟩ := p
    obtain ⟨hj,rfl⟩ := (show j ∈ EdgeY ∧ z = 0 from h)
    exact D.near_edge hp.1.1 hj
  have hn : D.extChart p ∉ R.K := by
    rw [D.agree hp]
    intro hk
    have ht : R.e p ∈ R.e '' box R.a ∩ R.K := ⟨mem_image_of_mem _ hp,hk⟩
    rw [R.k_in] at ht
    obtain ⟨⟨s,j⟩,ha,he⟩ := ht
    have heq := R.e.injOn (R.source (R.edge_in ha.1 ha.2)) (R.source hp)
      ((R.edge_eq ha.1 ha.2).trans he)
    exact h (heq ▸ (show edge s j ∈ strand from ⟨ha.2,rfl⟩))
  filter_upwards [closedStrand.isOpen_compl.eventually_mem h,
    (D.extChart.continuousAt (D.fixed_source hp)).eventually
      ((knot_compact R.smooth).isClosed.isOpen_compl.eventually_mem hn)] with q hq he
  exact iff_of_false he hq

end Rails

theorem straighten (R : SmoothData) :
    ∃ e : OpenPartialHomeomorph A E3, box R.a ⊆ e.source ∧ Set.EqOn e R.e (box R.a) ∧
      ∀ p ∈ e.source, e p ∈ R.K ↔ p.1.2 ∈ EdgeY ∧ p.2 = 0 := by
  obtain ⟨D⟩ := R.rails
  let S : Set A := {p | D.extChart p ∈ R.K ↔ p ∈ strand}
  refine ⟨D.extChart.restr S,fun p hp ↦ ?_,D.agree,fun p hp ↦ ?_⟩
  · rw [OpenPartialHomeomorph.restr_source]
    exact ⟨D.fixed_source hp,mem_interior_iff_mem_nhds.mpr (D.near_box _ hp)⟩
  · rw [OpenPartialHomeomorph.restr_source] at hp
    exact (show p ∈ S from interior_subset hp.2)

end Chiral.SmoothData
