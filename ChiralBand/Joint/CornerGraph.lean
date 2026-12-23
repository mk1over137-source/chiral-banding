-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.ExactExterior

@[expose] public section

/-! Retain the range and the local inverse in the argument for
BandCharts.arc_coordinate. This also controls the outside half of a
smooth arc at an endpoint of the band. -/
noncomputable section
namespace Chiral.SmoothData
open ChiralBand BandCharts Filter Set Topology
open scoped ContDiff

variable {K : Set E3}
lemma parameter_range (hk : IsSmoothKnot K) {y : E3} (hy : y ∈ K) :
    ∃ (γ : ℝ → E3) (g : E3 → ℝ), ContDiff ℝ ∞ γ ∧ DifferentiableAt ℝ g y ∧
      range γ = K ∧ γ (g y) = y ∧ ∀ᶠ z in 𝓝 y, z ∈ K → γ (g z) = z := by
  obtain ⟨γ,hγ,hp,hi,hd,rfl⟩ := hk
  have hr : γ '' Icc 0 1 = range γ := by simpa using hp.image_Icc one_pos 0
  have ht : ∃ t ∈ Ico (0 : ℝ) 1, γ t = y := by
    rw [← hr] at hy
    obtain ⟨t,ht,he⟩ := hy
    rcases ht.2.eq_or_lt with h|h
    · subst t
      exact ⟨0,⟨le_rfl,one_pos⟩,(show γ 1 = γ 0 by simpa using hp 0).symm.trans he⟩
    · exact ⟨t,⟨ht.1,h⟩,he⟩
  obtain ⟨t,ht,rfl⟩ := ht
  obtain ⟨L,_,hL⟩ := exists_dual_vector ℝ (deriv γ t) (norm_ne_zero_iff.mpr (hd t))
  have hL₀ : L (deriv γ t) ≠ 0 := by rw [hL]; simpa using hd t
  have hf := L.hasStrictFDerivAt.comp_hasStrictDerivAt t
    (hγ.contDiffAt.hasStrictDerivAt_deriv (by simp))
  let u := hf.localInverse (L ∘ γ) _ t hL₀
  have hu : ∀ᶠ r in 𝓝 t, u (L (γ r)) = r := hf.eventually_left_inverse hL₀
  have hd' : DifferentiableAt ℝ u (L (γ t)) :=
    (hf.to_localInverse hL₀).hasDerivAt.differentiableAt
  refine ⟨γ,u ∘ L,hγ,hd'.comp (γ t) L.differentiableAt,rfl,congrArg γ hu.self_of_nhds,?_⟩
  filter_upwards [short_branch hγ.continuous hp hi ht
    (U := {r | u (L (γ r)) = r}) hu] with z hz hz'
  obtain ⟨r,hr',rfl⟩ := hz hz'
  exact congrArg γ hr'

/-- Suppose an ambient coordinate `x` parametrizes a closed subarc of the knot, and `s` is a
parameter of that subarc, possibly an endpoint. Then for all `r` near `s` the knot contains a
point `G r` with coordinate `r`, and `G` is continuous at `r`. -/
lemma arc_graph (hk : IsSmoothKnot K) {c : ℝ → E3} (hc : ContDiff ℝ ∞ c)
    (hck : MapsTo c (Icc 0 1) K) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {x : E3 → ℝ}
    (hx : ContDiffAt ℝ ∞ x (c s)) (hxc : ∀ r ∈ Icc (0 : ℝ) 1, x (c r) = r) :
    ∃ G : ℝ → E3, G s = c s ∧
    ∀ᶠ r in 𝓝 s, ContinuousAt G r ∧ G r ∈ K ∧ x (G r) = r := by
  obtain ⟨γ,g,hγ,hg,hrange,he,hl⟩ := parameter_range hk (hck hs)
  let f := x ∘ γ
  let l := g ∘ c
  have hf : ContDiffAt ℝ ∞ f (l s) := by
    apply ContDiffAt.comp (l s) _ hγ.contDiffAt
    change ContDiffAt ℝ ∞ x (γ (g (c s)))
    rwa [he]
  have hd := hf.hasStrictDerivAt_deriv (by simp)
  have hdl : DifferentiableAt ℝ l s :=
    hg.comp s ((hc.differentiable (by simp)) s)
  have hd₀ : deriv f (l s) ≠ 0 := by
    have hder := hd.hasDerivAt.comp s hdl.hasDerivAt
    have hI : id =ᶠ[𝓝[Icc (0 : ℝ) 1] s] f ∘ l := by
      have he' := (hc.continuous.continuousAt (x := s)).eventually hl
      filter_upwards [he'.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r hr hr'
      change r = x (γ (g (c r)))
      rw [hr (hck hr'), hxc r hr']
    have hs' : id s = (f ∘ l) s := by
      change s = x (γ (g (c s)))
      rw [he,hxc s hs]
    have hu := uniqueDiffOn_Icc zero_lt_one s hs
    have hv := (hder.hasDerivWithinAt.congr_of_eventuallyEq hI hs').derivWithin hu
    rw [derivWithin_id s _ hu] at hv
    intro h
    rw [h,zero_mul] at hv
    exact one_ne_zero hv
  let H := (hd.hasStrictFDerivAt_equiv hd₀).toOpenPartialHomeomorph f
  have hs' : l s ∈ H.source :=
    (hd.hasStrictFDerivAt_equiv hd₀).mem_toOpenPartialHomeomorph_source
  have ha : H (l s) = s := by
    change x (γ (g (c s))) = s
    rw [he,hxc s hs]
  have ht : s ∈ H.target := ha ▸ H.map_source hs'
  refine ⟨γ ∘ H.symm,?_,?_⟩
  · have h : H.symm s = l s := (congrArg H.symm ha.symm).trans (H.left_inv hs')
    rw [Function.comp_apply,h]
    exact he
  filter_upwards [H.open_target.mem_nhds ht] with r hr
  exact ⟨hγ.continuous.continuousAt.comp (H.continuousAt_symm hr),
    hrange ▸ mem_range_self _,H.right_inv hr⟩

end Chiral.SmoothData
