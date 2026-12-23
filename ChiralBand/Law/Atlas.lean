-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import Mathlib
public import ChiralBand.Law.Rules
public import ChiralBand.Law.Frame

@[expose] public section

/-! Charts pulled back along local homeomorphisms.

`Fits 𝒜 φ x` : the map `φ` is `C¹` at `x` in the charts `𝒜`. If a space is
covered by partial homeomorphisms to `M` whose changes fit the charts of `M`,
it gets charts itself (`soft_over`). -/

set_option backward.isDefEq.respectTransparency false

set_option linter.unusedSectionVars false

noncomputable section

namespace Chiral.Carrier

open Topology

variable {V M K : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [TopologicalSpace M]
  [TopologicalSpace K] {𝒜 : (V → M) → V → Prop}

/-- The charts of `K` over the charts of `M`. -/
def Over (𝒜 : (V → M) → V → Prop) (𝒥 : Set (OpenPartialHomeomorph K M)) (q : V → K) (u : V) :
    Prop :=
  ∃ p, ∃ J ∈ 𝒥, 𝒜 p u ∧ p u ∈ J.target ∧ ∀ᶠ x in 𝓝 u, q x = J.symm (p x)

theorem Fits.congr {φ ψ : M → M} {x : M} (A : Soft 𝒜) (h : Fits 𝒜 φ x) (e : φ =ᶠ[𝓝 x] ψ) :
    Fits 𝒜 ψ x := by
  obtain ⟨q, u, q', u', g, a, rfl, c, d, k, l, m⟩ := h
  refine ⟨q, u, q', u', g, a, rfl, c, d.trans e.self_of_nhds, k, l, ?_⟩
  filter_upwards [m, (A.cont a).eventually e] with t a b
  rw [a, b]

theorem Fits.refl {q : V → M} {u : V} (h : 𝒜 q u) : Fits 𝒜 id (q u) :=
  ⟨q, u, q, u, id, h, rfl, h, rfl, contDiffAt_id, rfl, Filter.Eventually.of_forall fun _ ↦ rfl⟩

/-- A `C¹` map read between two given charts. -/
theorem Fits.read (A : Soft 𝒜) {φ : M → M} {q q' : V → M} {u u' : V} (h : Fits 𝒜 φ (q u))
    (a : 𝒜 q u) (b : 𝒜 q' u') (e : q' u' = φ (q u)) :
    ∃ g : V → V, ContDiffAt ℝ 1 g u ∧ g u = u' ∧ ∀ᶠ t in 𝓝 u, q' (g t) = φ (q t) := by
  obtain ⟨p, x, p', x', g, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
  obtain ⟨i, i₁, i₂, i₃⟩ := A.join a h₁ h₂.symm
  obtain ⟨j, j₁, j₂, j₃⟩ := A.join h₃ b (h₄.trans e.symm)
  have g₁ : ContDiffAt ℝ 1 (g ∘ i) u := ContDiffAt.comp u (by rw [i₂]; exact h₅) i₁
  have t₁ : Filter.Tendsto i (𝓝 u) (𝓝 x) := i₂ ▸ i₁.continuousAt.tendsto
  have t₂ : Filter.Tendsto (g ∘ i) (𝓝 u) (𝓝 x') := by
    have := g₁.continuousAt.tendsto
    rwa [Function.comp_apply, i₂, h₆] at this
  refine ⟨j ∘ g ∘ i, ContDiffAt.comp u (by rw [Function.comp_apply, i₂, h₆]; exact j₁) g₁, ?_, ?_⟩
  · simp only [Function.comp_apply, i₂, h₆, j₂]
  · filter_upwards [i₃, t₁.eventually h₇, t₂.eventually j₃] with t a b c
    change q' (j (g (i t))) = _
    rw [show q' (j (g (i t))) = p' (g (i t)) from c, b, a]

/-- Charts over the charts of another space. -/
theorem soft_over (A : Soft 𝒜) {𝒥 : Set (OpenPartialHomeomorph K M)}
    (h : ∀ J ∈ 𝒥, ∀ J' ∈ 𝒥, ∀ k ∈ J.source, k ∈ J'.source → (∃ q u, 𝒜 q u ∧ q u = J k) →
      Fits 𝒜 (fun x ↦ J' (J.symm x)) (J k)) : Soft (Over 𝒜 𝒥) where
  emb := by
    rintro q u ⟨p, J, hJ, a, b, c⟩
    obtain ⟨e, eu, he⟩ := A.emb a
    let S : Set V := {x | q x = J.symm (p x)}
    refine ⟨(e.trans J.symm).restr S, ⟨⟨eu, ?_⟩, mem_interior_iff_mem_nhds.2 c⟩, fun x hx ↦ ?_⟩
    · change e u ∈ J.target
      rw [(he u eu).1]
      exact b
    · obtain ⟨⟨x₁, x₂⟩, x₃⟩ := hx
      have x₂ : e x ∈ J.target := x₂
      rw [(he x x₁).1] at x₂
      refine ⟨?_, p, J, hJ, (he x x₁).2, x₂, mem_interior_iff_mem_nhds.1 x₃⟩
      change J.symm (e x) = q x
      rw [(he x x₁).1]
      exact (interior_subset (s := S) x₃ : q x = _).symm
  join := by
    rintro q u q' u' ⟨p, J, hJ, a, b, c⟩ ⟨p', J', hJ', a', b', c'⟩ e
    have e₁ : q u = J.symm (p u) := c.self_of_nhds
    have e₂ : q' u' = J'.symm (p' u') := c'.self_of_nhds
    have s₁ : q u ∈ J.source := e₁ ▸ J.map_target b
    have s₂ : q u ∈ J'.source := by
      rw [e, e₂]
      exact J'.map_target b'
    have k₁ : J (q u) = p u := by rw [e₁, J.right_inv b]
    have k₂ : J' (q u) = p' u' := by rw [e, e₂, J'.right_inv b']
    have f := h J hJ J' hJ' (q u) s₁ s₂ ⟨p, u, a, k₁.symm⟩
    rw [k₁] at f
    obtain ⟨g, g₁, g₂, g₃⟩ := f.read A a a' (by rw [← e₁, k₂])
    refine ⟨g, g₁, g₂, ?_⟩
    have t : Filter.Tendsto g (𝓝 u) (𝓝 u') := g₂ ▸ g₁.continuousAt.tendsto
    have n₁ : ∀ᶠ x in 𝓝 u, p x ∈ J.target := (A.cont a).eventually_mem (J.open_target.mem_nhds b)
    have n₂ : ∀ᶠ x in 𝓝 u, J.symm (p x) ∈ J'.source := by
      have : ContinuousAt (fun x ↦ J.symm (p x)) u := (J.continuousAt_symm b).comp (A.cont a)
      exact this.eventually_mem (J'.open_source.mem_nhds (e₁ ▸ s₂))
    filter_upwards [c, t.eventually c', g₃, n₁, n₂] with x x₁ x₂ x₃ x₄ x₅
    rw [x₂, x₃, J'.left_inv x₅, x₁]

end Chiral.Carrier
