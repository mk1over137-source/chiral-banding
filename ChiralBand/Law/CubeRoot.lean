-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import Mathlib
public import ChiralBand.Law.OrientTools
public import TauCeti.Topology.IsLocalHomeomorph.Basic

@[expose] public section

/-! The cube root cover of a closed oriented manifold with a map to the circle.

`Root θ` : pairs of a point and a cube root of `θ` there. It is a compact
space with charts, and its projection to the base is a local homeomorphism. -/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Chiral.Level

open Module QuadraticForm
open LinearMap (BilinForm)

variable {V₁ V₂ V₃ V₄ : Type*} [AddCommGroup V₁] [Module ℚ V₁] [AddCommGroup V₂] [Module ℚ V₂]
  [AddCommGroup V₃] [Module ℚ V₃] [AddCommGroup V₄] [Module ℚ V₄]

theorem prod_eq {P Q : Submodule ℚ V₁} {R S : Submodule ℚ V₂} (h : P.prod R = Q.prod S) :
    P = Q ∧ R = S := by
  constructor <;> ext x
  · have := SetLike.ext_iff.1 h (x, 0)
    simpa using this
  · have := SetLike.ext_iff.1 h (0, x)
    simpa using this

/-- Four forms split at one common level. -/
theorem four [FiniteDimensional ℚ V₁] [FiniteDimensional ℚ V₂] [FiniteDimensional ℚ V₃]
    [FiniteDimensional ℚ V₄]
    {B₁ : BilinForm ℚ V₁} (s₁ : B₁.IsSymm) (n₁ : B₁.Nondegenerate) (L₁ : Levels B₁)
    {B₂ : BilinForm ℚ V₂} (s₂ : B₂.IsSymm) (n₂ : B₂.Nondegenerate) (L₂ : Levels B₂)
    {B₃ : BilinForm ℚ V₃} (s₃ : B₃.IsSymm) (n₃ : B₃.Nondegenerate) (L₃ : Levels B₃)
    {B₄ : BilinForm ℚ V₄} (s₄ : B₄.IsSymm) (n₄ : B₄.Nondegenerate) (L₄ : Levels B₄)
    {a b : ℝ} (hab : a < b) :
    ∃ t, a < t ∧ t < b ∧
      total B₁ = sig B₁ (L₁.above t) + sig B₁ (L₁.below t) ∧
      total B₂ = sig B₂ (L₂.above t) + sig B₂ (L₂.below t) ∧
      total B₃ = sig B₃ (L₃.above t) + sig B₃ (L₃.below t) ∧
      total B₄ = sig B₄ (L₄.above t) + sig B₄ (L₄.below t) := by
  obtain ⟨s, t, as, st, tb, p, q⟩ := generic
    (P := fun t ↦ (L₁.above t).prod (L₂.above t)) (R := fun t ↦ (L₃.above t).prod (L₄.above t))
    (fun _ _ h ↦ Submodule.prod_mono (L₁.mono h) (L₂.mono h))
    (fun _ _ h ↦ Submodule.prod_mono (L₃.mono h) (L₄.mono h)) hab
  obtain ⟨p₁, p₂⟩ := prod_eq p
  obtain ⟨p₃, p₄⟩ := prod_eq q
  exact ⟨t, as.trans st, tb, split s₁ n₁ (L₁.perp s₁ st p₁), split s₂ n₂ (L₂.perp s₂ st p₂),
    split s₃ n₃ (L₃.perp s₃ st p₃), split s₄ n₄ (L₄.perp s₄ st p₄)⟩

end Chiral.Level

namespace Chiral.Carrier

open Module TopologicalSpace Topology

section Charts

variable {M N E : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace E]

/-- Charts pulled back along a local homeomorphism. -/
@[instance_reducible]
def charts [ChartedSpace E N] {π : M → N} (hπ : IsLocalHomeomorph π) : ChartedSpace E M where
  atlas := Set.range fun x ↦ (hπ.localInverseAt x).symm.trans (chartAt E (π x))
  chartAt x := (hπ.localInverseAt x).symm.trans (chartAt E (π x))
  mem_chart_source x := by simp
  chart_mem_atlas x := ⟨x, rfl⟩

/-- A chart around every point gives charts. -/
@[instance_reducible]
def made (h : ∀ x : M, ∃ e : OpenPartialHomeomorph M E, x ∈ e.source) : ChartedSpace E M where
  atlas := Set.range fun x ↦ (h x).choose
  chartAt x := (h x).choose
  mem_chart_source x := (h x).choose_spec
  chart_mem_atlas x := ⟨x, rfl⟩

end Charts

section Raise

variable {M N P E : Type} [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
  [TopologicalSpace P] [T2Space P] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E M] [ChartedSpace E N] [ChartedSpace E P] {n : ℕ}

/-- Orientations that agree near every point agree. -/
theorem test {u v : TauCeti.HomologicalOrientation M E n}
    (h : ∀ x, ∃ U : Opens M, x ∈ U ∧ u.comap U.isOpenEmbedding' = v.comap U.isOpenEmbedding') :
    u = v := by
  ext x : 1
  obtain ⟨U, hx, e⟩ := h x
  have := DFunLike.congr_fun e (⟨x, hx⟩ : U)
  rw [TauCeti.HomologicalOrientation.comap_apply, TauCeti.HomologicalOrientation.comap_apply]
    at this
  exact (U.isOpenEmbedding'.localOrientationEquiv ⟨x, hx⟩ n).symm.injective this

omit [T2Space M] [T2Space N] in
theorem small {π : M → N} (hπ : IsLocalHomeomorph π) (x : M) :
    ∃ U : Opens M, x ∈ U ∧ IsOpenEmbedding (π ∘ (Subtype.val : U → M)) := by
  refine ⟨⟨(hπ.localInverseAt x).target, (hπ.localInverseAt x).open_target⟩,
    hπ.self_mem_localInverseAt_target, ?_⟩
  refine (hπ.comp (Opens.isOpenEmbedding' _).isLocalHomeomorph).isOpenEmbedding_of_injective ?_
  intro a b h
  exact Subtype.ext (hπ.injOn_localInverseAt_target a.2 b.2 h)

/-- Lifting an orientation twice is lifting it once. -/
theorem raise_raise {π : M → N} (hπ : IsLocalHomeomorph π) {τ : N → P} (hτ : IsLocalHomeomorph τ)
    (o : TauCeti.HomologicalOrientation P E n) :
    raise hπ (raise hτ o) = raise (hτ.comp hπ) o := by
  refine test fun x ↦ ?_
  obtain ⟨U, hx, hU⟩ := small (hτ.comp hπ) x
  have hV : IsOpenEmbedding (π ∘ (Subtype.val : U → M)) :=
    hτ.isOpenEmbedding_of_comp hU (hπ.continuous.comp continuous_subtypeVal)
  exact ⟨U, hx, by rw [raise_comap hπ _ _ hV, raise_comap hτ _ hV hU, raise_comap (hτ.comp hπ) _ _ hU]⟩

/-- For an open embedding, lifting is restriction. -/
theorem raise_eq {j : M → N} (hj : IsOpenEmbedding j) (o : TauCeti.HomologicalOrientation N E n) :
    raise hj.isLocalHomeomorph o = o.comap hj := by
  have := raise_comap hj.isLocalHomeomorph o IsOpenEmbedding.id hj
  rwa [TauCeti.HomologicalOrientation.comap_id] at this

theorem raise_neg {π : M → N} (hπ : IsLocalHomeomorph π)
    (o : TauCeti.HomologicalOrientation N E n) : raise hπ (-o) = -raise hπ o := by
  refine test fun x ↦ ?_
  obtain ⟨U, hx, hU⟩ := small hπ x
  exact ⟨U, hx, by rw [raise_comap hπ _ _ hU, TauCeti.HomologicalOrientation.comap_neg,
    TauCeti.HomologicalOrientation.comap_neg, raise_comap hπ _ _ hU]⟩

/-- The lifted orientation does not depend on the proof that the map is a local
homeomorphism, nor on how the map is written. -/
theorem raise_congr {π τ : M → N} (hπ : IsLocalHomeomorph π) (hτ : IsLocalHomeomorph τ)
    (e : π = τ) (o : TauCeti.HomologicalOrientation N E n) : raise hπ o = raise hτ o := by
  subst e
  rfl

end Raise

section Root

variable {K E : Type} [TopologicalSpace K] [T2Space K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E K] {n : ℕ}

/-- Pairs of a cube root of `θ` and the point where it is taken. -/
abbrev Root (θ : C(K, Circle)) : Type := Function.Pullback (fun z : Circle ↦ z ^ 3) θ

variable (θ : C(K, Circle))

def foot : C(Root θ, K) := ⟨fun p ↦ p.1.2, continuous_snd.comp continuous_subtypeVal⟩

def turn : C(Root θ, Circle) := ⟨fun p ↦ p.1.1, continuous_fst.comp continuous_subtypeVal⟩

omit [T2Space K] [CompactSpace K] in
theorem foot_local : IsLocalHomeomorph (foot θ) :=
  (Circle.isQuotientCoveringMap_npow 3).isCoveringMap.isLocalHomeomorph.pullback_snd θ.continuous

instance : CompactSpace (Root θ) :=
  isCompact_iff_compactSpace.1 (isClosed_eq ((continuous_pow 3).comp continuous_fst)
    (θ.continuous.comp continuous_snd)).isCompact

instance : ChartedSpace E (Root θ) := charts (foot_local θ)

omit [T2Space K] [CompactSpace K] in
theorem root_cube : Cube θ (foot θ) (turn θ) where
  root p := p.2
  inj _ _ h k := Subtype.ext (Prod.ext k h)
  all x z h := ⟨⟨(z, x), h⟩, rfl, rfl⟩

variable (o : TauCeti.HomologicalOrientation K E n) (hn : finrank ℝ E = n)

theorem raise_lifted {M N : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [TopologicalSpace N] [T2Space N] [CompactSpace N] [ChartedSpace E M] [ChartedSpace E N]
    {π : C(N, M)} (hπ : IsLocalHomeomorph π) (o : TauCeti.HomologicalOrientation M E n) :
    Lifted o (raise hπ o) π := by
  intro U s hs h
  have e : π ∘ s = (Subtype.val : U → M) := funext h
  rw [raise_comap hπ o hs (e ▸ U.isOpenEmbedding')]
  exact o.comap_congr _ _ e

end Root

end Chiral.Carrier
