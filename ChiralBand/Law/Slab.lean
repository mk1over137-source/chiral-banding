-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Law.Ball
public import ChiralBand.Law.Rules
public import ChiralBand.Law.Dom4
public import ChiralBand.Law.Slit
public import ChiralBand.Law.Column

@[expose] public section

/-! The wall around a product region, and its three sheets. -/

noncomputable section

namespace Chiral.Slab

open Topology Chiral.Box Chiral.Carrier Chiral.Generic Module Metric

/-- A space with charts at every point. -/
@[reducible] def charted {H X : Type} [TopologicalSpace H] [TopologicalSpace X]
    (h : ∀ x : X, ∃ e : OpenPartialHomeomorph X H, x ∈ e.source) : ChartedSpace H X where
  atlas := Set.range fun x ↦ (h x).choose
  chartAt x := (h x).choose
  mem_chart_source x := (h x).choose_spec
  chart_mem_atlas x := ⟨x, rfl⟩

/-- A change of the model. -/
@[reducible] def recharted {H H' X : Type} [TopologicalSpace H] [TopologicalSpace H']
    [TopologicalSpace X] [ChartedSpace H X] (e : H ≃ₜ H') : ChartedSpace H' X :=
  charted fun x ↦ ⟨(chartAt H x).trans e.toOpenPartialHomeomorph, by simp⟩

variable {F M N : Type} [TopologicalSpace F] [TopologicalSpace M] [TopologicalSpace N]

/-- The collar of the boundary of the box, along `F`. -/
def crust (Λ : (F × ℂ) × ℝ → M) (x : (F × Sph) × ℝ) : M :=
  Λ ((x.1.1, (box (x.1.2, x.2)).1), (box (x.1.2, x.2)).2)

/-- The open region. -/
def core (Λ : (F × ℂ) × ℝ → M) : Set M := Λ '' {x | ‖x.1.2‖ < 1 ∧ |x.2| < 1}

/-- The outside of the closed region. -/
def rest (Λ : (F × ℂ) × ℝ → M) : Set M := (Λ '' {x | ‖x.1.2‖ ≤ 1 ∧ |x.2| ≤ 1})ᶜ

variable {Λ : (F × ℂ) × ℝ → M}

theorem crust_cont (h : Continuous Λ) : Continuous (crust Λ) := by
  have b : Continuous fun x : (F × Sph) × ℝ ↦ box (x.1.2, x.2) := box_cont.comp (by fun_prop)
  exact h.comp ((continuous_fst.fst.prodMk b.fst).prodMk b.snd)

omit [TopologicalSpace F] [TopologicalSpace M] in
theorem crust_inj (h : Function.Injective Λ) : Function.Injective (crust Λ) := by
  rintro ⟨⟨f, s⟩, t⟩ ⟨⟨f', s'⟩, t'⟩ e
  obtain ⟨a, b⟩ := Prod.mk.inj (h e)
  obtain ⟨rfl, c⟩ := Prod.mk.inj a
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (box_inj (Prod.ext c b))
  rfl

omit [TopologicalSpace F] [TopologicalSpace M] in
theorem crust_range : Set.range (crust Λ) ⊆ Set.range Λ := by
  rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩

omit [TopologicalSpace F] [TopologicalSpace M] in
theorem core_range : core Λ ⊆ Set.range Λ := by
  rintro _ ⟨x, -, rfl⟩; exact ⟨x, rfl⟩

theorem wall [CompactSpace F] [T2Space M] (h : IsOpenEmbedding Λ) (k : IsOpenEmbedding (crust Λ)) :
    Wall (crust Λ) (core Λ) (rest Λ) where
  emb := k
  openA := by
    refine h.isOpenMap _ ?_
    exact (isOpen_lt continuous_fst.snd.norm continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const)
  openB := by
    refine (IsCompact.isClosed ?_).isOpen_compl
    refine IsCompact.image ?_ h.continuous
    have e : {x : (F × ℂ) × ℝ | ‖x.1.2‖ ≤ 1 ∧ |x.2| ≤ 1} =
        (Set.univ ×ˢ closedBall 0 1) ×ˢ Set.Icc (-1) 1 := by
      ext ⟨⟨f, q⟩, t⟩
      simp [abs_le]
    rw [e]
    exact (isCompact_univ.prod (isCompact_closedBall _ _)).prod isCompact_Icc
  apart := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, ⟨a, b⟩, rfl⟩ n
    exact n ⟨x, ⟨a.le, b.le⟩, rfl⟩
  all := by
    intro x
    by_cases hx : x ∈ Λ '' {x | ‖x.1.2‖ ≤ 1 ∧ |x.2| ≤ 1}
    · obtain ⟨⟨⟨f, q⟩, t⟩, ⟨a, b⟩, rfl⟩ := hx
      by_cases c : ‖q‖ < 1 ∧ |t| < 1
      · exact .inl ⟨_, c, rfl⟩
      · right; right
        obtain ⟨s, hs, hs'⟩ := bd_onto (q := q) (h := t) (by
          rw [not_and_or, not_lt, not_lt] at c
          exact le_antisymm (max_le a b) (le_max_iff.2 c))
        refine ⟨(f, s), ?_⟩
        simp only [crust, box_zero, hs, hs']
    · exact .inr (.inl hx)
  neg := by
    rintro ⟨f, s⟩ t ht
    exact ⟨_, box_neg s ht, rfl⟩
  pos := by
    rintro ⟨f, s⟩ t ht ⟨x, hx, e⟩
    rw [h.injective e] at hx
    exact box_pos s ht hx

/-- The region is an open piece of the four-manifold. -/
theorem open_slab (H : Domains) [ChartedSpace ℝ F] [ChartedSpace E4 M] (c : Continuous Λ)
    (i : Function.Injective Λ) : IsOpenEmbedding Λ := by
  let _ : ChartedSpace (ℝ × ℂ) (F × ℂ) := prodChartedSpace ℝ F ℂ ℂ
  let _ : ChartedSpace ((ℝ × ℂ) × ℝ) ((F × ℂ) × ℝ) := prodChartedSpace (ℝ × ℂ) (F × ℂ) ℝ ℝ
  exact H.embedding (V := (ℝ × ℂ) × ℝ) (by simp) c i

theorem open_crust (H : Domains) [ChartedSpace ℝ F] [ChartedSpace E4 M] (c : Continuous Λ)
    (i : Function.Injective Λ) : IsOpenEmbedding (crust Λ) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  let _ : ChartedSpace (ℝ × EuclideanSpace ℝ (Fin 2)) (F × Sph) :=
    prodChartedSpace ℝ F (EuclideanSpace ℝ (Fin 2)) Sph
  let _ : ChartedSpace ((ℝ × EuclideanSpace ℝ (Fin 2)) × ℝ) ((F × Sph) × ℝ) :=
    prodChartedSpace (ℝ × EuclideanSpace ℝ (Fin 2)) (F × Sph) ℝ ℝ
  exact H.embedding (V := (ℝ × EuclideanSpace ℝ (Fin 2)) × ℝ) (by simp) (crust_cont c) (crust_inj i)

/-- The wall is a three-manifold. -/
@[reducible] def wall_charts [ChartedSpace ℝ F] : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (F × Sph) := by
  haveI : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  letI : ChartedSpace (ℝ × EuclideanSpace ℝ (Fin 2)) (F × Sph) :=
    prodChartedSpace ℝ F (EuclideanSpace ℝ (Fin 2)) Sph
  exact recharted (H := ℝ × EuclideanSpace ℝ (Fin 2))
    (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (by simp)).toHomeomorph

/-- One continuous section gives three sheets. -/
theorem one_sheet {π : C(N, M)} {σ : Fin 3 → N → N} (T : Turns π σ) {U : Set M} {s : M → N}
    (c : ContinuousOn s U) (h : ∀ x ∈ U, π (s x) = x) : Sheets π U :=
  ⟨fun r x ↦ σ r (s x), fun r ↦ (T.cont r).comp_continuousOn c,
    fun _ x hx ↦ (T.foot _ _).trans (h x hx), fun _ _ _ _ e ↦ T.one _ _ _ e,
    fun _ hy ↦ T.all _ _ (h _ hy)⟩

/-- A lift of the region gives sheets over the region and its wall. -/
theorem slab_sheets {π : C(N, M)} {σ : Fin 3 → N → N} (T : Turns π σ) (sur : Function.Surjective π) (h : IsOpenEmbedding Λ)
    {l : (F × ℂ) × ℝ → N} (c : Continuous l) (e : ∀ x, π (l x) = Λ x) :
    Sheets π (core Λ ∪ Set.range (crust Λ)) := by
  rcases isEmpty_or_nonempty ((F × ℂ) × ℝ) with k | k
  · have : core Λ ∪ Set.range (crust Λ) = ∅ := by
      refine Set.subset_empty_iff.1 fun _ hx ↦ ?_
      exact k.elim ((Set.union_subset core_range crust_range) hx).choose
    rw [this]
    exact ⟨fun _ ↦ Function.surjInv sur, by simp, by simp, by simp, by simp⟩
  · let E := h.toOpenPartialHomeomorph Λ
    refine one_sheet T (s := l ∘ E.symm) ?_ ?_
    · refine c.comp_continuousOn (E.continuousOn_symm.mono ?_)
      rw [h.toOpenPartialHomeomorph_target]
      exact Set.union_subset core_range crust_range
    · intro x hx
      change π (l (E.symm x)) = x
      rw [e]
      refine E.right_inv ?_
      rw [h.toOpenPartialHomeomorph_target]
      exact Set.union_subset core_range crust_range hx

end Chiral.Slab
