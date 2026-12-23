-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import Mathlib

@[expose] public section

/-! Small motions along a map that is a submersion in charts.

`Soft` : a family of charts whose changes are continuously differentiable.
`Move v q u T D` : near the point `q u` the map `T (y, c)` starts at `y`, is
continuously differentiable in the chart, and its velocity in `c` has the image
`D` under `v`. Moves can be composed, and `D` adds up (`Move.comp`). A compact
set on which `v` is a submersion has a move with `D` positive definite
(`exists_move`). -/

set_option linter.unusedSectionVars false

noncomputable section

namespace Chiral.Carrier

open Topology Metric RealInnerProductSpace

variable {V W Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [TopologicalSpace Y]

/-- Charts of `Y` given as germs of maps from `V`, with changes of class `C¹`. -/
structure Soft (𝒜 : (V → Y) → V → Prop) : Prop where
  emb : ∀ {q u}, 𝒜 q u → ∃ e : OpenPartialHomeomorph V Y, u ∈ e.source ∧
    ∀ x ∈ e.source, e x = q x ∧ 𝒜 q x
  join : ∀ {q u q' u'}, 𝒜 q u → 𝒜 q' u' → q u = q' u' →
    ∃ g : V → V, ContDiffAt ℝ 1 g u ∧ g u = u' ∧ ∀ᶠ x in 𝓝 u, q' (g x) = q x

/-- A motion that starts at the identity, seen in the chart `q` at `u`. -/
def Move (v : Y → W) (q : V → Y) (u : V) (T : Y × W → Y) (D : W →L[ℝ] W) : Prop :=
  ∃ G : V × W → V, ContDiffAt ℝ 1 G (u, 0) ∧ (∀ᶠ x in 𝓝 u, G (x, 0) = x) ∧
    (∀ᶠ p in 𝓝 (u, (0 : W)), q (G p) = T (q p.1, p.2)) ∧
    ∀ c, fderiv ℝ (v ∘ q) u (fderiv ℝ G (u, 0) (0, c)) = D c

variable {𝒜 : (V → Y) → V → Prop} {v : Y → W}

theorem Soft.cont (A : Soft 𝒜) {q : V → Y} {u : V} (h : 𝒜 q u) : ContinuousAt q u := by
  obtain ⟨e, hu, he⟩ := A.emb h
  refine (e.continuousAt hu).congr ?_
  filter_upwards [e.open_source.mem_nhds hu] with x hx using (he x hx).1

/-- A function that is `C¹` in one chart is `C¹` in every chart. -/
theorem Soft.smooth (A : Soft 𝒜) {q q' : V → Y} {u u' : V} (h : 𝒜 q u) (h' : 𝒜 q' u')
    (e : q u = q' u') (c : ContDiffAt ℝ 1 (v ∘ q') u') : ContDiffAt ℝ 1 (v ∘ q) u := by
  obtain ⟨g, hg, gu, k⟩ := A.join h h' e
  have := (gu.symm ▸ c : ContDiffAt ℝ 1 (v ∘ q') (g u)).comp u hg
  refine this.congr_of_eventuallyEq ?_
  filter_upwards [k] with x hx
  simp only [Function.comp_apply, hx]

/-- Staying in place is a motion. -/
theorem Move.stay {q : V → Y} {u : V} {T : Y × W → Y}
    (h : ∀ᶠ p in 𝓝 (u, (0 : W)), T (q p.1, p.2) = q p.1) : Move v q u T 0 := by
  refine ⟨Prod.fst, contDiffAt_fst, Filter.Eventually.of_forall fun _ ↦ rfl, ?_, fun c ↦ ?_⟩
  · filter_upwards [h] with p hp using hp.symm
  · rw [fderiv_fst]
    simp

/-- Motions can be made one after the other. -/
theorem Move.comp {q : V → Y} {u : V} {T T' : Y × W → Y} {D D' : W →L[ℝ] W}
    (h : Move v q u T D) (h' : Move v q u T' D') :
    Move v q u (fun p ↦ T' (T p, p.2)) (D + D') := by
  obtain ⟨G, G₁, G₂, G₃, G₄⟩ := h
  obtain ⟨H, H₁, H₂, H₃, H₄⟩ := h'
  have Gu : G (u, 0) = u := G₂.self_of_nhds
  have dG := (G₁.differentiableAt one_ne_zero).hasFDerivAt
  have dH := (H₁.differentiableAt one_ne_zero).hasFDerivAt
  have cont : Filter.Tendsto (fun p : V × W ↦ (G p, p.2)) (𝓝 (u, 0)) (𝓝 (u, 0)) := by
    have : ContinuousAt (fun p : V × W ↦ (G p, p.2)) (u, 0) :=
      G₁.continuousAt.prodMk continuousAt_snd
    rw [ContinuousAt, Gu] at this
    exact this
  have dH' : HasFDerivAt H (fderiv ℝ H (u, 0)) (G (u, 0), (u, (0 : W)).2) := by rwa [Gu]
  have d := dH'.comp (u, (0 : W)) (dG.prodMk hasFDerivAt_snd)
  have one (x : V) : fderiv ℝ H (u, 0) (x, 0) = x := by
    have a : HasFDerivAt (fun x : V ↦ H (x, 0))
        ((fderiv ℝ H (u, 0)).comp ((ContinuousLinearMap.id ℝ V).prod 0)) u :=
      dH.comp u ((hasFDerivAt_id u).prodMk (hasFDerivAt_const (0 : W) u))
    have b : HasFDerivAt (fun x : V ↦ H (x, 0)) (ContinuousLinearMap.id ℝ V) u :=
      (hasFDerivAt_id u).congr_of_eventuallyEq H₂
    have := DFunLike.congr_fun (a.unique b) x
    simpa using this
  refine ⟨fun p ↦ H (G p, p.2), ?_, ?_, ?_, fun c ↦ ?_⟩
  · exact ContDiffAt.comp (u, (0 : W)) (g := H) (by rw [Gu]; exact H₁) (G₁.prodMk contDiffAt_snd)
  · filter_upwards [G₂, H₂] with x a b
    rw [a, b]
  · filter_upwards [G₃, cont.eventually H₃] with p a b
    rw [b, a]
  · have : fderiv ℝ (fun p : V × W ↦ H (G p, p.2)) (u, 0) (0, c) =
        fderiv ℝ G (u, 0) (0, c) + fderiv ℝ H (u, 0) (0, c) := by
      rw [show fderiv ℝ (fun p : V × W ↦ H (G p, p.2)) (u, 0) = _ from d.fderiv]
      change fderiv ℝ H (u, 0) (fderiv ℝ G (u, 0) (0, c), c) = _
      rw [← one (fderiv ℝ G (u, 0) (0, c)), ← map_add]
      simp [one]
    rw [this, map_add, G₄, H₄]
    rfl

/-- A chart in which `v` is a submersion gives a motion near its centre. -/
theorem basic_move [T2Space Y] (A : Soft 𝒜) {q₀ : V → Y} {u₀ : V} (h₀ : 𝒜 q₀ u₀)
    (c₀ : ContDiffAt ℝ 1 (v ∘ q₀) u₀) (s₀ : Function.Surjective (fderiv ℝ (v ∘ q₀) u₀)) :
    ∃ T : Y × W → Y, ∃ N ∈ 𝓝 (q₀ u₀), ∀ q u, 𝒜 q u → ContDiffAt ℝ 1 (v ∘ q) u →
      ∃ D, Move v q u T D ∧ (∀ c, 0 ≤ ⟪c, D c⟫) ∧ (q u ∈ N → ∀ c, c ≠ 0 → 0 < ⟪c, D c⟫) := by
  classical
  obtain ⟨e, eu, he⟩ := A.emb h₀
  obtain ⟨R, hR⟩ := (fderiv ℝ (v ∘ q₀) u₀).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 s₀)
  have pos : ∀ᶠ x in 𝓝 u₀, ∀ c, c ≠ 0 → 0 < ⟪c, fderiv ℝ (v ∘ q₀) x (R c)⟫ := by
    have t : ContinuousAt (fun x ↦ (fderiv ℝ (v ∘ q₀) x).comp R) u₀ :=
      (c₀.continuousAt_fderiv one_ne_zero).clm_comp continuousAt_const
    have := Metric.tendsto_nhds.1 t (1 / 2) (by norm_num)
    filter_upwards [this] with x hx c hc
    rw [hR, dist_eq_norm] at hx
    have a := ((fderiv ℝ (v ∘ q₀) x).comp R - ContinuousLinearMap.id ℝ W).le_opNorm c
    have b := abs_real_inner_le_norm c
      (((fderiv ℝ (v ∘ q₀) x).comp R - ContinuousLinearMap.id ℝ W) c)
    have k : ⟪c, fderiv ℝ (v ∘ q₀) x (R c)⟫ =
        ⟪c, ((fderiv ℝ (v ∘ q₀) x).comp R - ContinuousLinearMap.id ℝ W) c⟫ + ‖c‖ ^ 2 := by
      simp [inner_sub_right]
    have hc := norm_pos_iff.2 hc
    have := (abs_le.1 b).1
    rw [k]
    nlinarith
  have sm := c₀.eventually (by simp)
  have inE : ∀ᶠ x in 𝓝 u₀, x ∈ e.source := e.open_source.mem_nhds eu
  obtain ⟨r, hr, sub⟩ := Metric.eventually_nhds_iff_ball.1
    ((inE.and pos).and sm)
  let β : ContDiffBump u₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have inB {x : V} (hx : β x ≠ 0) : x ∈ ball u₀ r := by
    have : x ∈ Function.support β := hx
    rw [β.support_eq] at this
    exact ball_subset_ball (by change r / 2 ≤ r; linarith) this
  let K : Set Y := e '' closedBall u₀ (r / 2)
  have hK : IsClosed K := by
    refine ((isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn.mono ?_)).isClosed
    exact fun x hx ↦ (sub x (closedBall_subset_ball (by linarith) hx)).1.1
  let T (p : Y × W) : Y :=
    if p.1 ∈ e.target then e (e.symm p.1 + β (e.symm p.1) • R p.2) else p.1
  refine ⟨T, e '' ball u₀ (r / 2), ?_, fun q u hq c ↦ ?_⟩
  · rw [← (he u₀ eu).1, ← e.map_nhds_eq eu]
    exact Filter.image_mem_map (ball_mem_nhds _ (by positivity))
  · by_cases ht : q u ∈ e.target
    · obtain ⟨u₁, h₁, e₁⟩ : ∃ u₁ ∈ e.source, e u₁ = q u := ⟨_, e.map_target ht, e.right_inv ht⟩
      have a₁ := (he u₁ h₁).2
      have e₂ : q u = q₀ u₁ := by rw [← e₁, (he u₁ h₁).1]
      obtain ⟨g, g₁, g₂, g₃⟩ := A.join hq a₁ e₂
      obtain ⟨g', g₄, g₅, g₆⟩ := A.join a₁ hq e₂.symm
      obtain ⟨e', eu', he'⟩ := A.emb hq
      have near : ∀ᶠ x in 𝓝 u, g x ∈ e.source ∧ e (g x) = q x := by
        have : ∀ᶠ x in 𝓝 u, g x ∈ e.source :=
          g₁.continuousAt.eventually_mem (g₂.symm ▸ e.open_source.mem_nhds h₁)
        filter_upwards [this, g₃] with x a b
        exact ⟨a, by rw [(he _ a).1, b]⟩
      let H (p : V × W) : V := g p.1 + β (g p.1) • R p.2
      have Hu : H (u, 0) = u₁ := by simp [H, g₂]
      have H₁ : ContDiffAt ℝ 1 H (u, 0) := by
        have a : ContDiffAt ℝ 1 (fun p : V × W ↦ g p.1) (u, 0) :=
          ContDiffAt.comp (u, (0 : W)) (g := g) g₁ contDiffAt_fst
        exact a.add ((β.contDiffAt.comp (u, (0 : W)) a).smul
          (R.contDiff.contDiffAt.comp (u, (0 : W)) contDiffAt_snd))
      have Ht : Filter.Tendsto H (𝓝 (u, 0)) (𝓝 u₁) := by
        have := H₁.continuousAt
        rwa [ContinuousAt, Hu] at this
      refine ⟨β u₁ • (fderiv ℝ (v ∘ q₀) u₁).comp R, ⟨g' ∘ H, ?_, ?_, ?_, fun c' ↦ ?_⟩, ?_, ?_⟩
      · exact ContDiffAt.comp (u, (0 : W)) (g := g') (by rw [Hu]; exact g₄) H₁
      · have t : Filter.Tendsto (fun x ↦ g' (g x)) (𝓝 u) (𝓝 u) := by
          have a : ContinuousAt g' (g u) := g₂.symm ▸ g₄.continuousAt
          have : ContinuousAt (fun x ↦ g' (g x)) u := a.comp g₁.continuousAt
          rwa [ContinuousAt, g₂, g₅] at this
        have k : ∀ᶠ x in 𝓝 u, q (g' (g x)) = q₀ (g x) :=
          (g₂ ▸ g₁.continuousAt.tendsto : Filter.Tendsto g (𝓝 u) (𝓝 u₁)).eventually g₆
        filter_upwards [t.eventually (e'.open_source.mem_nhds eu'), e'.open_source.mem_nhds eu', k,
          g₃] with x a b c d
        have : g' (g x) = x := e'.injOn a b (by rw [(he' _ a).1, (he' _ b).1, c, d])
        simpa [H] using this
      · have n₁ : ∀ᶠ p in 𝓝 (u, (0 : W)), g p.1 ∈ e.source ∧ e (g p.1) = q p.1 :=
          (continuousAt_fst (p := (u, (0 : W)))).eventually near
        have in₁ : ∀ᶠ x in 𝓝 u₁, x ∈ e.source := e.open_source.mem_nhds h₁
        have n₂ := Ht.eventually (in₁.and g₆)
        filter_upwards [n₁, n₂] with p a b
        have tp : q p.1 ∈ e.target := a.2 ▸ e.map_source a.1
        have : e.symm (q p.1) = g p.1 := by rw [← a.2, e.left_inv a.1]
        change q (g' (H p)) = if q p.1 ∈ e.target then _ else _
        rw [ite_eq_left tp, b.2, ← (he _ b.1).1, this]
      · have d₁ := (g₄.differentiableAt one_ne_zero).hasFDerivAt
        have d₂ : HasFDerivAt (fun c : W ↦ H (u, c)) (β u₁ • R) 0 := by
          have : (fun c : W ↦ H (u, c)) = fun c ↦ u₁ + β u₁ • R c := by
            ext c
            simp [H, g₂]
          rw [this]
          exact ((R.hasFDerivAt).const_smul (β u₁)).const_add u₁
        have d₃ : HasFDerivAt (fun c : W ↦ (g' ∘ H) (u, c)) ((fderiv ℝ g' u₁).comp (β u₁ • R)) 0 := by
          exact HasFDerivAt.comp (0 : W) (g := g') (by rw [Hu]; exact d₁) d₂
        have d₄ : HasFDerivAt (g' ∘ H) (fderiv ℝ (g' ∘ H) (u, 0)) (u, 0) := by
          refine (DifferentiableAt.comp _ ?_ (H₁.differentiableAt one_ne_zero)).hasFDerivAt
          rw [Hu]
          exact g₄.differentiableAt one_ne_zero
        have d₅ : HasFDerivAt (fun c : W ↦ (g' ∘ H) (u, c))
            ((fderiv ℝ (g' ∘ H) (u, 0)).comp ((0 : W →L[ℝ] V).prod (ContinuousLinearMap.id ℝ W)))
            0 := d₄.comp (0 : W) ((hasFDerivAt_const u (0 : W)).prodMk (hasFDerivAt_id 0))
        have k := DFunLike.congr_fun (d₅.unique d₃) c'
        have k : fderiv ℝ (g' ∘ H) (u, 0) (0, c') = fderiv ℝ g' u₁ (β u₁ • R c') := by simpa using k
        have l : fderiv ℝ (v ∘ q₀) u₁ = (fderiv ℝ (v ∘ q) u).comp (fderiv ℝ g' u₁) := by
          have a : v ∘ q₀ =ᶠ[𝓝 u₁] (v ∘ q) ∘ g' := by
            filter_upwards [g₆] with x hx
            simp only [Function.comp_apply, hx]
          rw [a.fderiv_eq, fderiv_comp _ (by rw [g₅]; exact c.differentiableAt one_ne_zero)
            (g₄.differentiableAt one_ne_zero), g₅]
        rw [k, l]
        simp
      · intro c'
        by_cases b : β u₁ = 0
        · simp [b]
        · by_cases k : c' = 0
          · simp [k]
          · have := (sub u₁ (inB b)).1.2 c' k
            simp only [smul_apply, ContinuousLinearMap.comp_apply,
              real_inner_smul_right]
            exact mul_nonneg β.nonneg this.le
      · rintro ⟨x, hx, ex⟩ c' k
        have : x = u₁ := e.injOn (sub x (ball_subset_ball (by linarith) hx)).1.1 h₁ (ex.trans e₁.symm)
        subst this
        have b : 0 < β x := β.pos_of_mem_ball hx
        simp only [smul_apply, ContinuousLinearMap.comp_apply,
          real_inner_smul_right]
        exact mul_pos b ((sub x (inB b.ne')).1.2 c' k)
    · have nK : q u ∉ K := by
        rintro ⟨x, hx, ex⟩
        exact ht (ex ▸ e.map_source (sub x (closedBall_subset_ball (by linarith) hx)).1.1)
      refine ⟨0, Move.stay ?_, by simp, ?_⟩
      · have : ∀ᶠ p in 𝓝 (u, (0 : W)), q p.1 ∉ K :=
          (ContinuousAt.comp (x := (u, (0 : W))) (A.cont hq) continuousAt_fst).eventually_mem
            (hK.isOpen_compl.mem_nhds nK)
        filter_upwards [this] with p hp
        by_cases tp : q p.1 ∈ e.target
        · have b : β (e.symm (q p.1)) = 0 := by
            refine β.zero_of_le_dist (not_lt.1 fun lt ↦ hp ⟨e.symm (q p.1), ?_, e.right_inv tp⟩)
            exact mem_closedBall.2 (le_of_lt lt)
          change (if q p.1 ∈ e.target then _ else _) = _
          rw [ite_eq_left tp, b, zero_smul, add_zero, e.right_inv tp]
        · exact ite_eq_right tp
      · rintro ⟨x, hx, ex⟩
        exact absurd ⟨x, ball_subset_closedBall hx, ex⟩ nK

/-- A compact set on which `v` is a submersion has one motion that goes in every
direction. -/
theorem exists_move [T2Space Y] (A : Soft 𝒜) {F : Set Y} (hF : IsCompact F)
    (sub : ∀ y ∈ F, ∃ q u, 𝒜 q u ∧ q u = y ∧ ContDiffAt ℝ 1 (v ∘ q) u ∧
      Function.Surjective (fderiv ℝ (v ∘ q) u)) :
    ∃ T : Y × W → Y, ∀ q u, 𝒜 q u → q u ∈ F → ∃ D, Move v q u T D ∧
      ∀ c, c ≠ 0 → 0 < ⟪c, D c⟫ := by
  suffices ∃ T : Y × W → Y, ∀ q u, 𝒜 q u → ContDiffAt ℝ 1 (v ∘ q) u → ∃ D, Move v q u T D ∧
      (∀ c, 0 ≤ ⟪c, D c⟫) ∧ (q u ∈ F → ∀ c, c ≠ 0 → 0 < ⟪c, D c⟫) by
    obtain ⟨T, h⟩ := this
    refine ⟨T, fun q u hq hu ↦ ?_⟩
    obtain ⟨q', u', a, b, c, -⟩ := sub _ hu
    obtain ⟨D, h₁, -, h₃⟩ := h q u hq (A.smooth hq a b.symm c)
    exact ⟨D, h₁, h₃ hu⟩
  refine hF.induction_on (p := fun F ↦ ∃ T : Y × W → Y, ∀ q u, 𝒜 q u → ContDiffAt ℝ 1 (v ∘ q) u →
    ∃ D, Move v q u T D ∧ (∀ c, 0 ≤ ⟪c, D c⟫) ∧ (q u ∈ F → ∀ c, c ≠ 0 → 0 < ⟪c, D c⟫)) ?_ ?_ ?_ ?_
  · exact ⟨Prod.fst, fun q u _ _ ↦ ⟨0, Move.stay (Filter.Eventually.of_forall fun _ ↦ rfl),
      by simp, by simp⟩⟩
  · rintro S S' le ⟨T, h⟩
    refine ⟨T, fun q u a b ↦ ?_⟩
    obtain ⟨D, h₁, h₂, h₃⟩ := h q u a b
    exact ⟨D, h₁, h₂, fun k ↦ h₃ (le k)⟩
  · rintro S S' ⟨T, h⟩ ⟨T', h'⟩
    refine ⟨fun p ↦ T' (T p, p.2), fun q u a b ↦ ?_⟩
    obtain ⟨D, h₁, h₂, h₃⟩ := h q u a b
    obtain ⟨D', k₁, k₂, k₃⟩ := h' q u a b
    refine ⟨D + D', h₁.comp k₁, fun c ↦ ?_, fun k c hc ↦ ?_⟩
    · rw [add_apply, inner_add_right]
      exact add_nonneg (h₂ c) (k₂ c)
    · rw [add_apply, inner_add_right]
      rcases k with k | k
      · exact add_pos_of_pos_of_nonneg (h₃ k c hc) (k₂ c)
      · exact add_pos_of_nonneg_of_pos (h₂ c) (k₃ k c hc)
  · intro y hy
    obtain ⟨q, u, a, rfl, c, d⟩ := sub y hy
    obtain ⟨T, N, hN, h⟩ := basic_move A a c d
    exact ⟨N, mem_nhdsWithin_of_mem_nhds hN, T, h⟩

end Chiral.Carrier
