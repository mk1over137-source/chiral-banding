-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import Mathlib
public import ChiralBand.Law.Rules
public import ChiralBand.Law.LocalLaw

@[expose] public section

/-! The signature law across a wall, from local conditions on one side.

The local conditions on the open side `B` of a wall, and on the wall itself, are the
structure `Side`, defined in `Rules.lean`. The functions `z` and `w` may have common zeros in `B`
where `(z, w)` is a local coordinate.
`Side.cell` : the coordinate ball at such a common zero.
`Side.plain` : the law when there is no common zero. -/

set_option backward.isDefEq.respectTransparency false

set_option linter.unusedSectionVars false

noncomputable section

namespace Chiral.Carrier

open Module TopologicalSpace Topology TauCeti Metric

variable {M N E V P F : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [TopologicalSpace N] [T2Space N] [CompactSpace N] [TopologicalSpace P] [T2Space P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace E M] [ChartedSpace E N] [ChartedSpace F P]
  {π : C(N, M)} {κ : P × ℝ → M} {A B : Set M} {σ : Fin 3 → N → N}
  {𝒜 : (V → M) → V → Prop} {z w : C(N, ℂ)} {v : M → ℂ} {ω : ℂ}

/-- The points of the side where both functions vanish. -/
def twins (π : C(N, M)) (B : Set M) (z w : C(N, ℂ)) : Set M :=
  {x | x ∈ B ∧ ∃ y, π y = x ∧ z y = 0 ∧ w y = 0}

/-- The law without common zeros. -/
theorem Side.plain [CompactSpace P] (S : Side π κ B σ ω 𝒜 z w v) (hπ : IsLocalHomeomorph π)
    (o : HomologicalOrientation M E 4) (hn : finrank ℝ E = 4) (hF : finrank ℝ F + 1 = 4)
    (hV : finrank ℝ V = 4) (W : Wall κ A B) (a : Sheets π (A ∪ Set.range κ))
    (no : twins π B z w = ∅) :
    Chiral.Level.total (inter (raise hπ o) hn (show 2 + 2 = 4 from rfl)) =
      3 * Chiral.Level.total (inter o hn (show 2 + 2 = 4 from rfl)) := by
  obtain ⟨h, hh, onto, low, up, val⟩ := W.height
  obtain ⟨ρ, Q, flip⟩ := reflect (F := F) hF o W.emb hh onto
  obtain ⟨s, s₁, s₂, s₃, s₄⟩ := a
  have side {x : M} (hx : 0 ≤ h x) : x ∈ B ∨ ∃ p, κ (p, 0) = x := by
    rcases up x (by linarith) with c | ⟨⟨p, t⟩, rfl⟩
    · exact Or.inl c
    · rw [val] at hx
      rcases lt_trichotomy t 0 with c | rfl | c
      · have : max (-1) (min 1 t) < 0 := max_lt (by norm_num) (min_lt_of_right_lt c)
        exact absurd hx (not_le.2 this)
      · exact Or.inr ⟨p, rfl⟩
      · exact Or.inl (W.pos p t c)
  have edge {x : M} (hx : h x = 0) : ∃ p, κ (p, 0) = x := by
    obtain ⟨p, t, a, b, rfl⟩ := onto x ⟨show -1 < h x by rw [hx]; norm_num,
      show h x < 1 by rw [hx]; norm_num⟩
    rw [hh p t a b] at hx
    exact ⟨p, hx ▸ rfl⟩
  have H : Local π h ρ σ ω 𝒜 z w v := by
    refine ⟨S.soft, S.surj, S.turns, S.root, S.turn_z, S.turn_w, fun y hy ↦ ?_, S.quot,
      fun y hy hz ↦ ?_, fun y hy hz ↦ ?_⟩
    · by_contra c
      push Not at c
      rcases side hy with b | ⟨p, hp⟩
      · have : π y ∈ twins π B z w := ⟨b, y, rfl, c⟩
        rw [no] at this
        exact this
      · exact (S.wall y p hp c.1).1 c.2
    · refine S.reg y (side hy) hz fun hw ↦ ?_
      rcases side hy with b | ⟨p, hp⟩
      · have : π y ∈ twins π B z w := ⟨b, y, rfl, hz, hw⟩
        rw [no] at this
        exact this
      · exact (S.wall y p hp hz).1 hw
    · obtain ⟨p, hp⟩ := edge hy
      have same : ∀ᶠ x in 𝓝 (π y), turnover κ x = ρ x := by
        filter_upwards [W.emb.isOpen_range.mem_nhds ⟨_, hp⟩] with x ⟨q, hq⟩
        rw [← hq, flip, turnover_apply W.emb.injective]
      filter_upwards [(S.wall y p hp hz).2, eventually_eventually_nhds.2 same] with x ⟨b, c⟩ d
      exact ⟨b.congr S.soft d, by rw [← d.self_of_nhds, c]⟩
  exact H.law hπ ⟨fun r ↦ (s₁ r).mono low, fun r x hx ↦ s₂ r x (low x hx),
    fun r t x hx ↦ s₃ r t x (low x hx), fun y hy ↦ s₄ y (low _ hy)⟩ Q hn hV

/-- Four real coordinates. -/
abbrev Quad : Type := EuclideanSpace ℝ (Fin 4)

/-- A coordinate ball at a common zero. -/
structure Cell (π : C(N, M)) (𝒜 : (V → M) → V → Prop) (z w : C(N, ℂ)) (c : M) (G : Set M) where
  J : OpenPartialHomeomorph Quad M
  l : Quad → N
  L : (ℂ × ℂ) ≃L[ℝ] Quad
  R : ℝ
  pos : 0 < R
  sub : ball 0 R ⊆ J.source
  zero : J 0 = c
  into : ∀ x ∈ ball 0 R, J x ∈ G
  cont : ContinuousOn l (ball 0 R)
  foot : ∀ x ∈ ball 0 R, π (l x) = J x
  coord : ∀ x ∈ ball 0 R, (z (l x), w (l x)) = L.symm x
  fits : ∀ (g : Quad → Quad) (φ : M → M), ∀ x ∈ ball 0 R, g x ∈ ball 0 R → ContDiffAt ℝ 1 g x →
    (∀ᶠ t in 𝓝 x, φ (J t) = J (g t)) → Fits 𝒜 φ (J x)

theorem Side.cell (S : Side π κ B σ ω 𝒜 z w v) {y : N} (hy : π y ∈ B)
    (hz : z y = 0) (hw : w y = 0) {G : Set M} (hG : G ∈ 𝓝 (π y)) :
    Nonempty (Cell π 𝒜 z w (π y) G) := by
  obtain ⟨q, u, l, hq, rfl, hl, sm, bij⟩ := S.twin y hy hz hw
  let f : V → ℂ × ℂ := fun t ↦ (z (l t), w (l t))
  let L : (ℂ × ℂ) ≃L[ℝ] Quad := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let D : V ≃L[ℝ] ℂ × ℂ := ContinuousLinearEquiv.ofBijective (fderiv ℝ f u)
    (LinearMap.ker_eq_bot.2 bij.1) (LinearMap.range_eq_top.2 bij.2)
  have dg : ContDiffAt ℝ 1 (L ∘ f) u := L.contDiff.contDiffAt.comp u sm
  have hD : HasFDerivAt (L ∘ f) ((D.trans L : V ≃L[ℝ] Quad) : V →L[ℝ] Quad) u := by
    have a : HasFDerivAt f (D : V →L[ℝ] ℂ × ℂ) u := by
      have e : (D : V →L[ℝ] ℂ × ℂ) = fderiv ℝ f u := ContinuousLinearMap.ext fun x ↦ rfl
      rw [e]
      exact (sm.differentiableAt one_ne_zero).hasFDerivAt
    exact L.hasFDerivAt.comp u a
  let T := dg.toOpenPartialHomeomorph (L ∘ f) hD one_ne_zero
  have hu : u ∈ T.source := dg.mem_toOpenPartialHomeomorph_source hD one_ne_zero
  have Tf : ⇑T = L ∘ f := dg.toOpenPartialHomeomorph_coe hD one_ne_zero
  have T0 : T u = 0 := by
    rw [Tf]
    change L (z (l u), w (l u)) = 0
    rw [hz, hw]
    exact map_zero L
  have h0 : (0 : Quad) ∈ T.target := T0 ▸ T.map_source hu
  have back : T.symm 0 = u := by rw [← T0, T.left_inv hu]
  have dT : ContDiffAt ℝ 1 T.symm 0 := by
    have := dg.to_localInverse hD one_ne_zero
    have e : (L ∘ f) u = 0 := by rw [← Tf, T0]
    rw [e] at this
    exact this
  obtain ⟨e, eu, he⟩ := S.soft.emb hq
  have cT : Filter.Tendsto T.symm (𝓝 0) (𝓝 u) := by
    have := T.symm.continuousAt (x := 0) h0
    rwa [ContinuousAt, back] at this
  have qu : π (l u) = q u := (hl.self_of_nhds).2
  have good : ∀ᶠ x in 𝓝 (0 : Quad), x ∈ T.target ∧ T.symm x ∈ e.source ∧ q (T.symm x) ∈ G ∧
      (ContinuousAt l (T.symm x) ∧ π (l (T.symm x)) = q (T.symm x)) ∧
      ContDiffAt ℝ 1 T.symm x ∧ ContDiffAt ℝ 1 T (T.symm x) := by
    have n₁ : ∀ᶠ t in 𝓝 u, t ∈ e.source := e.open_source.mem_nhds eu
    have n₂ : ∀ᶠ t in 𝓝 u, q t ∈ G := (S.soft.cont hq).eventually_mem (qu ▸ hG)
    have n₃ : ∀ᶠ t in 𝓝 u, ContDiffAt ℝ 1 T t := by
      rw [Tf]
      exact dg.eventually (by simp)
    filter_upwards [T.open_target.mem_nhds h0, cT.eventually n₁, cT.eventually n₂,
      cT.eventually hl, dT.eventually (by simp), cT.eventually n₃] with x a b c d g h
    exact ⟨a, b, c, d, g, h⟩
  obtain ⟨R, pos, hR⟩ := Metric.eventually_nhds_iff_ball.1 good
  refine ⟨⟨T.symm.trans e, l ∘ T.symm, L, R, pos, fun x hx ↦ ?_, ?_, fun x hx ↦ ?_, fun x hx ↦ ?_,
    fun x hx ↦ ?_, fun x hx ↦ ?_, fun g φ x hx hg dg' ev ↦ ?_⟩⟩
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨(hR x hx).1, (hR x hx).2.1⟩
  · change e (T.symm 0) = _
    rw [back, (he u eu).1, qu]
  · obtain ⟨-, a, b, -⟩ := hR x hx
    change e (T.symm x) ∈ G
    rwa [(he _ a).1]
  · obtain ⟨a, b, c, d, h, k⟩ := hR x hx
    exact (d.1.comp h.continuousAt).continuousWithinAt
  · obtain ⟨a, b, c, d, h, k⟩ := hR x hx
    exact d.2.trans (he _ b).1.symm
  · obtain ⟨a, b, c, d, h, k⟩ := hR x hx
    have := T.right_inv a
    rw [Tf] at this
    have := congrArg L.symm this
    rwa [Function.comp_apply, L.symm_apply_apply] at this
  · obtain ⟨a, b, c, d, h, k⟩ := hR x hx
    obtain ⟨a', b', c', d', h', k'⟩ := hR _ hg
    refine ⟨q, T.symm x, q, T.symm (g x), T.symm ∘ g ∘ T, (he _ b).2, (he _ b).1.symm, (he _ b').2,
      ?_, ?_, ?_, ?_⟩
    · rw [ev.self_of_nhds]
      exact (he _ b').1.symm
    · refine ContDiffAt.comp (T.symm x) ?_ (ContDiffAt.comp (T.symm x) ?_ k)
      · rw [Function.comp_apply, T.right_inv a]
        exact h'
      · rwa [T.right_inv a]
    · simp only [Function.comp_apply, T.right_inv a]
    · have tx : Filter.Tendsto T (𝓝 (T.symm x)) (𝓝 x) := by
        have := T.continuousAt (T.map_target a)
        rwa [ContinuousAt, T.right_inv a] at this
      have gx : Filter.Tendsto (g ∘ T) (𝓝 (T.symm x)) (𝓝 (g x)) := dg'.continuousAt.tendsto.comp tx
      have n₁ : ∀ᶠ t in 𝓝 (g x), T.symm t ∈ e.source :=
        h'.continuousAt.eventually_mem (e.open_source.mem_nhds b')
      filter_upwards [T.open_source.mem_nhds (T.map_target a), e.open_source.mem_nhds b,
        tx.eventually ev, gx.eventually n₁] with t t₁ t₂ t₃ t₄
      change q (T.symm (g (T t))) = φ (q t)
      have : φ (e (T.symm (T t))) = e (T.symm (g (T t))) := t₃
      have t₄ : T.symm (g (T t)) ∈ e.source := t₄
      rw [T.left_inv t₁, (he _ t₂).1, (he _ t₄).1] at this
      exact this.symm

end Chiral.Carrier
