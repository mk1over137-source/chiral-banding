-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import Mathlib
public import ChiralBand.Law.WallLaw

@[expose] public section

/-! Coordinate balls around common zeros and their collars, used in
`HoleStep.lean`. -/

set_option backward.isDefEq.respectTransparency false

set_option linter.unusedSectionVars false

noncomputable section

namespace Chiral.Carrier

open Module TopologicalSpace Topology TauCeti Metric

section Maps

theorem logistic {a : ℝ} (ha : a ≠ 0) (b : ℝ) : IsOpenEmbedding fun t ↦ a * Real.sigmoid t + b := by
  have h : IsOpenEmbedding Real.sigmoid := by
    have o : (Set.range Real.sigmoid).OrdConnected := by rw [Real.range_sigmoid]; exact Set.ordConnected_Ioo
    exact ⟨Real.sigmoid_strictMono.isEmbedding_of_ordConnected o, by rw [Real.range_sigmoid]; exact isOpen_Ioo⟩
  exact ((Homeomorph.mulLeft₀ a ha).trans (Homeomorph.addRight b)).isOpenEmbedding.comp h

/-- The unit sphere of `Quad`. -/
abbrev Ball3 : Type := sphere (0 : Quad) 1

/-- Polar coordinates of a punctured ball. -/
def swell (R : ℝ) (q : Ball3 × ℝ) : Quad := (R * Real.sigmoid q.2) • (q.1 : Quad)

theorem swell_open {R : ℝ} (hR : 0 < R) : IsOpenEmbedding (swell R) := by
  let k (t : ℝ) : Set.Ioi (0 : ℝ) := ⟨R * Real.sigmoid t, mul_pos hR (Real.sigmoid_pos t)⟩
  have hk : IsOpenEmbedding k := by
    refine IsOpenEmbedding.of_comp k (isOpen_Ioi.isOpenEmbedding_subtypeVal) ?_
    have := logistic hR.ne' 0
    simp only [add_zero] at this
    exact this
  have o : IsOpenEmbedding (Subtype.val : ({0}ᶜ : Set Quad) → Quad) :=
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal
  exact (o.comp (homeomorphUnitSphereProd Quad).symm.isOpenEmbedding).comp
    (IsOpenEmbedding.id.prodMap hk)

theorem swell_norm {R : ℝ} (hR : 0 < R) (q : Ball3 × ℝ) : ‖swell R q‖ = R * Real.sigmoid q.2 := by
  rw [swell, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg]
  exact (mul_pos hR (Real.sigmoid_pos _)).le

/-- The reflection of a punctured ball. -/
def bounce (R : ℝ) (x : Quad) : Quad := ((R - ‖x‖) / ‖x‖) • x

theorem bounce_swell {R : ℝ} (hR : 0 < R) (q : Ball3 × ℝ) :
    bounce R (swell R q) = swell R (flop Ball3 q) := by
  have p := Real.sigmoid_pos q.2
  rw [bounce, swell_norm hR, swell, swell, smul_smul]
  congr 1
  change _ = R * Real.sigmoid (-q.2)
  rw [Real.sigmoid_neg]
  field_simp

theorem bounce_smooth (R : ℝ) {x : Quad} (hx : x ≠ 0) : ContDiffAt ℝ 1 (bounce R) x := by
  have n := contDiffAt_norm ℝ (n := 1) hx
  exact ((contDiffAt_const.sub n).div n (norm_ne_zero_iff.2 hx)).smul contDiffAt_id

end Maps

variable {M N E V P F : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [TopologicalSpace N] [T2Space N] [CompactSpace N] [TopologicalSpace P] [T2Space P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace E M] [ChartedSpace E N] [ChartedSpace F P]
  {π : C(N, M)} {κ : P × ℝ → M} {A B : Set M} {σ : Fin 3 → N → N}
  {𝒜 : (V → M) → V → Prop} {z w : C(N, ℂ)} {v : M → ℂ} {ω : ℂ}

theorem Sheets.mono {U U' : Set M} (a : Sheets π U) (h : U' ⊆ U) : Sheets π U' := by
  obtain ⟨s, s₁, s₂, s₃, s₄⟩ := a
  exact ⟨s, fun r ↦ (s₁ r).mono h, fun r x hx ↦ s₂ r x (h hx), fun r t x hx ↦ s₃ r t x (h hx),
    fun y hy ↦ s₄ y (h hy)⟩

theorem Sheets.union {U U' : Set M} (a : Sheets π U) (a' : Sheets π U') (hU : IsOpen U)
    (hU' : IsOpen U') (d : Disjoint U U') : Sheets π (U ∪ U') := by
  classical
  obtain ⟨s, s₁, s₂, s₃, s₄⟩ := a
  obtain ⟨t, t₁, t₂, t₃, t₄⟩ := a'
  let f (r : Fin 3) (x : M) : N := if x ∈ U then s r x else t r x
  have l {x : M} (hx : x ∈ U) (r) : f r x = s r x := ite_eq_left hx
  have l' {x : M} (hx : x ∈ U') (r) : f r x = t r x :=
    ite_eq_right fun h ↦ Set.disjoint_left.1 d h hx
  refine ⟨f, fun r x hx ↦ ContinuousAt.continuousWithinAt ?_, fun r x hx ↦ ?_, fun r r' x hx e ↦ ?_,
    fun y hy ↦ ?_⟩
  · rcases hx with hx | hx
    · refine ((s₁ r).continuousAt (hU.mem_nhds hx)).congr ?_
      filter_upwards [hU.mem_nhds hx] with y hy using (l hy r).symm
    · refine ((t₁ r).continuousAt (hU'.mem_nhds hx)).congr ?_
      filter_upwards [hU'.mem_nhds hx] with y hy using (l' hy r).symm
  · rcases hx with hx | hx
    · rw [l hx, s₂ r x hx]
    · rw [l' hx, t₂ r x hx]
  · rcases hx with hx | hx
    · rw [l hx, l hx] at e
      exact s₃ _ _ x hx e
    · rw [l' hx, l' hx] at e
      exact t₃ _ _ x hx e
  · rcases hy with hy | hy
    · obtain ⟨r, hr⟩ := s₄ y hy
      exact ⟨r, by rw [l hy, hr]⟩
    · obtain ⟨r, hr⟩ := t₄ y hy
      exact ⟨r, by rw [l' hy, hr]⟩

namespace Cell

variable {c : M} {G : Set M} (C : Cell π 𝒜 z w c G)

/-- The coordinate ball in `M`. -/
def disc : Set M := C.J '' ball 0 C.R

theorem disc_open : IsOpen C.disc := C.J.isOpen_image_of_subset_source isOpen_ball C.sub

theorem disc_sub : C.disc ⊆ G := by
  rintro _ ⟨x, hx, rfl⟩
  exact C.into x hx

theorem inj {x y : Quad} (hx : x ∈ ball 0 C.R) (hy : y ∈ ball 0 C.R) (e : C.J x = C.J y) : x = y :=
  C.J.injOn (C.sub hx) (C.sub hy) e

theorem sheets (T : Turns π σ) : Sheets π C.disc := by
  refine ⟨fun r x ↦ σ r (C.l (C.J.symm x)), fun r ↦ ?_, fun r x hx ↦ ?_, fun r t x hx e ↦ T.one _ _ _ e,
    fun y hy ↦ ?_⟩
  · refine (T.cont r).comp_continuousOn (C.cont.comp (C.J.symm.continuousOn.mono ?_) ?_)
    · rintro _ ⟨x, hx, rfl⟩
      exact C.J.map_source (C.sub hx)
    · rintro _ ⟨x, hx, rfl⟩
      rwa [C.J.left_inv (C.sub hx)]
  · obtain ⟨x, hx, rfl⟩ := hx
    rw [T.foot, C.J.left_inv (C.sub hx), C.foot x hx]
  · obtain ⟨x, hx, e⟩ := hy
    obtain ⟨j, hj⟩ := T.all (C.l x) y (by rw [C.foot x hx, e])
    refine ⟨j, ?_⟩
    change σ j (C.l (C.J.symm (π y))) = y
    rw [← e, C.J.left_inv (C.sub hx), hj]

/-- The functions over the points of the ball. -/
theorem above (T : Turns π σ) (hz : ∀ j y, z (σ j y) = ω ^ (j : ℕ) * z y)
    (hw : ∀ j y, w (σ j y) = ω ^ (j : ℕ) * w y) {x : Quad} (hx : x ∈ ball 0 C.R) {y : N}
    (hy : π y = C.J x) : ∃ j : ℕ, z y = ω ^ j * (C.L.symm x).1 ∧ w y = ω ^ j * (C.L.symm x).2 := by
  obtain ⟨j, rfl⟩ := T.all (C.l x) y (by rw [C.foot x hx, hy])
  exact ⟨j, by rw [hz, ← C.coord x hx], by rw [hw, ← C.coord x hx]⟩

theorem only (T : Turns π σ) (h0 : ω ≠ 0) (hz : ∀ j y, z (σ j y) = ω ^ (j : ℕ) * z y)
    (hw : ∀ j y, w (σ j y) = ω ^ (j : ℕ) * w y) {x : Quad} (hx : x ∈ ball 0 C.R) {y : N}
    (hy : π y = C.J x) (a : z y = 0) (b : w y = 0) : x = 0 := by
  obtain ⟨j, h, k⟩ := C.above T hz hw hx hy
  have p := pow_ne_zero j h0
  have : C.L.symm x = 0 := Prod.ext
    ((mul_eq_zero.1 (h.symm.trans a)).resolve_left p) ((mul_eq_zero.1 (k.symm.trans b)).resolve_left p)
  exact (map_eq_zero_iff _ C.L.symm.injective).1 this

/-- The collar of the sphere of half the radius. -/
def rim (q : Ball3 × ℝ) : M := C.J (swell C.R q)

theorem swell_mem (q : Ball3 × ℝ) : swell C.R q ∈ ball 0 C.R := by
  rw [mem_ball_zero_iff, swell_norm C.pos]
  exact mul_lt_of_lt_one_right C.pos (Real.sigmoid_lt_one _)

theorem rim_open : IsOpenEmbedding C.rim := by
  let S : Set Quad := ball 0 C.R
  have a : IsOpenEmbedding (S.domRestrict C.J) := by
    refine .of_continuous_injective_isOpenMap ((C.J.continuousOn.mono C.sub).domRestrict) ?_ ?_
    · exact fun x y e ↦ Subtype.ext (C.inj x.2 y.2 e)
    · intro U hU
      have h := (isOpen_ball (x := (0 : Quad)) (ε := C.R)).isOpenMap_subtypeVal U hU
      rw [Set.domRestrict_eq, Set.image_comp]
      exact C.J.isOpen_image_of_subset_source h fun _ ⟨x, _, e⟩ ↦ C.sub (e ▸ x.2)
  have b : IsOpenEmbedding fun q ↦ (⟨swell C.R q, C.swell_mem q⟩ : S) :=
    .of_comp _ isOpen_ball.isOpenEmbedding_subtypeVal (swell_open C.pos)
  exact a.comp b

theorem rim_mem (q : Ball3 × ℝ) : C.rim q ∈ C.disc := ⟨_, C.swell_mem q, rfl⟩

/-- The open ball of half the radius. -/
def core : Set M := C.J '' ball 0 (C.R / 2)

/-- The closed ball of half the radius. -/
def lump : Set M := C.J '' closedBall 0 (C.R / 2)

theorem half_sub : closedBall (0 : Quad) (C.R / 2) ⊆ ball 0 C.R :=
  closedBall_subset_ball (half_lt_self C.pos)

theorem lump_closed : IsClosed C.lump :=
  ((isCompact_closedBall _ _).image_of_continuousOn
    (C.J.continuousOn.mono (C.half_sub.trans C.sub))).isClosed

theorem core_open : IsOpen C.core :=
  C.J.isOpen_image_of_subset_source isOpen_ball
    ((ball_subset_closedBall.trans C.half_sub).trans C.sub)

theorem lump_sub : C.lump ⊆ C.disc := Set.image_mono C.half_sub

theorem core_sub : C.core ⊆ C.lump := Set.image_mono ball_subset_closedBall

theorem rim_core {q : Ball3 × ℝ} (h : q.2 < 0) : C.rim q ∈ C.core := by
  refine ⟨_, ?_, rfl⟩
  rw [mem_ball_zero_iff, swell_norm C.pos]
  have := Real.sigmoid_strictMono h
  rw [Real.sigmoid_zero] at this
  have := mul_lt_mul_of_pos_left this C.pos
  linarith

theorem rim_lump {q : Ball3 × ℝ} (h : 0 < q.2) : C.rim q ∉ C.lump := by
  rintro ⟨x, hx, e⟩
  have := C.inj (C.half_sub hx) (C.swell_mem q) e
  subst this
  rw [mem_closedBall_zero_iff, swell_norm C.pos] at hx
  have := Real.sigmoid_strictMono h
  rw [Real.sigmoid_zero] at this
  have := mul_lt_mul_of_pos_left this C.pos
  linarith

theorem rim_zero {x : M} (h : x ∈ C.lump) (k : x ∉ C.core) : ∃ p, C.rim (p, 0) = x := by
  obtain ⟨y, hy, rfl⟩ := h
  have e : ‖y‖ = C.R / 2 := by
    refine le_antisymm (mem_closedBall_zero_iff.1 hy) (not_lt.1 fun c ↦ k ⟨y, ?_, rfl⟩)
    exact mem_ball_zero_iff.2 c
  have p := half_pos C.pos
  refine ⟨⟨(C.R / 2)⁻¹ • y, ?_⟩, ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, e, norm_inv, Real.norm_of_nonneg p.le,
      inv_mul_cancel₀ p.ne']
  · rw [rim, swell]
    congr 1
    simp only [Real.sigmoid_zero, smul_smul]
    rw [← div_eq_mul_inv C.R 2, mul_inv_cancel₀ p.ne', one_smul]

end Cell

end Chiral.Carrier
