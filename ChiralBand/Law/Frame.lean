-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Law.Moves

@[expose] public section

/-! A tube around the zero set of a submersion.

`tube` : if `v` is a submersion of class `C¹` in charts along its compact zero
set `F`, there is an open embedding `F × W → Y` that is the inclusion on
`F × {0}` and along which `v` points to the same side as the second factor.
`surface` : the zero set is a manifold. -/

set_option linter.unusedSectionVars false

noncomputable section

namespace Chiral.Carrier

open Topology Metric RealInnerProductSpace

section Slice

variable {A B C S : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  [TopologicalSpace S]

/-- A level set of the second coordinate of a chart has the first coordinate as chart. -/
theorem slice (Θ : OpenPartialHomeomorph A (B × C)) {j : S → A} (hj : IsEmbedding j) {c : C}
    (hS : ∀ a ∈ Θ.source, (a ∈ Set.range j ↔ (Θ a).2 = c)) (a₀ : S) :
    ∃ e : OpenPartialHomeomorph S B, e.source = j ⁻¹' Θ.source ∧ ∀ a, e a = (Θ (j a)).1 := by
  classical
  let inv (b : B) : S := if h : Θ.symm (b, c) ∈ Set.range j then h.choose else a₀
  have key {b : B} (hb : (b, c) ∈ Θ.target) : j (inv b) = Θ.symm (b, c) := by
    have h : Θ.symm (b, c) ∈ Set.range j :=
      (hS _ (Θ.map_target hb)).2 (by rw [Θ.right_inv hb])
    change j (if h : Θ.symm (b, c) ∈ Set.range j then h.choose else a₀) = _
    rw [dite_eq_left h]
    exact h.choose_spec
  have pair {a : S} (ha : j a ∈ Θ.source) : ((Θ (j a)).1, c) = Θ (j a) :=
    Prod.ext rfl ((hS _ ha).1 ⟨a, rfl⟩).symm
  refine ⟨
    { toFun a := (Θ (j a)).1
      invFun := inv
      source := j ⁻¹' Θ.source
      target := {b | (b, c) ∈ Θ.target}
      map_source' a ha := by
        change ((Θ (j a)).1, c) ∈ Θ.target
        rw [pair ha]
        exact Θ.map_source ha
      map_target' b hb := by
        change j (inv b) ∈ Θ.source
        rw [key hb]
        exact Θ.map_target hb
      left_inv' a ha := by
        apply hj.injective
        have : ((Θ (j a)).1, c) ∈ Θ.target := by
          rw [pair ha]
          exact Θ.map_source ha
        rw [key this, pair ha, Θ.left_inv ha]
      right_inv' b hb := by
        rw [key hb, Θ.right_inv hb]
      open_source := Θ.open_source.preimage hj.continuous
      open_target := Θ.open_target.preimage (by fun_prop)
      continuousOn_toFun := continuous_fst.comp_continuousOn
        (Θ.continuousOn.comp hj.continuous.continuousOn fun _ h ↦ h)
      continuousOn_invFun := by
        rw [hj.isInducing.continuousOn_iff]
        refine (Θ.symm.continuousOn.comp (f := fun b : B ↦ (b, c)) (by fun_prop)
          fun _ h ↦ h).congr fun b hb ↦ ?_
        exact key hb }, rfl, fun _ ↦ rfl⟩

end Slice

variable {V W Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [TopologicalSpace Y]
  {𝒜 : (V → Y) → V → Prop} {v : Y → W} {O : Set Y}

/-- The zero set of a function in an open set. -/
abbrev Zeros (O : Set Y) (v : Y → W) : Type := {y : Y // y ∈ O ∧ v y = 0}

/-- A motion in every direction is a local chart on the product of the zero set
and `W`. -/
theorem Move.local (A : Soft 𝒜) (hO : IsOpen O) {q : V → Y} {u : V} (h : 𝒜 q u)
    (c : ContDiffAt ℝ 1 (v ∘ q) u) {T : Y × W → Y} {D : W →L[ℝ] W} (m : Move v q u T D)
    (pos : ∀ c, c ≠ 0 → 0 < ⟪c, D c⟫) (s : Zeros O v) (e : (s : Y) = q u) :
    ∃ e : OpenPartialHomeomorph (Zeros O v × W) Y, (s, 0) ∈ e.source ∧
      ∀ p ∈ e.source, e p = T (p.1, p.2) := by
  classical
  obtain ⟨G, G₁, G₂, G₃, G₄⟩ := m
  obtain ⟨e₀, eu, he⟩ := A.emb h
  have Gu : G (u, 0) = u := G₂.self_of_nhds
  have dG := (G₁.differentiableAt one_ne_zero).hasFDerivAt
  have dv := (c.differentiableAt one_ne_zero).hasFDerivAt
  have one (x : V) : fderiv ℝ G (u, 0) (x, 0) = x := by
    have a : HasFDerivAt (fun x : V ↦ G (x, 0))
        ((fderiv ℝ G (u, 0)).comp ((ContinuousLinearMap.id ℝ V).prod 0)) u :=
      dG.comp u ((hasFDerivAt_id u).prodMk (hasFDerivAt_const (0 : W) u))
    have b : HasFDerivAt (fun x : V ↦ G (x, 0)) (ContinuousLinearMap.id ℝ V) u :=
      (hasFDerivAt_id u).congr_of_eventuallyEq G₂
    have := DFunLike.congr_fun (a.unique b) x
    simpa using this
  let Ψ (p : V × W) : V × W := (G p, (v ∘ q) p.1)
  let L : V × W →L[ℝ] V × W :=
    (fderiv ℝ G (u, 0)).prod ((fderiv ℝ (v ∘ q) u).comp (ContinuousLinearMap.fst ℝ V W))
  have Ψ₁ : ContDiffAt ℝ 1 Ψ (u, 0) :=
    G₁.prodMk (ContDiffAt.comp (u, (0 : W)) (g := v ∘ q) c contDiffAt_fst)
  have Ψ₂ : HasFDerivAt Ψ L (u, 0) :=
    dG.prodMk (HasFDerivAt.comp (u, (0 : W)) (g := v ∘ q) dv hasFDerivAt_fst)
  have inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, d⟩ hx
    have a : fderiv ℝ G (u, 0) (x, d) = 0 := congrArg Prod.fst hx
    have b : fderiv ℝ (v ∘ q) u x = 0 := congrArg Prod.snd hx
    have k : fderiv ℝ G (u, 0) (x, d) = x + fderiv ℝ G (u, 0) (0, d) := by
      rw [← one x, ← map_add]
      simp [one]
    rw [a] at k
    have l := congrArg (fderiv ℝ (v ∘ q) u) k
    rw [map_zero, map_add, b, G₄, zero_add] at l
    have hd : d = 0 := by
      by_contra hd
      have := pos d hd
      rw [← l, inner_zero_right] at this
      exact lt_irrefl _ this
    subst hd
    rw [one] at a
    rw [a]
    rfl
  let L' : (V × W) ≃L[ℝ] (V × W) :=
    (LinearEquiv.ofInjectiveEndo L.toLinearMap inj).toContinuousLinearEquiv
  have Ψ₃ : HasFDerivAt Ψ (L' : V × W →L[ℝ] V × W) (u, 0) := by
    have : (L' : V × W →L[ℝ] V × W) = L := ContinuousLinearMap.ext fun _ ↦ rfl
    rw [this]
    exact Ψ₂
  let P := Ψ₁.toOpenPartialHomeomorph Ψ Ψ₃ one_ne_zero
  have hP : (u, (0 : W)) ∈ P.source := Ψ₁.mem_toOpenPartialHomeomorph_source Ψ₃ one_ne_zero
  let Θ₀ : OpenPartialHomeomorph (Y × W) (Y × W) :=
    ((e₀.symm.prod (OpenPartialHomeomorph.refl W)).trans P).trans
      (e₀.prod (OpenPartialHomeomorph.refl W))
  let Good (p : Y × W) : Prop := p.1 ∈ O ∧ Θ₀ p = (T p, v p.1)
  have su : e₀ u = s := by rw [(he u eu).1, e]
  have good : ∀ᶠ p in 𝓝 ((s : Y), (0 : W)), Good p := by
    have t : Filter.Tendsto (fun p : Y × W ↦ (e₀.symm p.1, p.2)) (𝓝 ((s : Y), (0 : W)))
        (𝓝 (u, 0)) := by
      have a : ContinuousAt e₀.symm (s : Y) :=
        e₀.continuousAt_symm (su ▸ e₀.map_source eu)
      have b : ContinuousAt (fun p : Y × W ↦ (e₀.symm p.1, p.2)) ((s : Y), (0 : W)) :=
        (ContinuousAt.comp (x := ((s : Y), (0 : W))) a continuousAt_fst).prodMk continuousAt_snd
      rw [ContinuousAt] at b
      have : e₀.symm (s : Y) = u := by rw [← su, e₀.left_inv eu]
      simpa only [this] using b
    have a₁ : ∀ᶠ p in 𝓝 ((s : Y), (0 : W)), p.1 ∈ e₀.target ∧ p.1 ∈ O :=
      ((e₀.open_target.inter hO).preimage continuous_fst).mem_nhds
        ⟨su ▸ e₀.map_source eu, s.2.1⟩
    have a₂ : ∀ᶠ p in 𝓝 (u, (0 : W)), G p ∈ e₀.source :=
      G₁.continuousAt.eventually_mem (e₀.open_source.mem_nhds (Gu.symm ▸ eu))
    filter_upwards [a₁, t.eventually a₂, t.eventually G₃] with p b₁ b₂ b₃
    refine ⟨b₁.2, ?_⟩
    have b₄ : q (e₀.symm p.1) = p.1 := by
      rw [← (he _ (e₀.map_target b₁.1)).1, e₀.right_inv b₁.1]
    change (e₀ (G (e₀.symm p.1, p.2)), v (q (e₀.symm p.1))) = _
    rw [(he _ b₂).1, b₃, b₄]
  have mem : ((s : Y), (0 : W)) ∈ Θ₀.source := by
    have a : e₀.symm (s : Y) = u := by rw [← su, e₀.left_inv eu]
    have b : P (u, 0) = (u, v (q u)) := by
      change (G (u, 0), v (q u)) = _
      rw [Gu]
    simp only [Θ₀, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.prod_source,
      OpenPartialHomeomorph.refl_source, OpenPartialHomeomorph.symm_source, Set.mem_inter_iff,
      Set.mem_prod, Set.mem_univ, and_true, Set.mem_preimage, OpenPartialHomeomorph.coe_trans,
      Function.comp_apply, OpenPartialHomeomorph.prod_apply, OpenPartialHomeomorph.refl_apply]
    rw [a, id, b]
    exact ⟨⟨su ▸ e₀.map_source eu, hP⟩, eu⟩
  let Θ := Θ₀.restr {p | Good p}
  have src : Θ.source = Θ₀.source ∩ interior {p | Good p} := rfl
  have sub {p} (hp : p ∈ Θ.source) : Good p := by
    have h : p ∈ Θ₀.source ∩ interior {p | Good p} := src ▸ hp
    exact interior_subset (s := {p | Good p}) h.2
  let j : Zeros O v × W → Y × W := Prod.map Subtype.val id
  have hj : IsEmbedding j := IsEmbedding.subtypeVal.prodMap IsEmbedding.id
  obtain ⟨f, f₁, f₂⟩ := slice Θ hj (c := (0 : W)) (fun p hp ↦ by
    have g : Good p := sub hp
    have k : (Θ p).2 = v p.1 := congrArg Prod.snd g.2
    rw [k]
    constructor
    · rintro ⟨a, rfl⟩
      exact a.1.2.2
    · intro z
      exact ⟨(⟨p.1, g.1, z⟩, p.2), rfl⟩) (s, 0)
  refine ⟨f, ?_, fun p hp ↦ ?_⟩
  · rw [f₁]
    exact ⟨mem, mem_interior_iff_mem_nhds.2 good⟩
  · rw [f₂]
    exact congrArg Prod.fst (sub (by rwa [f₁] at hp : j p ∈ Θ.source)).2

/-- The value of `v` along a motion in every direction points to the same side. -/
theorem Move.side (A : Soft 𝒜) {q : V → Y} {u : V} (h : 𝒜 q u)
    (c : ContDiffAt ℝ 1 (v ∘ q) u) {T : Y × W → Y} {D : W →L[ℝ] W} (m : Move v q u T D)
    (pos : ∀ c, c ≠ 0 → 0 < ⟪c, D c⟫) :
    ∀ᶠ p in 𝓝 (q u, (0 : W)), v p.1 = 0 → p.2 ≠ 0 → 0 < ⟪p.2, v (T p)⟫ := by
  obtain ⟨G, G₁, G₂, G₃, G₄⟩ := m
  obtain ⟨e₀, eu, he⟩ := A.emb h
  have Gu : G (u, 0) = u := G₂.self_of_nhds
  obtain ⟨b, hb, low⟩ : ∃ b : ℝ, 0 < b ∧ ∀ c, b * ‖c‖ ^ 2 ≤ ⟪c, D c⟫ := by
    by_cases tr : Subsingleton W
    · exact ⟨1, one_pos, fun c ↦ by simp [Subsingleton.elim c 0]⟩
    · rw [not_subsingleton_iff_nontrivial] at tr
      obtain ⟨x, hx, min⟩ := (isCompact_sphere (0 : W) 1).exists_isMinOn
        (NormedSpace.sphere_nonempty.2 zero_le_one)
        (f := fun c ↦ ⟪c, D c⟫) (by fun_prop)
      have nx : ‖x‖ = 1 := by simpa using hx
      refine ⟨⟪x, D x⟫, pos x (fun k ↦ by simp [k] at nx), fun c ↦ ?_⟩
      by_cases hc : c = 0
      · simp [hc]
      · have nc := norm_pos_iff.2 hc
        have := isMinOn_iff.1 min (‖c‖⁻¹ • c) (by simp [norm_smul, nc.ne'])
        rw [map_smul, real_inner_smul_left, real_inner_smul_right] at this
        have : ⟪x, D x⟫ * ‖c‖ ^ 2 ≤ ‖c‖⁻¹ * (‖c‖⁻¹ * ⟪c, D c⟫) * ‖c‖ ^ 2 := by gcongr
        have k : ‖c‖⁻¹ * (‖c‖⁻¹ * ⟪c, D c⟫) * ‖c‖ ^ 2 = ⟪c, D c⟫ := by field_simp
        rwa [k] at this
  let f : V × W → W := (v ∘ q) ∘ G
  have f₁ : ContDiffAt ℝ 1 f (u, 0) :=
    ContDiffAt.comp (u, (0 : W)) (g := v ∘ q) (by rw [Gu]; exact c) G₁
  have f₂ (d : W) : fderiv ℝ f (u, 0) (0, d) = D d := by
    have : fderiv ℝ f (u, 0) = (fderiv ℝ (v ∘ q) u).comp (fderiv ℝ G (u, 0)) := by
      have a := (c.differentiableAt one_ne_zero).hasFDerivAt
      rw [← Gu] at a
      have := a.comp (u, (0 : W)) (G₁.differentiableAt one_ne_zero).hasFDerivAt
      rw [Gu] at this
      exact this.fderiv
    rw [this]
    exact G₄ d
  have st := f₁.hasStrictFDerivAt_fderiv one_ne_zero
  have near := (hasStrictFDerivAt_iff_isLittleO.1 st).def (half_pos hb)
  have t : Filter.Tendsto (fun p : Y × W ↦ ((e₀.symm p.1, p.2), (e₀.symm p.1, (0 : W))))
      (𝓝 (q u, (0 : W))) (𝓝 ((u, 0), (u, 0))) := by
    have a : ContinuousAt e₀.symm (q u) :=
      e₀.continuousAt_symm ((he u eu).1 ▸ e₀.map_source eu)
    have a' : ContinuousAt (fun p : Y × W ↦ e₀.symm p.1) (q u, (0 : W)) :=
      ContinuousAt.comp (x := (q u, (0 : W))) a continuousAt_fst
    have b := (a'.prodMk continuousAt_snd).prodMk (a'.prodMk
      (continuousAt_const (y := (0 : W))))
    rw [ContinuousAt] at b
    have : e₀.symm (q u) = u := by rw [← (he u eu).1, e₀.left_inv eu]
    simpa only [this] using b
  have t₁ : Filter.Tendsto (fun p : Y × W ↦ (e₀.symm p.1, p.2)) (𝓝 (q u, (0 : W))) (𝓝 (u, 0)) :=
    (continuous_fst.tendsto _).comp t
  have t₂ : Filter.Tendsto (fun p : Y × W ↦ e₀.symm p.1) (𝓝 (q u, (0 : W))) (𝓝 u) :=
    (continuous_fst.tendsto (u, (0 : W))).comp t₁
  have a₁ : ∀ᶠ p in 𝓝 (q u, (0 : W)), p.1 ∈ e₀.target :=
    (e₀.open_target.preimage continuous_fst).mem_nhds ((he u eu).1 ▸ e₀.map_source eu)
  filter_upwards [a₁, t.eventually near, t₁.eventually G₃, t₂.eventually G₂] with p b₁ b₂ b₃ b₄ z ne
  have b₅ : q (e₀.symm p.1) = p.1 := by
    rw [← (he _ (e₀.map_target b₁)).1, e₀.right_inv b₁]
  have b₆ : f (e₀.symm p.1, p.2) = v (T p) := by
    change v (q (G (e₀.symm p.1, p.2))) = _
    rw [b₃, b₅]
  have b₇ : f (e₀.symm p.1, 0) = 0 := by
    change v (q (G (e₀.symm p.1, 0))) = _
    rw [b₄, b₅, z]
  have b₈ : ((e₀.symm p.1, p.2) : V × W) - (e₀.symm p.1, 0) = (0, p.2) := by simp
  simp only [b₆, b₇, b₈, f₂, sub_zero, Prod.norm_mk, norm_zero] at b₂
  rw [max_eq_right (norm_nonneg _)] at b₂
  have c₁ := (abs_le.1 (abs_real_inner_le_norm p.2 (v (T p) - D p.2))).1
  have c₂ : ⟪p.2, v (T p)⟫ = ⟪p.2, v (T p) - D p.2⟫ + ⟪p.2, D p.2⟫ := by
    rw [inner_sub_right]
    ring
  have c₃ := low p.2
  have np := norm_pos_iff.2 ne
  rw [c₂]
  nlinarith [mul_le_mul_of_nonneg_left b₂ np.le, mul_pos hb (pow_pos np 2)]

/-- **Tube lemma.** A compact zero set along which `v` is a submersion in charts
has a tube. -/
theorem tube [T2Space Y] (A : Soft 𝒜) (hO : IsOpen O) (hF : IsCompact {y | y ∈ O ∧ v y = 0})
    (sub : ∀ y ∈ O, v y = 0 → ∃ q u, 𝒜 q u ∧ q u = y ∧ ContDiffAt ℝ 1 (v ∘ q) u ∧
      Function.Surjective (fderiv ℝ (v ∘ q) u)) {𝒬 : Y → Y → Prop}
    (hQ : ∀ y ∈ O, v y = 0 → ∀ᶠ p in 𝓝 (y, y), 𝒬 p.1 p.2) :
    ∃ τ : Zeros O v × W → Y, IsOpenEmbedding τ ∧ (∀ s, τ (s, 0) = s) ∧
      (∀ (s : Zeros O v) c, 𝒬 s (τ (s, c))) ∧ ∀ (s : Zeros O v) c, c ≠ 0 → 0 < ⟪c, v (τ (s, c))⟫ := by
  have cF : CompactSpace (Zeros O v) := isCompact_iff_compactSpace.1 hF
  obtain ⟨T, hT⟩ := exists_move (v := v) A hF fun y hy ↦ sub y hy.1 hy.2
  let τ (p : Zeros O v × W) : Y := T (p.1, p.2)
  have start (s : Zeros O v) : τ (s, 0) = s := by
    obtain ⟨q, u, a, b, -⟩ := sub s s.2.1 s.2.2
    obtain ⟨D, ⟨G, G₁, G₂, G₃, -⟩, -⟩ := hT q u a (b ▸ s.2)
    have := G₃.self_of_nhds
    rw [G₂.self_of_nhds] at this
    change T (s, 0) = _
    rw [← b]
    exact this.symm
  have loc (s : Zeros O v) : ∃ e : OpenPartialHomeomorph (Zeros O v × W) Y, (s, 0) ∈ e.source ∧
      ∀ p ∈ e.source, e p = τ p := by
    obtain ⟨q, u, a, b, c, -⟩ := sub s s.2.1 s.2.2
    obtain ⟨D, m, pos⟩ := hT q u a (b ▸ s.2)
    exact m.local A hO a c pos s b.symm
  have side (s : Zeros O v) : ∀ᶠ p in 𝓝 (s, (0 : W)), p.2 ≠ 0 → 0 < ⟪p.2, v (τ p)⟫ := by
    obtain ⟨q, u, a, b, c, -⟩ := sub s s.2.1 s.2.2
    obtain ⟨D, m, pos⟩ := hT q u a (b ▸ s.2)
    have := m.side A a c pos
    rw [b] at this
    have t : Filter.Tendsto (fun p : Zeros O v × W ↦ ((p.1 : Y), p.2)) (𝓝 (s, 0))
        (𝓝 ((s : Y), 0)) := Continuous.tendsto (by fun_prop) (s, (0 : W))
    filter_upwards [t.eventually this] with p hp using hp p.1.2.2
  have near (s : Zeros O v) : ∀ᶠ p in 𝓝 (s, (0 : W)), 𝒬 p.1 (τ p) := by
    obtain ⟨e, he, k⟩ := loc s
    have a : ContinuousAt τ (s, 0) := (e.continuousAt he).congr
      (Filter.eventually_of_mem (e.open_source.mem_nhds he) k)
    have b : ContinuousAt (fun p : Zeros O v × W ↦ ((p.1 : Y), τ p)) (s, 0) :=
      ContinuousAt.prodMk (by fun_prop) a
    rw [ContinuousAt, start] at b
    exact b.eventually (hQ s s.2.1 s.2.2)
  have injOn : ∃ t ∈ 𝓝ˢ (Set.univ ×ˢ {(0 : W)} : Set (Zeros O v × W)), Set.InjOn τ t := by
    refine Set.InjOn.exists_mem_nhdsSet ?_ (isCompact_univ.prod isCompact_singleton) ?_ ?_
    · rintro ⟨s, c⟩ ⟨-, hc⟩ ⟨s', c'⟩ ⟨-, hc'⟩ e
      obtain rfl : c = 0 := hc
      obtain rfl : c' = 0 := hc'
      rw [start, start] at e
      rw [Subtype.ext e]
    · rintro ⟨s, c⟩ ⟨-, hc⟩
      obtain rfl : c = 0 := hc
      obtain ⟨e, he, k⟩ := loc s
      exact (e.continuousAt he).congr (Filter.eventually_of_mem (e.open_source.mem_nhds he) k)
    · rintro ⟨s, c⟩ ⟨-, hc⟩
      obtain rfl : c = 0 := hc
      obtain ⟨e, he, k⟩ := loc s
      exact ⟨e.source, e.open_source.mem_nhds he, e.injOn.congr k⟩
  obtain ⟨t, ht, injt⟩ := injOn
  let Good (s : Zeros O v) (c : W) : Prop := (∃ e : OpenPartialHomeomorph (Zeros O v × W) Y,
    (s, c) ∈ e.source ∧ ∀ p ∈ e.source, e p = τ p) ∧ (c ≠ 0 → 0 < ⟪c, v (τ (s, c))⟫) ∧
      𝒬 s (τ (s, c)) ∧ (s, c) ∈ t
  have good : ∀ᶠ c in 𝓝 (0 : W), ∀ s ∈ (Set.univ : Set (Zeros O v)), Good s c := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun s _ ↦ ?_
    obtain ⟨e, he, k⟩ := loc s
    have a₁ : ∀ᶠ p in 𝓝 (s, (0 : W)), p ∈ e.source := e.open_source.mem_nhds he
    have a₂ : ∀ᶠ p in 𝓝 (s, (0 : W)), p ∈ t :=
      mem_nhdsSet_iff_forall.1 ht (s, 0) ⟨Set.mem_univ _, rfl⟩
    have : ∀ᶠ p in 𝓝 (s, (0 : W)), Good p.1 p.2 := by
      filter_upwards [a₁, side s, near s, a₂] with p b₁ b₂ b₃ b₄
      exact ⟨⟨e, b₁, k⟩, b₂, b₃, b₄⟩
    rw [nhds_prod_eq] at this ⊢
    exact Filter.eventually_swap_iff.1 this
  obtain ⟨ε, hε, ball⟩ := Metric.eventually_nhds_iff_ball.1 good
  let κ := OpenPartialHomeomorph.univBall (0 : W) ε
  have hκ (c : W) : κ c ∈ Metric.ball (0 : W) ε := by
    rw [← OpenPartialHomeomorph.univBall_target _ hε]
    exact κ.map_source (by simp [κ])
  have κ₁ : IsOpenEmbedding κ := κ.isOpenEmbedding (by simp [κ])
  have κ₂ (c : W) : ∃ r : ℝ, 0 < r ∧ κ c = r • c := by
    refine ⟨ε * (√(1 + ‖c‖ ^ 2))⁻¹, by positivity, ?_⟩
    simp only [κ, OpenPartialHomeomorph.univBall, dite_eq_left hε]
    simp [OpenPartialHomeomorph.unitBallBall, OpenPartialHomeomorph.univUnitBall, smul_smul]
  let j : Zeros O v × W → Zeros O v × W := Prod.map id κ
  have hj : IsOpenEmbedding j := IsOpenEmbedding.id.prodMap κ₁
  have all (p : Zeros O v × W) : Good p.1 (κ p.2) := ball _ (hκ _) _ (Set.mem_univ _)
  refine ⟨τ ∘ j, ?_, fun s ↦ ?_, fun s c ↦ (all (s, c)).2.2.1, fun s c hc ↦ ?_⟩
  · refine IsLocalHomeomorph.isOpenEmbedding_of_injective (IsLocalHomeomorph.mk _ fun p ↦ ?_) ?_
    · obtain ⟨e, he, k⟩ := (all p).1
      have : Nonempty (Zeros O v × W) := ⟨p⟩
      refine ⟨(hj.toOpenPartialHomeomorph j).trans e, ?_, fun x hx ↦ ?_⟩
      · rw [OpenPartialHomeomorph.trans_source]
        exact ⟨by simp, he⟩
      · rw [OpenPartialHomeomorph.trans_source] at hx
        exact (k _ hx.2).symm
    · intro a b e
      exact hj.injective (injt (all a).2.2.2 (all b).2.2.2 e)
  · have : κ 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero _ _
    change τ (s, κ 0) = s
    rw [this, start]
  · obtain ⟨r, hr, k⟩ := κ₂ c
    have := (all (s, c)).2.1 (by simp [k, hr.ne', hc])
    change 0 < ⟪c, v (τ (s, κ c))⟫
    have l : ⟪κ c, v (τ (s, κ c))⟫ = r * ⟪c, v (τ (s, κ c))⟫ := by
      nth_rw 1 [k]
      rw [real_inner_smul_left]
    rw [l] at this
    exact (mul_pos_iff_of_pos_left hr).1 this

/-- The zero set has charts. -/
theorem surface (A : Soft 𝒜) {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [FiniteDimensional ℝ B]
    (dim : Module.finrank ℝ V = Module.finrank ℝ W + Module.finrank ℝ B) (hO : IsOpen O)
    (sub : ∀ y ∈ O, v y = 0 → ∃ q u, 𝒜 q u ∧ q u = y ∧ ContDiffAt ℝ 1 (v ∘ q) u ∧
      Function.Surjective (fderiv ℝ (v ∘ q) u)) (s : Zeros O v) :
    ∃ e : OpenPartialHomeomorph (Zeros O v) B, s ∈ e.source := by
  obtain ⟨q, u, a, b, c, d⟩ := sub s s.2.1 s.2.2
  obtain ⟨e₀, eu, he⟩ := A.emb a
  have st := c.hasStrictFDerivAt_fderiv one_ne_zero
  have r : (fderiv ℝ (v ∘ q) u).range = ⊤ := LinearMap.range_eq_top.2 d
  let I := st.implicitToOpenPartialHomeomorph _ _ r
  have fd : Module.finrank ℝ (fderiv ℝ (v ∘ q) u).ker = Module.finrank ℝ B := by
    have := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ (v ∘ q) u).toLinearMap
    rw [show (fderiv ℝ (v ∘ q) u).toLinearMap.range = ⊤ from r, finrank_top] at this
    have k : Module.finrank ℝ (fderiv ℝ (v ∘ q) u).toLinearMap.ker = Module.finrank ℝ B := by omega
    exact k
  let l : (fderiv ℝ (v ∘ q) u).ker ≃L[ℝ] B := ContinuousLinearEquiv.ofFinrankEq fd
  let Θ₀ := ((e₀.symm.trans I).trans (Homeomorph.prodComm _ _).toOpenPartialHomeomorph).trans
    ((l.toHomeomorph.toOpenPartialHomeomorph).prod (OpenPartialHomeomorph.refl W))
  let Θ := Θ₀.restr O
  have src : Θ.source = Θ₀.source ∩ O := by
    change _ ∩ interior O = _
    rw [hO.interior_eq]
  have val {y : Y} (hy : y ∈ Θ.source) : (Θ y).2 = v y := by
    have a₁ : y ∈ e₀.target := by
      have := (src ▸ hy).1
      simp only [Θ₀, OpenPartialHomeomorph.trans_source] at this
      exact this.1.1.1
    change (I (e₀.symm y)).1 = _
    rw [HasStrictFDerivAt.implicitToOpenPartialHomeomorph_fst, Function.comp_apply,
      ← (he _ (e₀.map_target a₁)).1, e₀.right_inv a₁]
  obtain ⟨f, f₁, -⟩ := slice Θ (IsEmbedding.subtypeVal (p := fun y ↦ y ∈ O ∧ v y = 0)) (c := 0)
    (fun y hy ↦ by
      rw [val hy]
      exact ⟨fun ⟨a, h⟩ ↦ h ▸ a.2.2, fun h ↦ ⟨⟨y, (src ▸ hy).2, h⟩, rfl⟩⟩) s
  refine ⟨f, ?_⟩
  rw [f₁, Set.mem_preimage, src]
  refine ⟨?_, s.2.1⟩
  have h₁ : (s : Y) ∈ e₀.target := by rw [← b, ← (he u eu).1]; exact e₀.map_source eu
  have h₂ : e₀.symm (s : Y) = u := by rw [← b, ← (he u eu).1, e₀.left_inv eu]
  simp only [Θ₀, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    Homeomorph.toOpenPartialHomeomorph_source, Set.preimage_univ, Set.inter_univ,
    OpenPartialHomeomorph.prod_source, OpenPartialHomeomorph.refl_source, Set.univ_prod_univ]
  refine ⟨h₁, ?_⟩
  rw [Set.mem_preimage, h₂]
  exact st.mem_implicitToOpenPartialHomeomorph_source r

end Chiral.Carrier

