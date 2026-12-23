-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import Mathlib
public import ChiralBand.Law.HoleLaw

@[expose] public section

/-! The signature law with common zeros.

`Side.finite` : there are finitely many common zeros.
`Side.step` : one of them can be moved to the other side of a new wall.
`Side.law` : the signature law for a cover that is trivial over the side `A` of
a wall and has the local conditions of `Side` on the side `B`. -/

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

theorem Side.finite (S : Side π κ B σ ω 𝒜 z w v) (W : Wall κ A B) : (twins π B z w).Finite := by
  have h0 : ω ≠ 0 := S.root.ne_zero (by norm_num)
  have e : twins π B z w = Aᶜ ∩ π '' ({y | z y = 0} ∩ {y | w y = 0}) := by
    ext x
    constructor
    · rintro ⟨hB, y, rfl, hz, hw⟩
      exact ⟨fun h ↦ Set.disjoint_left.1 W.apart h hB, y, ⟨hz, hw⟩, rfl⟩
    · rintro ⟨hA, y, ⟨hz, hw⟩, rfl⟩
      refine ⟨?_, y, rfl, hz, hw⟩
      rcases W.all (π y) with h | h | ⟨p, h⟩
      · exact absurd h hA
      · exact h
      · exact absurd hw (S.wall y p h hz).1
  have cpt : IsCompact (twins π B z w) := by
    rw [e]
    refine IsCompact.inter_left (IsCompact.image ?_ π.continuous) W.openA.isClosed_compl
    exact ((isClosed_eq z.continuous continuous_const).inter
      (isClosed_eq w.continuous continuous_const)).isCompact
  have loc (x : M) (hx : x ∈ twins π B z w) : ∃ U ∈ 𝓝 x, U ∩ twins π B z w ⊆ {x} := by
    obtain ⟨hB, y, rfl, hz, hw⟩ := hx
    obtain ⟨C⟩ := S.cell hB hz hw Filter.univ_mem
    refine ⟨C.disc, C.disc_open.mem_nhds ⟨0, mem_ball_self C.pos, C.zero⟩, ?_⟩
    rintro _ ⟨⟨t, ht, rfl⟩, -, y', hy', hz', hw'⟩
    rw [C.only S.turns h0 S.turn_z S.turn_w ht hy' hz' hw']
    exact C.zero
  choose! U hU sub using loc
  obtain ⟨t, ht, cov⟩ := cpt.elim_nhds_subcover U hU
  refine t.finite_toSet.subset fun x hx ↦ ?_
  obtain ⟨a, ha, xa⟩ := Set.mem_iUnion₂.1 (cov hx)
  have : x = a := sub a (ht a ha) ⟨xa, hx⟩
  exact this ▸ ha

/-- A thinner collar. -/
def squash (κ : P × ℝ → M) (δ : ℝ) (q : P × ℝ) : M := κ (q.1, 2 * δ * Real.sigmoid q.2 + -δ)

theorem squash_zero (κ : P × ℝ → M) (δ : ℝ) (p : P) : squash κ δ (p, 0) = κ (p, 0) := by
  rw [squash, Real.sigmoid_zero]
  congr 2
  ring

theorem squash_flop (κ : P × ℝ → M) (δ : ℝ) (q : P × ℝ) :
    squash κ δ (flop P q) = κ (flop P (q.1, 2 * δ * Real.sigmoid q.2 + -δ)) := by
  refine congrArg κ (Prod.ext rfl ?_)
  change 2 * δ * Real.sigmoid (-q.2) + -δ = -(2 * δ * Real.sigmoid q.2 + -δ)
  rw [Real.sigmoid_neg]
  ring

theorem squash_open {κ : P × ℝ → M} (h : IsOpenEmbedding κ) {δ : ℝ} (hδ : 0 < δ) :
    IsOpenEmbedding (squash κ δ) :=
  h.comp (IsOpenEmbedding.id.prodMap (logistic (by positivity) (-δ)))

theorem wave_lt {δ t : ℝ} (hδ : 0 < δ) (ht : t < 0) : 2 * δ * Real.sigmoid t + -δ < 0 := by
  have := Real.sigmoid_strictMono ht
  rw [Real.sigmoid_zero] at this
  nlinarith

theorem wave_gt {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) : 0 < 2 * δ * Real.sigmoid t + -δ := by
  have := Real.sigmoid_strictMono ht
  rw [Real.sigmoid_zero] at this
  nlinarith

theorem wave_mem {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : 2 * δ * Real.sigmoid t + -δ ∈ Set.Icc (-δ) δ := by
  have a := Real.sigmoid_pos t
  have b := Real.sigmoid_lt_one t
  constructor <;> nlinarith

/-- Two collars side by side. -/
def pairCollar {P Q : Type} (κ : P × ℝ → M) (μ : Q × ℝ → M) (q : (P ⊕ Q) × ℝ) : M :=
  Sum.elim (fun p ↦ κ (p, q.2)) (fun p ↦ μ (p, q.2)) q.1

theorem pairCollar_open {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q] {κ : P × ℝ → M}
    {μ : Q × ℝ → M} (hκ : IsOpenEmbedding κ) (hμ : IsOpenEmbedding μ)
    (d : Disjoint (Set.range κ) (Set.range μ)) : IsOpenEmbedding (pairCollar κ μ) := by
  have i : Function.Injective (Sum.elim κ μ) :=
    hκ.injective.sumElim hμ.injective fun a b e ↦
      Set.disjoint_left.1 d ⟨a, rfl⟩ (e ▸ ⟨b, rfl⟩)
  have := (hκ.sumElim hμ i).comp (Homeomorph.sumProdDistrib (X := P) (Y := Q) (Z := ℝ)).isOpenEmbedding
  convert this using 1
  ext ⟨p | p, t⟩ <;> rfl

theorem Side.step [CompactSpace P] (S : Side π κ B σ ω 𝒜 z w v) (W : Wall κ A B)
    (a : Sheets π (A ∪ Set.range κ)) {y : N} (hy : π y ∈ B) (hz : z y = 0) (hw : w y = 0) :
    ∃ (κ' : (P ⊕ Ball3) × ℝ → M) (A' B' : Set M), Wall κ' A' B' ∧
      Sheets π (A' ∪ Set.range κ') ∧ Side π κ' B' σ ω 𝒜 z w v ∧
      twins π B' z w ⊂ twins π B z w := by
  have h0 : ω ≠ 0 := S.root.ne_zero (by norm_num)
  obtain ⟨δ, hδ, far⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ p, ∀ t ∈ Set.Icc (-δ) δ, κ (p, t) ≠ π y := by
    by_cases k : ∃ q, κ q = π y
    · obtain ⟨⟨p₀, t₀⟩, h₀⟩ := k
      have t0 : t₀ ≠ 0 := by
        rintro rfl
        exact (S.wall y p₀ h₀ hz).1 hw
      have := abs_pos.2 t0
      refine ⟨|t₀| / 2, by positivity, fun p t ht e ↦ ?_⟩
      have e := (Prod.ext_iff.1 (W.emb.injective (e.trans h₀.symm))).2
      have := abs_le.2 ht
      rw [show t = t₀ from e] at this
      linarith
    · exact ⟨1, one_pos, fun p t _ e ↦ k ⟨_, e⟩⟩
  let K : Set M := κ '' (Set.univ ×ˢ Set.Icc (-δ) δ)
  have hK : IsClosed K := ((isCompact_univ.prod isCompact_Icc).image W.emb.continuous).isClosed
  have hG : B ∩ Kᶜ ∈ 𝓝 (π y) := (W.openB.inter hK.isOpen_compl).mem_nhds ⟨hy, by
    rintro ⟨⟨p, t⟩, ⟨-, ht⟩, e⟩
    exact far p t ht e⟩
  obtain ⟨C⟩ := S.cell hy hz hw hG
  let κ₀ := squash κ δ
  have o₀ : IsOpenEmbedding κ₀ := squash_open W.emb hδ
  have in₀ (q) : κ₀ q ∈ K := ⟨_, ⟨trivial, wave_mem hδ q.2⟩, rfl⟩
  have apart : Disjoint (Set.range κ₀) C.disc := Set.disjoint_left.2 fun x ⟨q, e⟩ h ↦
    (C.disc_sub h).2 (e ▸ in₀ q)
  let κ' : (P ⊕ Ball3) × ℝ → M := pairCollar κ₀ C.rim
  have o' : IsOpenEmbedding κ' := pairCollar_open o₀ C.rim_open
    (apart.mono_right fun x ⟨q, e⟩ ↦ e ▸ C.rim_mem q)
  have flat (q) : turnover κ' (κ₀ q) = turnover κ (κ₀ q) := by
    refine (turnover_apply o'.injective (Sum.inl q.1, q.2)).trans ?_
    exact (squash_flop κ δ q).trans (turnover_apply W.emb.injective _).symm
  have round (q) : turnover κ' (C.rim q) = C.J (bounce C.R (swell C.R q)) := by
    rw [bounce_swell C.pos]
    exact turnover_apply o'.injective (Sum.inr q.1, q.2)
  have lumpB : C.disc ⊆ B := C.disc_sub.trans Set.inter_subset_left
  have mid (s) : ‖swell C.R (s, 0)‖ = C.R / 2 := by
    rw [swell_norm C.pos, Real.sigmoid_zero]
    rfl
  refine ⟨κ', A ∪ C.core, B ∩ C.lumpᶜ, ?_, ?_, ?_, ?_⟩
  · refine ⟨o', W.openA.union C.core_open, W.openB.inter C.lump_closed.isOpen_compl, ?_, fun x ↦ ?_,
      fun p t ht ↦ ?_, fun p t ht ↦ ?_⟩
    · refine Set.disjoint_left.2 ?_
      rintro x (h | h) ⟨h₁, h₂⟩
      · exact Set.disjoint_left.1 W.apart h h₁
      · exact h₂ (C.core_sub h)
    · rcases W.all x with h | h | ⟨p, h⟩
      · exact Or.inl (Or.inl h)
      · by_cases l : x ∈ C.lump
        · by_cases k : x ∈ C.core
          · exact Or.inl (Or.inr k)
          · obtain ⟨p, e⟩ := C.rim_zero l k
            exact Or.inr (Or.inr ⟨Sum.inr p, e⟩)
        · exact Or.inr (Or.inl ⟨h, l⟩)
      · exact Or.inr (Or.inr ⟨Sum.inl p, (squash_zero κ δ p).trans h⟩)
    · rcases p with p | p
      · exact Or.inl (W.neg p _ (wave_lt hδ ht))
      · exact Or.inr (C.rim_core ht)
    · rcases p with p | p
      · exact ⟨W.pos p _ (wave_gt hδ ht), fun h ↦
          Set.disjoint_left.1 apart ⟨(p, t), rfl⟩ (C.lump_sub h)⟩
      · exact ⟨lumpB (C.rim_mem _), C.rim_lump ht⟩
  · have a₁ : Sheets π (A ∪ Set.range κ₀) := a.mono (Set.union_subset_union_right _ (by
      rintro _ ⟨q, rfl⟩
      exact ⟨_, rfl⟩))
    refine (a₁.union (C.sheets S.turns) (W.openA.union o₀.isOpen_range) C.disc_open ?_).mono ?_
    · refine Set.disjoint_union_left.2 ⟨Set.disjoint_left.2 fun x h k ↦ ?_, apart⟩
      exact Set.disjoint_left.1 W.apart h (lumpB k)
    · rintro x ((h | h) | ⟨⟨p | p, t⟩, h⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (C.lump_sub (C.core_sub h))
      · exact Or.inl (Or.inr ⟨(p, t), h⟩)
      · exact Or.inr (h ▸ C.rim_mem (p, t))
  · refine ⟨S.soft, S.surj, S.turns, S.root, S.turn_z, S.turn_w, S.quot, fun x hx ↦ S.reg x ?_,
      fun x p hp z0 ↦ ?_, fun x hx ↦ S.twin x hx.1⟩
    · rcases hx with h | ⟨p | p, h⟩
      · exact Or.inl h.1
      · exact Or.inr ⟨p, (squash_zero κ δ p).symm.trans h⟩
      · exact Or.inl (lumpB (h ▸ C.rim_mem (p, 0)))
    · rcases p with p | p
      · have hp : κ₀ (p, 0) = π x := hp
        obtain ⟨h₁, h₂⟩ := S.wall x p ((squash_zero κ δ p).symm.trans hp) z0
        have same : ∀ᶠ t in 𝓝 (π x), turnover κ t = turnover κ' t := by
          filter_upwards [o₀.isOpen_range.mem_nhds ⟨_, hp⟩] with t ⟨q, e⟩
          rw [← e, flat]
        refine ⟨h₁, ?_⟩
        filter_upwards [h₂, eventually_eventually_nhds.2 same] with t ⟨h₃, h₄⟩ h₅
        exact ⟨h₃.congr S.soft h₅, by rw [← h₅.self_of_nhds, h₄]⟩
      · have hp : C.rim (p, 0) = π x := hp
        refine ⟨fun w0 ↦ ?_, ?_⟩
        · have := C.only S.turns h0 S.turn_z S.turn_w (C.swell_mem (p, 0)) hp.symm z0 w0
          have n := mid p
          rw [this, norm_zero] at n
          linarith [C.pos]
        · filter_upwards [C.rim_open.isOpen_range.mem_nhds ⟨_, hp⟩] with t ⟨q, e⟩
          subst e
          have nz : swell C.R q ≠ 0 := by
            rw [← norm_pos_iff, swell_norm C.pos]
            exact mul_pos C.pos (Real.sigmoid_pos _)
          have mem : bounce C.R (swell C.R q) ∈ ball 0 C.R := by
            rw [bounce_swell C.pos]
            exact C.swell_mem _
          refine ⟨C.fits (bounce C.R) (turnover κ') _ (C.swell_mem q) mem (bounce_smooth _ nz) ?_, ?_⟩
          · filter_upwards [(swell_open C.pos).isOpen_range.mem_nhds ⟨q, rfl⟩] with t ⟨q', e⟩
            subst e
            exact round q'
          · rw [round]
            have val {t : Quad} (ht : t ∈ ball 0 C.R) :
                v (C.J t) = (C.L.symm t).1 / (C.L.symm t).2 := by
              rw [← C.foot t ht, S.quot, ← C.coord t ht]
            change _ = v (C.J (swell C.R q))
            rw [val mem, val (C.swell_mem q), bounce, map_smul]
            have r : (C.R - ‖swell C.R q‖) / ‖swell C.R q‖ ≠ 0 := by
              refine div_ne_zero (sub_ne_zero.2 ?_) (norm_ne_zero_iff.2 nz)
              exact (mem_ball_zero_iff.1 (C.swell_mem q)).ne'
            rw [Prod.smul_fst, Prod.smul_snd, Complex.real_smul, Complex.real_smul,
              mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 r)]
  · refine ⟨fun x ⟨h₁, h₂⟩ ↦ ⟨h₁.1, h₂⟩, fun h ↦ ?_⟩
    have := (h ⟨hy, y, rfl, hz, hw⟩).1.2
    exact this (C.core_sub ⟨0, mem_ball_self (half_pos C.pos), C.zero⟩)

/-- **The signature law across a wall.** -/
theorem Side.law [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [CompactSpace P]
    (S : Side π κ B σ ω 𝒜 z w v) (hπ : IsLocalHomeomorph π)
    (o : HomologicalOrientation M E 4) (hn : finrank ℝ E = 4) (hV : finrank ℝ V = 4)
    (W : Wall κ A B) (a : Sheets π (A ∪ Set.range κ)) :
    Chiral.Level.total (inter (raise hπ o) hn (show 2 + 2 = 4 from rfl)) =
      3 * Chiral.Level.total (inter o hn (show 2 + 2 = 4 from rfl)) := by
  have fin := S.finite W
  induction h : (twins π B z w).ncard using Nat.strong_induction_on generalizing P κ A B with
  | _ k ih =>
    subst h
    rcases (twins π B z w).eq_empty_or_nonempty with no | ⟨x, hB, y, rfl, hz, hw⟩
    · exact S.plain (F := EuclideanSpace ℝ (Fin 3)) hπ o hn (by simp) hV W a no
    · obtain ⟨κ', A', B', W', a', S', lt⟩ := S.step W a hB hz hw
      let _ : Fact (finrank ℝ Quad = 3 + 1) := ⟨by simp⟩
      exact ih _ (Set.ncard_lt_ncard lt fin) S' W' a' (fin.subset lt.subset) rfl

end Chiral.Carrier
