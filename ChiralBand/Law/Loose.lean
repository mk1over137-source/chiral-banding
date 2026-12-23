-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import Mathlib
public import ChiralBand.Law.DuoLaw

@[expose] public section

/-! The signature law with a tube along which the first function only has to
point to the right side. The first function is changed near the zero set so
that it is linear along a smaller tube. -/

set_option backward.isDefEq.respectTransparency false

set_option linter.unusedSectionVars false

noncomputable section

namespace Chiral.Carrier

open Module TopologicalSpace Topology TauCeti ComplexConjugate

variable {X Y S E V : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [ChartedSpace E X] [ChartedSpace E Y] [ChartedSpace V S] [ChartedSpace E (S × ℂ)]
  {n : ℕ} {π : C(X, Y)} {z w : C(X, ℂ)} {τ : S × ℂ → Y}

/-- A cutoff in the normal direction. -/
def cut (q : ℂ) : ℝ := max 0 (min 1 (2 - ‖q‖))

theorem cut_cont : Continuous cut := by unfold cut; fun_prop

theorem cut_nonneg (q : ℂ) : 0 ≤ cut q := le_max_left _ _

theorem cut_le (q : ℂ) : cut q ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem cut_one {q : ℂ} (h : ‖q‖ ≤ 1) : cut q = 1 := by
  rw [cut, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem cut_zero {q : ℂ} (h : 2 ≤ ‖q‖) : cut q = 0 := by
  rw [cut, max_eq_left ((min_le_right _ _).trans (by linarith))]

/-- A tube along which `z / w` points to the side of the normal coordinate. -/
structure Slack (π : C(X, Y)) (z w : C(X, ℂ)) (τ : S × ℂ → Y) : Prop where
  emb : IsOpenEmbedding τ
  off : ∀ x, z x = 0 → ∃ s, π x = τ (s, 0)
  zero : ∀ x s, π x = τ (s, 0) → z x = 0
  ne : ∀ x p, π x = τ p → w x ≠ 0
  side : ∀ x s q, π x = τ (s, q) → q ≠ 0 → 0 < (conj q * (z x / w x)).re
  near : ∀ x y s q, π x = τ (s, q) → π y = τ (s, 0) →
    ∃ c : ℂ, c ^ 3 = 1 ∧ ‖w x - c * w y‖ ≤ 1 / 8 * ‖w y‖

/-- The signature law with a slack tube. -/
theorem Duo.slack (D : Duo π z w) (T : Slack π z w τ) (hπ : IsLocalHomeomorph π)
    (o : HomologicalOrientation Y E n) (hn : finrank ℝ E = n) (hV : finrank ℝ V + 2 = n)
    {p : ℕ} (hp : p + p = n) (ep : Even p) :
    Chiral.Level.total (inter (raise hπ o) hn hp) = 3 * Chiral.Level.total (inter o hn hp) := by
  have ext (g : S × ℂ → ℂ) (hg : Continuous g) (far : ∀ p, 2 ≤ ‖p.2‖ → g p = 0) :
      Continuous (Function.extend τ g fun _ ↦ 0) := by
    rw [continuous_iff_continuousAt]
    intro k
    by_cases hk : k ∈ Set.range τ
    · obtain ⟨p, rfl⟩ := hk
      exact extend_on T.emb 0 hg.continuousAt
    · exact extend_off T.emb hk fun O hO ↦ ⟨2, fun p hp ↦ by
        rw [far p hp.le]
        exact mem_of_mem_nhds hO⟩
  let a : S × ℂ → ℂ := fun p ↦ (cut p.2 : ℂ)
  let b : S × ℂ → ℂ := fun p ↦ (cut p.2 : ℂ) * p.2
  let A := Function.extend τ a fun _ ↦ 0
  let B := Function.extend τ b fun _ ↦ 0
  have hA : Continuous A := ext a (Complex.continuous_ofReal.comp (cut_cont.comp continuous_snd))
    fun p hp ↦ by simp [a, cut_zero hp]
  have hB : Continuous B := ext b ((Complex.continuous_ofReal.comp (cut_cont.comp
    continuous_snd)).mul continuous_snd) fun p hp ↦ by simp [b, cut_zero hp]
  let z' : C(X, ℂ) := ⟨fun x ↦ (1 - A (π x)) * z x + B (π x) * w x,
    ((continuous_const.sub (hA.comp π.continuous)).mul z.continuous).add
      ((hB.comp π.continuous).mul w.continuous)⟩
  have on {x : X} {p : S × ℂ} (h : π x = τ p) :
      z' x = (1 - cut p.2) * z x + cut p.2 * p.2 * w x := by
    change (1 - A (π x)) * z x + B (π x) * w x = _
    rw [h, show A (τ p) = a p from T.emb.injective.extend_apply _ _ _,
      show B (τ p) = b p from T.emb.injective.extend_apply _ _ _]
  have offt {x : X} (h : π x ∉ Set.range τ) : z' x = z x := by
    change (1 - A (π x)) * z x + B (π x) * w x = _
    rw [show A (π x) = 0 from Function.extend_apply' _ _ _ h,
      show B (π x) = 0 from Function.extend_apply' _ _ _ h]
    ring
  have znz {x : X} {p : S × ℂ} (h : π x = τ p) (hq : p.2 ≠ 0) : z' x ≠ 0 := by
    intro k
    have w₀ := T.ne x p h
    have sd := T.side x p.1 p.2 h hq
    rw [on h] at k
    have : conj p.2 * ((1 - cut p.2) * (z x / w x) + cut p.2 * p.2) = 0 := by
      have : (1 - cut p.2) * (z x / w x) + cut p.2 * p.2 =
          ((1 - cut p.2) * z x + cut p.2 * p.2 * w x) / w x := by field_simp
      rw [this, k, zero_div, mul_zero]
    have e : conj p.2 * ((1 - cut p.2) * (z x / w x) + cut p.2 * p.2) =
        ((1 - cut p.2 : ℝ) : ℂ) * (conj p.2 * (z x / w x)) + ((cut p.2 * ‖p.2‖ ^ 2 : ℝ) : ℂ) := by
      have := Complex.conj_mul' p.2
      push_cast
      linear_combination (cut p.2 : ℂ) * this
    rw [e] at this
    have := congrArg Complex.re this
    rw [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, Complex.zero_re] at this
    have c₀ := cut_nonneg p.2
    have c₁ := cut_le p.2
    have nq : 0 < ‖p.2‖ ^ 2 := by positivity
    rcases eq_or_lt_of_le c₀ with e | e
    · rw [← e] at this
      linarith
    · nlinarith [mul_pos e nq, mul_nonneg (sub_nonneg.2 c₁) sd.le]
  have D' : Duo π z' w := by
    refine ⟨D.surj, fun x ↦ ?_, fun x c hc ↦ ?_, fun x y e ↦ ?_, fun x y e h₁ h₂ ↦ ?_⟩
    · by_cases h : π x ∈ Set.range τ
      · obtain ⟨p, hp⟩ := h
        exact Or.inr (T.ne x p hp.symm)
      · rw [offt h]
        exact D.ne x
    · obtain ⟨y, h₁, h₂, h₃⟩ := D.move x c hc
      refine ⟨y, h₁, ?_, h₃⟩
      change (1 - A (π y)) * z y + B (π y) * w y = c * ((1 - A (π x)) * z x + B (π x) * w x)
      rw [h₁, h₂, h₃]
      ring
    · obtain ⟨c, hc, h₂, h₃⟩ := D.orbit x y e
      refine ⟨c, hc, ?_, h₃⟩
      change (1 - A (π y)) * z y + B (π y) * w y = c * ((1 - A (π x)) * z x + B (π x) * w x)
      rw [← e, h₂, h₃]
      ring
    · by_cases h : π x ∈ Set.range τ
      · obtain ⟨p, hp⟩ := h
        obtain ⟨c, hc, k₂, k₃⟩ := D.orbit x y e
        have w₀ := T.ne x p hp.symm
        have : c = 1 := by
          rw [← h₂] at k₃
          exact (mul_right_cancel₀ w₀ (by rw [one_mul]; exact k₃)).symm
        exact D.one x y e (by rw [k₂, this, one_mul]) h₂
      · refine D.one x y e ?_ h₂
        rw [← offt h, h₁, offt (e ▸ h)]
  let κ := OpenPartialHomeomorph.univBall (0 : ℂ) 1
  have κ₁ : IsOpenEmbedding κ := κ.isOpenEmbedding (by simp [κ])
  have κ₂ (c : ℂ) : ∃ r : ℝ, 0 < r ∧ κ c = r * c := by
    refine ⟨(√(1 + ‖c‖ ^ 2))⁻¹, by positivity, ?_⟩
    simp only [κ, OpenPartialHomeomorph.univBall, dite_eq_left one_pos]
    simp [OpenPartialHomeomorph.unitBallBall, OpenPartialHomeomorph.univUnitBall]
  have κ₃ (c : ℂ) : ‖κ c‖ < 1 := by
    have : κ c ∈ Metric.ball (0 : ℂ) 1 := by
      rw [← OpenPartialHomeomorph.univBall_target _ one_pos]
      exact κ.map_source (by simp [κ])
    simpa using this
  have κ₄ : κ 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero _ _
  have κ₅ (c : ℂ) (hc : ‖c‖ < 1) : ∃ q, κ q = c := by
    have : c ∈ κ.target := by
      rw [OpenPartialHomeomorph.univBall_target _ one_pos]
      simpa using hc
    exact ⟨κ.symm c, κ.right_inv this⟩
  have T' : Tube π z' w (τ ∘ Prod.map id κ) := by
    refine ⟨T.emb.comp (IsOpenEmbedding.id.prodMap κ₁), fun x hx ↦ ?_, fun x s q h ↦ ?_,
      fun x y s q h₁ h₂ ↦ ?_⟩
    · by_cases h : π x ∈ Set.range τ
      · obtain ⟨p, hp⟩ := h
        refine znz hp.symm fun h₀ ↦ hx ⟨(p.1, 0), ?_⟩
        change τ (p.1, κ 0) = _
        rw [κ₄, ← h₀, ← hp]
      · rw [offt h]
        intro k
        obtain ⟨s, hs⟩ := T.off x k
        exact h ⟨_, hs.symm⟩
    · obtain ⟨r, hr, k⟩ := κ₂ q
      have h : π x = τ (s, κ q) := h
      refine ⟨T.ne x _ h, r, hr, ?_⟩
      rw [on h]
      change (1 - cut (κ q)) * z x + cut (κ q) * κ q * w x = _
      rw [cut_one (κ₃ q).le, k]
      push_cast
      ring
    · refine T.near x y s (κ q) h₁ ?_
      have h₂ : π y = τ (s, κ 0) := h₂
      rwa [κ₄] at h₂
  exact D'.law T' hπ o hn hV hp ep

end Chiral.Carrier
