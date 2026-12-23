-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import Mathlib
public import ChiralBand.Law.JoinLaw

@[expose] public section

/-! The signature law for a triple cover with a pair of functions.

`X → Y` is a triple cover of a closed manifold and `z`, `w` are functions on `X`
without common zero that are multiplied by the same cube root of one when the
point moves in its fibre. If the zero set of `z` has a tube, the signature of
`X` is three times that of `Y` (`Duo.law` in
`DuoLaw.lean`). -/

set_option backward.isDefEq.respectTransparency false

set_option linter.unusedSectionVars false

noncomputable section

namespace Chiral.Carrier

open Module TopologicalSpace Topology TauCeti ComplexConjugate

section Unit

theorem unit_norm {c : ℂ} (h : c ^ 3 = 1) : ‖c‖ = 1 := by
  have : ‖c‖ ^ 3 = 1 := by rw [← norm_pow, h, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg c) (by norm_num)).1 this

theorem unit_ne {c : ℂ} (h : c ^ 3 = 1) : c ≠ 0 := fun e ↦ by simp [e] at h

theorem unit_inv {c : ℂ} (h : c ^ 3 = 1) : (c⁻¹) ^ 3 = 1 := by rw [inv_pow, h, inv_one]

/-- A cube root of one that is close to one is one. -/
theorem unit_one {c : ℂ} (h : c ^ 3 = 1) (k : ‖c - 1‖ ≤ 1) : c = 1 := by
  have f : (c - 1) * (c ^ 2 + c + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 f with e | e
  · exact sub_eq_zero.1 e
  · exfalso
    have : (c - 1) ^ 2 = -3 * c := by linear_combination e
    have := congrArg norm this
    rw [norm_pow, norm_mul, unit_norm h] at this
    norm_num at this
    nlinarith [norm_nonneg (c - 1)]

theorem unit_conj {c : ℂ} (h : c ^ 3 = 1) : conj c ^ 2 = c := by
  have a : c * conj c = 1 := by rw [Complex.mul_conj', unit_norm h]; norm_num
  linear_combination (c * (c * conj c + 1)) * a - conj c ^ 2 * h

end Unit

variable {X Y S E V : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {n : ℕ} {π : C(X, Y)} {z w : C(X, ℂ)}

/-- A triple cover with two functions that turn with the sheets. -/
structure Duo (π : C(X, Y)) (z w : C(X, ℂ)) : Prop where
  surj : Function.Surjective π
  ne : ∀ x, z x ≠ 0 ∨ w x ≠ 0
  move : ∀ x (c : ℂ), c ^ 3 = 1 → ∃ y, π y = π x ∧ z y = c * z x ∧ w y = c * w x
  orbit : ∀ x y, π x = π y → ∃ c : ℂ, c ^ 3 = 1 ∧ z y = c * z x ∧ w y = c * w x
  one : ∀ x y, π x = π y → z x = z y → w x = w y → x = y

/-- A tube around the zeros of the first function. -/
structure Tube (π : C(X, Y)) (z w : C(X, ℂ)) (τ : S × ℂ → Y) : Prop where
  emb : IsOpenEmbedding τ
  off : ∀ x, π x ∉ Set.range τ → z x ≠ 0
  ray : ∀ x s q, π x = τ (s, q) → w x ≠ 0 ∧ ∃ r : ℝ, 0 < r ∧ z x = r * q * w x
  near : ∀ x y s q, π x = τ (s, q) → π y = τ (s, 0) →
    ∃ c : ℂ, c ^ 3 = 1 ∧ ‖w x - c * w y‖ ≤ 1 / 8 * ‖w y‖

section Lift

variable {τ : S × ℂ → Y}

/-- The zero set in the cover. -/
abbrev Upper (π : C(X, Y)) (τ : S × ℂ → Y) : Type :=
  Function.Pullback π fun s : S ↦ τ (s, 0)

variable (D : Duo π z w) (T : Tube π z w τ)

include D T

theorem lift_ex (a : Upper π τ) (q : ℂ) :
    ∃ x, π x = τ (a.1.2, q) ∧ ‖w x - w a.1.1‖ ≤ 1 / 4 * ‖w a.1.1‖ := by
  obtain ⟨x, hx⟩ := D.surj (τ (a.1.2, q))
  obtain ⟨c, hc, h⟩ := T.near x a.1.1 _ _ hx a.2
  obtain ⟨y, hy, -, hw⟩ := D.move x c⁻¹ (unit_inv hc)
  refine ⟨y, hy.trans hx, ?_⟩
  have e : w y - w a.1.1 = c⁻¹ * (w x - c * w a.1.1) := by
    rw [hw, mul_sub, inv_mul_cancel_left₀ (unit_ne hc)]
  rw [e, norm_mul, unit_norm (unit_inv hc), one_mul]
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))

/-- Two points of a fibre with close values of `w` agree. -/
theorem close {x y : X} (h : π x = π y) {r : ℂ} (hr : r ≠ 0)
    (hx : ‖w x - r‖ ≤ 1 / 4 * ‖r‖) (hy : ‖w y - r‖ ≤ 1 / 4 * ‖r‖) : x = y := by
  obtain ⟨c, hc, hz, hw⟩ := D.orbit x y h
  have pos := norm_pos_iff.2 hr
  have big : 3 / 4 * ‖r‖ ≤ ‖w x‖ := by
    have := norm_sub_norm_le r (r - w x)
    rw [sub_sub_cancel, norm_sub_rev] at this
    linarith
  have e : (c - 1) * w x = w y - w x := by
    rw [hw]
    ring
  have small : ‖c - 1‖ * ‖w x‖ ≤ 1 / 2 * ‖r‖ := by
    rw [← norm_mul, e]
    have := norm_sub_le_norm_sub_add_norm_sub (w y) r (w x)
    rw [norm_sub_rev r] at this
    linarith
  have one : c = 1 := unit_one hc (by
    by_contra k
    have k := not_le.1 k
    nlinarith)
  subst one
  exact D.one x y h (by rw [hz, one_mul]) (by rw [hw, one_mul])

theorem low_ne (a : Upper π τ) : w a.1.1 ≠ 0 := (T.ray _ _ _ a.2).1

/-- The tube in the cover. -/
def lift_tube (p : Upper π τ × ℂ) : X := (lift_ex D T p.1 p.2).choose

theorem lift_foot (p : Upper π τ × ℂ) : π (lift_tube D T p) = τ (p.1.1.2, p.2) :=
  (lift_ex D T p.1 p.2).choose_spec.1

theorem lift_near (p : Upper π τ × ℂ) :
    ‖w (lift_tube D T p) - w p.1.1.1‖ ≤ 1 / 4 * ‖w p.1.1.1‖ :=
  (lift_ex D T p.1 p.2).choose_spec.2

theorem lift_eq (p : Upper π τ × ℂ) {x : X} (h : π x = τ (p.1.1.2, p.2))
    (k : ‖w x - w p.1.1.1‖ ≤ 1 / 4 * ‖w p.1.1.1‖) : lift_tube D T p = x :=
  close D T ((lift_foot D T p).trans h.symm) (low_ne D T p.1) (lift_near D T p) k

omit D T in
/-- A map into a compact space with closed graph is continuous. -/
theorem continuous_of_isClosed_graph {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [CompactSpace B] {f : A → B} (hf : IsClosed (Function.graph f : Set (A × B))) :
    Continuous f := by
  rw [continuous_iff_isClosed]
  intro C hC
  convert isClosedMap_fst_of_compactSpace _ (hf.inter (isClosed_univ.prod hC))
  ext
  simp [Function.graph]

theorem lift_cont : Continuous (lift_tube D T) := by
  refine continuous_of_isClosed_graph ?_
  have : (lift_tube D T).graph = {q | π q.2 = τ (q.1.1.1.2, q.1.2) ∧
      ‖w q.2 - w q.1.1.1.1‖ ≤ 1 / 4 * ‖w q.1.1.1.1‖} := by
    ext ⟨p, x⟩
    constructor
    · rintro rfl
      exact ⟨lift_foot D T p, lift_near D T p⟩
    · rintro ⟨h, k⟩
      exact lift_eq D T p h k
  rw [this]
  have c := T.emb.continuous
  have a : Continuous fun q : (Upper π τ × ℂ) × X ↦ q.1.1.1.1 := by fun_prop
  have b : Continuous fun q : (Upper π τ × ℂ) × X ↦ (q.1.1.1.2, q.1.2) := by fun_prop
  exact (isClosed_eq (π.continuous.comp continuous_snd) (c.comp b)).inter
    (isClosed_le ((w.continuous.comp continuous_snd).sub (w.continuous.comp a)).norm
      (continuous_const.mul (w.continuous.comp a).norm))

omit D in
theorem foot_loc (hπ : IsLocalHomeomorph π) : IsLocalHomeomorph fun a : Upper π τ ↦ a.1.2 :=
  hπ.pullback_snd (g := fun s : S ↦ τ (s, 0)) (T.emb.continuous.comp (by fun_prop))

theorem lift_open (hπ : IsLocalHomeomorph π) : IsOpenEmbedding (lift_tube D T) := by
  have h : IsLocalHomeomorph (π ∘ lift_tube D T) := by
    have : π ∘ lift_tube D T = τ ∘ Prod.map (fun a : Upper π τ ↦ a.1.2) id :=
      funext (lift_foot D T)
    rw [this]
    exact T.emb.isLocalHomeomorph.comp
      ((foot_loc T hπ).prodMap IsOpenEmbedding.id.isLocalHomeomorph)
  refine (h.of_comp hπ (lift_cont D T)).isOpenEmbedding_of_injective ?_
  rintro ⟨⟨⟨x, s⟩, hx⟩, q⟩ ⟨⟨⟨y, t⟩, hy⟩, r⟩ e
  have a := lift_foot D T ⟨⟨⟨x, s⟩, hx⟩, q⟩
  have b := lift_foot D T ⟨⟨⟨y, t⟩, hy⟩, r⟩
  rw [e, b] at a
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (T.emb.injective a)
  have hx : π x = τ (t, 0) := hx
  have hy : π y = τ (t, 0) := hy
  have a := lift_near D T ⟨⟨⟨x, t⟩, hx⟩, r⟩
  have b := lift_near D T ⟨⟨⟨y, t⟩, hy⟩, r⟩
  rw [e] at a
  obtain ⟨c, hc, hz, hw⟩ := D.orbit x y (hx.trans hy.symm)
  have nx : w x ≠ 0 := (T.ray _ _ _ hx).1
  have same : ‖w y‖ = ‖w x‖ := by rw [hw, norm_mul, unit_norm hc, one_mul]
  have pos := norm_pos_iff.2 nx
  have small : ‖c - 1‖ * ‖w x‖ ≤ 1 / 2 * ‖w x‖ := by
    rw [← norm_mul, show (c - 1) * w x = w y - w x by rw [hw]; ring]
    have := norm_sub_le_norm_sub_add_norm_sub (w y) (w (lift_tube D T ⟨⟨⟨y, t⟩, hy⟩, r⟩)) (w x)
    rw [norm_sub_rev (w y) (w (lift_tube D T _))] at this
    change ‖_ - w x‖ ≤ _ * ‖w x‖ at a
    change ‖_ - w y‖ ≤ _ * ‖w y‖ at b
    rw [same] at b
    linarith
  have one : c = 1 := unit_one hc ((le_of_mul_le_mul_right small pos).trans (by norm_num))
  subst one
  have : x = y := D.one x y (hx.trans hy.symm) (by rw [hz, one_mul]) (by rw [hw, one_mul])
  subst this
  rfl

/-- Every point over the tube is in the lifted tube. -/
theorem lift_all {x : X} {s : S} {q : ℂ} (h : π x = τ (s, q)) :
    ∃ a : Upper π τ, a.1.2 = s ∧ lift_tube D T (a, q) = x := by
  obtain ⟨y, hy⟩ := D.surj (τ (s, 0))
  obtain ⟨c, hc, k⟩ := T.near x y s q h hy
  obtain ⟨y', hy', -, hw⟩ := D.move y c hc
  refine ⟨⟨(y', s), hy'.trans hy⟩, rfl, lift_eq D T _ h ?_⟩
  change ‖w x - w y'‖ ≤ 1 / 4 * ‖w y'‖
  have e : ‖w y'‖ = ‖w y‖ := by rw [hw, norm_mul, unit_norm hc, one_mul]
  rw [e, hw]
  exact k.trans (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))

theorem lift_range (x : X) : x ∈ Set.range (lift_tube D T) ↔ π x ∈ Set.range τ := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨_, (lift_foot D T p).symm⟩
  · rintro ⟨⟨s, q⟩, h⟩
    obtain ⟨a, -, e⟩ := lift_all D T h.symm
    exact ⟨_, e⟩

end Lift

end Chiral.Carrier
