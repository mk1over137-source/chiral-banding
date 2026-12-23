-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import Mathlib
public import ChiralBand.Law.PairLaw
public import ChiralBand.Law.Blend

@[expose] public section

/-! The joined spaces of a triple cover with a pair of functions and of its base.

`angle` : the value on the middle part and the value on a sheet lie in one half plane.
`twist` : the twist of the joined space, read off from the second function.
`fall` : the projection of the joined space of the cover to the joined space of the
base. It is a surjective local homeomorphism (`fall_sur`, `fall_loc`).
The signature law for a pair of functions is proved in `DuoLaw.lean`. -/

set_option backward.isDefEq.respectTransparency false

set_option linter.unusedSectionVars false

noncomputable section

namespace Chiral.Carrier

open Module TopologicalSpace Topology TauCeti ComplexConjugate

section Angle

theorem near_pos {η : ℂ} (h : ‖η‖ < 1) : 0 < (1 + η).re := by
  have := (abs_le.1 (Complex.abs_re_le_norm η)).1
  rw [Complex.add_re, Complex.one_re]
  linarith

/-- The value on a sheet. -/
def tone (r : Fin 3) (c : ℂ) : ℂ :=
  match r with
  | 0 => conj (c ^ 2)
  | 1 => c
  | 2 => -c

theorem tone_cont (r : Fin 3) : Continuous (tone r) := by
  match r with
  | 0 => exact Complex.continuous_conj.comp (continuous_pow 2)
  | 1 => exact continuous_id
  | 2 => exact continuous_neg

theorem tone_ne (r : Fin 3) {c : ℂ} (h : c ≠ 0) : tone r c ≠ 0 := by
  match r with
  | 0 => exact (map_ne_zero _).2 (pow_ne_zero 2 h)
  | 1 => exact h
  | 2 => exact neg_ne_zero.2 h

theorem tone_mul (r : Fin 3) {c : ℂ} (h : c ^ 3 = 1) (v : ℂ) : tone r (c * v) = c * tone r v := by
  match r with
  | 0 =>
    change conj ((c * v) ^ 2) = c * conj (v ^ 2)
    rw [mul_pow, map_mul, map_pow, unit_conj h]
  | 1 => rfl
  | 2 => exact (mul_neg _ _).symm

/-- The value on the middle part and the value on a sheet lie in one half plane. -/
theorem angle {a b v : ℂ} (ha : a ≠ 0) (h : ‖b - a‖ ≤ 1 / 4 * ‖a‖) {ρ : ℝ} (hρ : 0 < ρ)
    (hv : 3 < ‖v‖) (r : Fin 3) :
    0 < (conj (a ^ 2 * (leaf ((way a ^ 3)⁻¹) r v ^ 2 - 1)) * conj (tone r (ρ * v * b))).re := by
  have pa : 0 < ‖a‖ := norm_pos_iff.2 ha
  have pv : 0 < ‖v‖ := by linarith
  have nv : v ≠ 0 := norm_pos_iff.1 pv
  obtain ⟨ε, rfl⟩ : ∃ ε, b = a * (1 + ε) := ⟨b / a - 1, by field_simp; ring⟩
  have hε : ‖ε‖ ≤ 1 / 4 := by
    rw [show a * (1 + ε) - a = ε * a by ring, norm_mul] at h
    exact le_of_mul_le_mul_right h pa
  have iv : ‖v⁻¹‖ ≤ 1 / 3 := by
    rw [norm_inv, one_div]
    exact inv_anti₀ (by norm_num) hv.le
  rw [← map_mul, Complex.conj_re]
  have sq : a ^ 3 * (((way a ^ 3)⁻¹ : Circle) : ℂ) = ((‖a‖ ^ 3 : ℝ) : ℂ) := by
    have nz : ((way a : Circle) : ℂ) ≠ 0 := Circle.coe_ne_zero _
    have e : a ^ 3 = ((‖a‖ : ℂ) * way a) ^ 3 := by rw [way_mul]
    rw [Circle.coe_inv, Circle.coe_pow, e, mul_pow, Complex.ofReal_pow]
    exact mul_inv_cancel_right₀ (pow_ne_zero 3 nz) _
  -- The two sheets near the holes.
  have side (σ : ℝ) (hσ : |σ| = 1) :
      0 < (a ^ 2 * ((σ + (3 / 4 : ℝ) * ((way a ^ 3)⁻¹ : Circle) * v⁻¹) ^ 2 - 1) *
        (σ * (ρ * v * (a * (1 + ε))))).re := by
    set u : ℂ := (((way a ^ 3)⁻¹ : Circle) : ℂ) with hu
    have nu : ‖u‖ = 1 := Circle.norm_coe _
    have σσ : (σ : ℂ) * σ = 1 := by
      rw [← Complex.ofReal_mul, ← abs_mul_abs_self, hσ]
      norm_num
    let δ : ℂ := σ * (3 / 8 : ℝ) * u * v⁻¹
    have hδ : ‖δ‖ ≤ 1 / 8 := by
      rw [norm_mul, norm_mul, norm_mul, nu, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        hσ, Real.norm_of_nonneg (by norm_num)]
      linarith
    have e : a ^ 2 * ((σ + (3 / 4 : ℝ) * u * v⁻¹) ^ 2 - 1) * (σ * (ρ * v * (a * (1 + ε)))) =
        ((3 / 2 * ρ * ‖a‖ ^ 3 : ℝ) : ℂ) * (1 + (ε + δ + ε * δ)) := by
      have e₁ : ((3 / 2 * ρ * ‖a‖ ^ 3 : ℝ) : ℂ) = 3 / 2 * ρ * (a ^ 3 * u) := by
        rw [sq]
        push_cast
        ring
      rw [e₁]
      simp only [δ]
      push_cast
      linear_combination a ^ 3 * ρ * (1 + ε) * (v * σ + 3 / 2 * u * (v * v⁻¹)) * σσ +
        a ^ 3 * ρ * (1 + ε) * (3 / 2 * u + 9 / 16 * σ * u ^ 2 * v⁻¹) * mul_inv_cancel₀ nv
    rw [e, Complex.re_ofReal_mul]
    refine mul_pos (by positivity) (near_pos ?_)
    have := norm_add₃_le (a := ε) (b := δ) (c := ε * δ)
    rw [norm_mul ε δ] at this
    have := mul_le_mul hε hδ (norm_nonneg _) (by norm_num)
    linarith
  match r with
  | 0 =>
    change 0 < (a ^ 2 * (v ^ 2 - 1) * conj ((ρ * v * (a * (1 + ε))) ^ 2)).re
    let δ : ℂ := v⁻¹ * v⁻¹
    have hδ : ‖δ‖ ≤ 1 / 9 := by
      rw [norm_mul]
      have := mul_le_mul iv iv (norm_nonneg _) (by norm_num)
      linarith
    let γ : ℂ := conj (2 * ε + ε * ε)
    have hγ : ‖γ‖ ≤ 9 / 16 := by
      rw [Complex.norm_conj]
      have := norm_add_le (2 * ε) (ε * ε)
      rw [norm_mul, norm_mul, Complex.norm_ofNat] at this
      have := mul_le_mul hε hε (norm_nonneg _) (by norm_num)
      linarith
    have e : a ^ 2 * (v ^ 2 - 1) * conj ((ρ * v * (a * (1 + ε))) ^ 2) =
        ((ρ ^ 2 * (‖a‖ ^ 2) ^ 2 * (‖v‖ ^ 2) ^ 2 : ℝ) : ℂ) * (1 + (γ - δ - γ * δ)) := by
      have ea := Complex.mul_conj' a
      have ev := Complex.mul_conj' v
      push_cast
      rw [← ea, ← ev]
      simp only [γ, δ, map_pow, map_mul, map_add, map_one, Complex.conj_ofReal, map_ofNat]
      field_simp
      ring
    rw [e, Complex.re_ofReal_mul]
    refine mul_pos (by positivity) (near_pos ?_)
    have h₁ := norm_sub_le (γ - δ) (γ * δ)
    have h₂ := norm_sub_le γ δ
    rw [norm_mul γ δ] at h₁
    have := mul_le_mul hγ hδ (norm_nonneg _) (by norm_num)
    linarith
  | 1 =>
    have := side 1 (by norm_num)
    rwa [Complex.ofReal_one, one_mul] at this
  | 2 =>
    have := side (-1) (by norm_num)
    rwa [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul] at this

end Angle

variable {X Y S : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [TopologicalSpace S] [T2Space S] [CompactSpace S]
  {π : C(X, Y)} {z w : C(X, ℂ)} {τ : S × ℂ → Y}

/-- The zero set in the cover, projected to the zero set in the base. -/
def feet (π : C(X, Y)) (τ : S × ℂ → Y) : C(Upper π τ, S) :=
  ⟨fun a ↦ a.1.2, continuous_snd.comp continuous_subtypeVal⟩

theorem upper_compact (hτ : IsOpenEmbedding τ) : CompactSpace (Upper π τ) :=
  isCompact_iff_compactSpace.1 (isClosed_eq (π.continuous.comp continuous_fst)
    (hτ.continuous.comp (by fun_prop))).isCompact

section Spaces

variable (D : Duo π z w) (T : Tube π z w τ)

include D in
theorem feet_sur : Function.Surjective (feet π τ) := fun s ↦ by
  obtain ⟨y, hy⟩ := D.surj (τ (s, 0))
  exact ⟨⟨(y, s), hy⟩, rfl⟩

include D T in
/-- The twist of the joined space, read off from the second function. -/
theorem twist (hπ : IsLocalHomeomorph π) :
    ∃ U : C(S, Circle), ∀ a : Upper π τ, U (feet π τ a) = ((way (w a.1.1)) ^ 3)⁻¹ := by
  have q : IsQuotientMap (feet π τ) :=
    (foot_loc T hπ).isOpenMap.isQuotientMap (feet π τ).continuous (feet_sur D)
  have cw : Continuous fun a : Upper π τ ↦ w a.1.1 := by fun_prop
  have cw : Continuous fun a : Upper π τ ↦ way (w a.1.1) :=
    way_cont.comp_continuous cw (low_ne D T)
  have c₃ : Continuous fun c : Circle ↦ (c ^ 3)⁻¹ := by fun_prop
  let ψ : C(Upper π τ, Circle) := ⟨fun a ↦ ((way (w a.1.1)) ^ 3)⁻¹, c₃.comp cw⟩
  have same (a b : Upper π τ) (h : feet π τ a = feet π τ b) : ψ a = ψ b := by
    have h : a.1.2 = b.1.2 := h
    have e : π a.1.1 = π b.1.1 := by
      have ha : π a.1.1 = τ (a.1.2, 0) := a.2
      have hb : π b.1.1 = τ (b.1.2, 0) := b.2
      rw [ha, hb, h]
    obtain ⟨c, hc, -, k⟩ := D.orbit _ _ e
    have wc : way c ^ 3 = 1 := by
      have : way c ^ 3 = way (c ^ 3) := by
        rw [pow_succ, pow_two, pow_succ, pow_two,
          way_mul_way (mul_ne_zero (unit_ne hc) (unit_ne hc)) (unit_ne hc),
          way_mul_way (unit_ne hc) (unit_ne hc)]
      rw [this, hc]
      exact_mod_cast way_real one_pos
    change ((way (w a.1.1)) ^ 3)⁻¹ = ((way (w b.1.1)) ^ 3)⁻¹
    rw [k, way_mul_way (unit_ne hc) (low_ne D T a), mul_pow, wc, one_mul]
  exact ⟨q.lift ψ same, fun a ↦ DFunLike.congr_fun (q.lift_comp ψ same) a⟩

variable (hπ : IsLocalHomeomorph π) (U : C(S, Circle)) [CompactSpace (Upper π τ)]

/-- The twist upstairs. -/
abbrev Up : C(Upper π τ, Circle) := U.comp (feet π τ)

include hπ

theorem outer_up (x : X) : x ∈ outer (lift_tube D T) ↔ π x ∈ outer τ := by
  by_cases h : x ∈ Set.range (lift_tube D T)
  · obtain ⟨p, rfl⟩ := h
    rw [mem_outer (lift_open D T hπ).injective, lift_foot, mem_outer T.emb.injective]
  · exact iff_of_true (outer_off h) (outer_off (mt (lift_range D T x).2 h))

theorem spot_up (r : Fin 3) (x : X) :
    spot (lift_tube D T) (Up (π := π) (τ := τ) U) r x = spot τ U r (π x) := by
  by_cases h : x ∈ Set.range (lift_tube D T)
  · obtain ⟨⟨a, v⟩, rfl⟩ := h
    rw [spot_on (lift_open D T hπ), lift_foot, spot_on T.emb]
    rfl
  · rw [spot_off r h, spot_off r (mt (lift_range D T x).2 h)]

theorem join_up (x : X) (q : OnePoint ℂ) :
    (x, q) ∈ Join (lift_tube D T) (Up (π := π) (τ := τ) U) ↔ (π x, q) ∈ Join τ U := by
  constructor
  · rintro (⟨⟨a, q⟩, hq, e⟩ | h)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
      refine Or.inl ⟨(feet π τ a, q), hq, Prod.ext ?_ rfl⟩
      exact (lift_foot D T (a, pant (Up (π := π) (τ := τ) U a) q)).symm
    · obtain ⟨r, y, hy, e⟩ := Set.mem_iUnion.1 h
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
      exact Or.inr (Set.mem_iUnion.2 ⟨r, π y, (outer_up D T hπ y).1 hy,
        Prod.ext rfl (spot_up D T hπ U r y).symm⟩)
  · rintro (⟨⟨s, q⟩, hq, e⟩ | h)
    · obtain ⟨e, rfl⟩ := Prod.ext_iff.1 e
      obtain ⟨a, rfl, k⟩ := lift_all D T e.symm
      exact Or.inl ⟨(a, q), hq, Prod.ext k rfl⟩
    · obtain ⟨r, y, hy, e⟩ := Set.mem_iUnion.1 h
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      have e₁ : y = π x := e₁
      subst e₁
      exact Or.inr (Set.mem_iUnion.2 ⟨r, x, (outer_up D T hπ x).2 hy,
        Prod.ext rfl ((spot_up D T hπ U r x).trans e₂)⟩)

/-- The projection of the joined spaces. -/
def fall : C(Join (lift_tube D T) (Up (π := π) (τ := τ) U), Join τ U) :=
  ⟨fun p ↦ ⟨(π p.1.1, p.1.2), (join_up D T hπ U _ _).1 p.2⟩, by fun_prop⟩

theorem fall_loc : IsLocalHomeomorph (fall D T hπ U) := by
  let P := Function.Pullback π fun j : Join τ U ↦ j.1.1
  let h : Join (lift_tube D T) (Up (π := π) (τ := τ) U) ≃ₜ P :=
    { toFun := fun p ↦ ⟨(p.1.1, fall D T hπ U p), rfl⟩
      invFun := fun p ↦ ⟨(p.1.1, p.1.2.1.2), (join_up D T hπ U _ _).2 (by
        have e : π p.1.1 = p.1.2.1.1 := p.2
        rw [e]
        exact p.1.2.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext p.2 rfl)))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact (hπ.pullback_snd (g := fun j : Join τ U ↦ j.1.1) (by fun_prop)).comp h.isLocalHomeomorph

theorem fall_sur : Function.Surjective (fall D T hπ U) := by
  rintro ⟨⟨y, q⟩, h⟩
  obtain ⟨x, rfl⟩ := D.surj y
  exact ⟨⟨(x, q), (join_up D T hπ U _ _).2 h⟩, rfl⟩

theorem fall_core (p : hole (Upper π τ)) :
    fall D T hπ U (core_map _ _ p) = core_map τ U ⟨(feet π τ p.1.1, p.1.2), p.2⟩ :=
  Subtype.ext (Prod.ext (lift_foot D T _) rfl)

theorem fall_sheet (r : Fin 3) (x : Outer (lift_open D T hπ)) :
    fall D T hπ U (sheet_map (lift_open D T hπ) r x) =
      sheet_map T.emb r ⟨π x, (outer_up D T hπ x).1 x.2⟩ :=
  Subtype.ext (Prod.ext rfl (spot_up D T hπ U r x))

theorem core_back {p : Join (lift_tube D T) (Up (π := π) (τ := τ) U)}
    (h : fall D T hπ U p ∈ Set.range (core_map τ U)) : p ∈ Set.range (core_map _ _) := by
  obtain ⟨⟨⟨s, q⟩, hq⟩, e⟩ := h
  have e := congrArg Subtype.val e
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
  have e₁ : τ (s, pant (U s) q) = π p.1.1 := e₁
  obtain ⟨a, rfl, k⟩ := lift_all D T e₁.symm
  exact ⟨⟨(a, q), hq⟩, Subtype.ext (Prod.ext k e₂)⟩

theorem sheet_back {p : Join (lift_tube D T) (Up (π := π) (τ := τ) U)} {r : Fin 3}
    (h : fall D T hπ U p ∈ Set.range (sheet_map (U := U) T.emb r)) :
    p ∈ Set.range (sheet_map (lift_open D T hπ) r) := by
  obtain ⟨⟨y, hy⟩, e⟩ := h
  have e := congrArg Subtype.val e
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
  have e₁ : y = π p.1.1 := e₁
  subst e₁
  exact ⟨⟨p.1.1, (outer_up D T hπ _).2 hy⟩, Subtype.ext (Prod.ext rfl
    ((spot_up D T hπ U r _).trans e₂))⟩

end Spaces

end Chiral.Carrier
