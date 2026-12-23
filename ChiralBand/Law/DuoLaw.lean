-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import Mathlib
public import ChiralBand.Law.PairJoin

@[expose] public section

/-! The signature law for a triple cover with a pair of functions. -/

set_option backward.isDefEq.respectTransparency false

set_option linter.unusedSectionVars false

noncomputable section

namespace Chiral.Carrier

open Module TopologicalSpace Topology TauCeti ComplexConjugate

section Tone

variable {X Y S : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [TopologicalSpace S] [T2Space S] [CompactSpace S]
  {π : C(X, Y)} {z w : C(X, ℂ)} {τ : S × ℂ → Y}
  (D : Duo π z w) (T : Tube π z w τ) (hπ : IsLocalHomeomorph π) (U : C(S, Circle))
  [CompactSpace (Upper π τ)]

/-- The number of a point of the sphere, zero at infinity. -/
def num : OnePoint ℂ → ℂ := Function.extend ((↑) : ℂ → OnePoint ℂ) id 0

theorem num_coe (q : ℂ) : num q = q := OnePoint.coe_injective.extend_apply _ _ _

/-- The value of the second function at the foot of the tube. -/
def root (D : Duo π z w) (T : Tube π z w τ) : X → ℂ :=
  Function.extend (lift_tube D T) (fun p ↦ w p.1.1.1) 0

include hπ in
theorem root_on (p : Upper π τ × ℂ) : root D T (lift_tube D T p) = w p.1.1.1 :=
  (lift_open D T hπ).injective.extend_apply _ _ _

/-- The local functions on the joined cover. -/
def local_tone (i : Option (Fin 3)) (p : Join (lift_tube D T) (Up (π := π) (τ := τ) U)) : ℂ :=
  match i with
  | none => conj (root D T p.1.1 ^ 2 * (num p.1.2 ^ 2 - 1))
  | some r => tone r (z p.1.1)

include hπ in
theorem mid_on (p : hole (Upper π τ)) : local_tone D T U none (core_map _ _ p) =
    conj (w p.1.1.1.1 ^ 2 * (p.1.2 ^ 2 - 1)) := by
  change conj (root D T (lift_tube D T _) ^ 2 * (num (p.1.2 : OnePoint ℂ) ^ 2 - 1)) = _
  rw [root_on D T hπ, num_coe]

theorem hole_ne {q : ℂ} (h : q ∈ Holes) : q ^ 2 - 1 ≠ 0 := by
  rw [show q ^ 2 - 1 = (q - 1) * (q - -1) by ring]
  exact mul_ne_zero (sub_ne_zero.2 h.1) (sub_ne_zero.2 h.2)

include T in
theorem out_ne {x : X} (h : π x ∈ outer τ) : z x ≠ 0 := by
  by_cases k : π x ∈ Set.range τ
  · obtain ⟨⟨s, q⟩, e⟩ := k
    rw [← e, mem_outer T.emb.injective] at h
    obtain ⟨hw, r, hr, k⟩ := T.ray x s q e.symm
    have : q ≠ 0 := norm_pos_iff.1 (lt_trans (by norm_num) h)
    rw [k]
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') this) hw
  · exact T.off x k

theorem self_pos {c : ℂ} (h : c ≠ 0) : 0 < (c * conj c).re := by
  rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  exact pow_pos (norm_pos_iff.2 h) 2

/-- The parts of the joined space. -/
def part (hτ : IsOpenEmbedding τ) (U : C(S, Circle)) (i : Option (Fin 3)) : Set (Join τ U) :=
  match i with
  | none => Set.range (core_map τ U)
  | some r => Set.range (sheet_map (U := U) hτ r)

/-- Two points over each other turn together. -/
theorem local_turn (i : Option (Fin 3)) {p p' : Join (lift_tube D T) (Up (π := π) (τ := τ) U)}
    (hp : fall D T hπ U p ∈ part T.emb U i) (e : fall D T hπ U p = fall D T hπ U p') {c : ℂ}
    (hc : c ^ 3 = 1) (hz : z p'.1.1 = c * z p.1.1) (hw : w p'.1.1 = c * w p.1.1) :
    local_tone D T U i p' = c * local_tone D T U i p := by
  match i with
  | some r =>
    change tone r _ = c * tone r _
    rw [hz, tone_mul r hc]
  | none =>
    obtain ⟨⟨⟨a, q⟩, hq⟩, rfl⟩ := core_back D T hπ U hp
    obtain ⟨⟨⟨a', q'⟩, hq'⟩, rfl⟩ := core_back D T hπ U (e ▸ hp)
    rw [mid_on D T hπ U, mid_on D T hπ U]
    rw [fall_core, fall_core] at e
    have e := (core_open (U := U) T.emb).injective e
    have e₁ : a.1.2 = a'.1.2 := congrArg (fun p : hole S ↦ p.1.1) e
    have e₂ : q = q' := congrArg (fun p : hole S ↦ p.1.2) e
    subst e₂
    have ha : π a.1.1 = π a'.1.1 := by
      have h : π a.1.1 = τ (a.1.2, 0) := a.2
      have h' : π a'.1.1 = τ (a'.1.2, 0) := a'.2
      rw [h, h', e₁]
    obtain ⟨b, hb, -, k⟩ := D.orbit _ _ ha
    have nz := low_ne D T a
    have pos := norm_pos_iff.2 nz
    let v := pant (Up (π := π) (τ := τ) U a) q
    let v' := pant (Up (π := π) (τ := τ) U a') q
    have n := lift_near D T (a, v)
    have n' := lift_near D T (a', v')
    have hw : w (lift_tube D T (a', v')) = c * w (lift_tube D T (a, v)) := hw
    have hw' : w a'.1.1 = c * w a.1.1 := by
      have same : ‖w a'.1.1‖ = ‖w a.1.1‖ := by rw [k, norm_mul, unit_norm hb, one_mul]
      have small : ‖b * c⁻¹ - 1‖ * ‖w a.1.1‖ ≤ 1 / 2 * ‖w a.1.1‖ := by
        have h₁ : ‖(b * c⁻¹ - 1) * w a.1.1‖ = ‖w a'.1.1 - c * w a.1.1‖ := by
          have : w a'.1.1 - c * w a.1.1 = c * ((b * c⁻¹ - 1) * w a.1.1) := by
            rw [k]
            field_simp [unit_ne hc]
          rw [this, norm_mul c, unit_norm hc, one_mul]
        rw [← norm_mul, h₁]
        have h₂ := norm_sub_le_norm_sub_add_norm_sub (w a'.1.1) (w (lift_tube D T (a', v')))
          (c * w a.1.1)
        have h₃ : ‖w (lift_tube D T (a', v')) - c * w a.1.1‖ =
            ‖w (lift_tube D T (a, v)) - w a.1.1‖ := by
          rw [hw, ← mul_sub, norm_mul, unit_norm hc, one_mul]
        rw [h₃, norm_sub_rev (w a'.1.1) (w (lift_tube D T (a', v')))] at h₂
        change ‖_ - w a'.1.1‖ ≤ _ * ‖w a'.1.1‖ at n'
        change ‖_ - w a.1.1‖ ≤ _ * ‖w a.1.1‖ at n
        rw [same] at n'
        linarith
      have one := unit_one (c := b * c⁻¹) (by rw [mul_pow, hb, unit_inv hc, one_mul])
        ((le_of_mul_le_mul_right small pos).trans (by norm_num))
      rw [k, (mul_inv_eq_one₀ (unit_ne hc)).1 one]
    change conj (w a'.1.1 ^ 2 * (q ^ 2 - 1)) = c * conj (w a.1.1 ^ 2 * (q ^ 2 - 1))
    rw [hw', mul_pow, mul_assoc, map_mul, map_pow, unit_conj hc]

open Classical in
/-- A direction that all local values at a point agree with. -/
def lead (p : Join (lift_tube D T) (Up (π := π) (τ := τ) U)) : ℂ :=
  if h : ∃ r, fall D T hπ U p ∈ part T.emb U (some r) then local_tone D T U (some h.choose) p
  else local_tone D T U none p

theorem lead_some {p : Join (lift_tube D T) (Up (π := π) (τ := τ) U)} {r : Fin 3}
    (h : fall D T hπ U p ∈ part T.emb U (some r)) :
    lead D T hπ U p = local_tone D T U (some r) p := by
  have ex : ∃ r, fall D T hπ U p ∈ part T.emb U (some r) := ⟨r, h⟩
  have e : ex.choose = r := by
    obtain ⟨k, hk⟩ := ex.choose_spec
    obtain ⟨l, hl⟩ := h
    exact sheet_disj T.emb (hk.trans hl.symm)
  rw [lead, dite_eq_left ex, e]

theorem lead_pos (hU : ∀ a : Upper π τ, U (feet π τ a) = ((way (w a.1.1)) ^ 3)⁻¹)
    (i : Option (Fin 3)) (p : Join (lift_tube D T) (Up (π := π) (τ := τ) U))
    (h : fall D T hπ U p ∈ part T.emb U i) :
    0 < (local_tone D T U i p * conj (lead D T hπ U p)).re := by
  match i with
  | some r =>
    rw [lead_some D T hπ U h]
    refine self_pos (tone_ne r (out_ne T ?_))
    obtain ⟨k, hk⟩ := h
    have : (k : Y) = π p.1.1 := congrArg (fun z : Join τ U ↦ z.1.1) hk
    exact this ▸ k.2
  | none =>
    obtain ⟨⟨⟨a, q⟩, hq⟩, rfl⟩ := core_back D T hπ U h
    by_cases ex : ∃ r, fall D T hπ U (core_map _ _ ⟨(a, q), hq⟩) ∈ part T.emb U (some r)
    · obtain ⟨r, hr⟩ := ex
      rw [lead_some D T hπ U hr, mid_on D T hπ U]
      obtain ⟨k, hk⟩ := sheet_back D T hπ U hr
      let v := pant (Up (π := π) (τ := τ) U a) q
      have e₁ : (k : X) = lift_tube D T (a, v) := congrArg (fun z : Join _ _ ↦ z.1.1) hk
      have hv : 3 < ‖v‖ := by
        have := k.2
        change (k : X) ∈ outer _ at this
        rwa [e₁, mem_outer (lift_open D T hπ).injective] at this
      have e₂ : spot (lift_tube D T) (Up (π := π) (τ := τ) U) r k = q :=
        congrArg (fun z : Join _ _ ↦ z.1.2) hk
      rw [e₁, spot_on (lift_open D T hπ)] at e₂
      have e₂ := OnePoint.coe_injective e₂
      have hUa : Up (π := π) (τ := τ) U a = ((way (w a.1.1)) ^ 3)⁻¹ := hU a
      rw [hUa] at e₂
      obtain ⟨-, ρ, hρ, hz⟩ := T.ray _ _ _ (lift_foot D T (a, v))
      have key := angle (low_ne D T a) (lift_near D T (a, v)) hρ hv r
      rw [e₂, ← hz] at key
      exact key
    · rw [lead, dite_eq_right ex, mid_on D T hπ U]
      exact self_pos ((map_ne_zero _).2 (mul_ne_zero (pow_ne_zero 2 (low_ne D T a)) (hole_ne hq)))

theorem local_cont (i : Option (Fin 3)) (p : Join (lift_tube D T) (Up (π := π) (τ := τ) U))
    (h : fall D T hπ U p ∈ part T.emb U i) : ContinuousAt (local_tone D T U i) p := by
  match i with
  | some r =>
    have : Continuous fun p : Join (lift_tube D T) (Up (π := π) (τ := τ) U) ↦ z p.1.1 := by fun_prop
    exact ((tone_cont r).comp this).continuousAt
  | none =>
    obtain ⟨a, rfl⟩ := core_back D T hπ U h
    refine ((core_open (U := Up (π := π) (τ := τ) U)
      (lift_open D T hπ)).continuousAt_iff (g := local_tone D T U none)).1 ?_
    have e : local_tone D T U none ∘ core_map _ _ = fun p : hole (Upper π τ) ↦
        conj (w p.1.1.1.1 ^ 2 * (p.1.2 ^ 2 - 1)) := funext (mid_on D T hπ U)
    rw [e]
    have c : Continuous fun p : hole (Upper π τ) ↦ w p.1.1.1.1 := by fun_prop
    have d : Continuous fun p : hole (Upper π τ) ↦ p.1.2 := by fun_prop
    exact (Complex.continuous_conj.comp ((c.pow 2).mul ((d.pow 2).sub continuous_const))).continuousAt

/-- The joined cover is pulled back from cubing on the circle. -/
theorem joined_cube (hU : ∀ a : Upper π τ, U (feet π τ a) = ((way (w a.1.1)) ^ 3)⁻¹) :
    ∃ (θ : C(Join τ U, Circle)) (φ : C(Join (lift_tube D T) (Up (π := π) (τ := τ) U), Circle)),
      Cube θ (fall D T hπ U) φ := by
  have : CompactSpace (Join τ U) := isCompact_iff_compactSpace.1 (join_compact T.emb)
  obtain ⟨ρ, mem, cont, ne⟩ := blend (fall D T hπ U) (part T.emb U) (fun i ↦ by
      match i with
      | none => exact (core_open T.emb).isOpen_range
      | some r => exact (sheet_open T.emb r).isOpen_range) (fun p ↦ by
      obtain ⟨k, hk⟩ | ⟨k, hk⟩ := join_all T.emb p
      · exact ⟨none, k, hk⟩
      · exact ⟨some k.2, k.1, hk⟩)
    (local_tone D T U) (local_cont D T hπ U) (lead D T hπ U) (lead_pos D T hπ U hU)
  let s : C(Join (lift_tube D T) (Up (π := π) (τ := τ) U), ℂ) := ⟨_, cont⟩
  have turn {p p'} (e : fall D T hπ U p = fall D T hπ U p') {c : ℂ} (hc : c ^ 3 = 1)
      (hz : z p'.1.1 = c * z p.1.1) (hw : w p'.1.1 = c * w p.1.1) : s p' = c * s p := by
    change ∑ i, (ρ i (fall D T hπ U p') : ℂ) * local_tone D T U i p' =
      c * ∑ i, (ρ i (fall D T hπ U p) : ℂ) * local_tone D T U i p
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← e, mul_left_comm]
    by_cases h : ρ i (fall D T hπ U p) = 0
    · rw [h, Complex.ofReal_zero, zero_mul, zero_mul]
    · rw [local_turn D T hπ U i (mem i _ h) e hc hz hw]
  have below {p p'} (e : fall D T hπ U p = fall D T hπ U p') : π p.1.1 = π p'.1.1 :=
    congrArg (fun z : Join τ U ↦ z.1.1) e
  obtain ⟨θ, h⟩ := cube_of (fall_loc D T hπ U) (fall_sur D T hπ U) s ne (fun p c hc ↦ by
      obtain ⟨y, hy, hz, hw⟩ := D.move p.1.1 c hc
      have e : fall D T hπ U ⟨(y, p.1.2), (join_up D T hπ U _ _).2 (by
          rw [hy]; exact (join_up D T hπ U _ _).1 p.2)⟩ = fall D T hπ U p :=
        Subtype.ext (Prod.ext hy rfl)
      exact ⟨_, e, turn e.symm hc hz hw⟩) (fun p p' e ↦ by
      obtain ⟨c, hc, hz, hw⟩ := D.orbit _ _ (below e)
      exact ⟨c, hc, turn e hc hz hw⟩) (fun p p' e k ↦ by
      obtain ⟨c, hc, hz, hw⟩ := D.orbit _ _ (below e)
      have t := turn e hc hz hw
      rw [← k] at t
      have one : c = 1 := (mul_eq_right₀ (ne p)).1 t.symm
      rw [one, one_mul] at hz hw
      have e₂ : p.1.2 = p'.1.2 := congrArg (fun z : Join τ U ↦ z.1.2) e
      exact Subtype.ext (Prod.ext (D.one _ _ (below e) hz.symm hw.symm) e₂))
  exact ⟨θ, _, h⟩

end Tone

variable {X Y S E V : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [ChartedSpace E X] [ChartedSpace E Y] [ChartedSpace V S] [ChartedSpace E (S × ℂ)] {n : ℕ}
  {π : C(X, Y)} {z w : C(X, ℂ)} {τ : S × ℂ → Y}

section Square

variable {A B C C' : Type} [TopologicalSpace A] [T2Space A] [TopologicalSpace B] [T2Space B]
  [TopologicalSpace C] [T2Space C] [TopologicalSpace C'] [T2Space C']
  [ChartedSpace E A] [ChartedSpace E B] [ChartedSpace E C] [ChartedSpace E C']

/-- Restricting a lifted orientation is lifting a restricted one. -/
theorem square {d : C → C'} (hd : IsLocalHomeomorph d) {i : A → C} (hi : IsOpenEmbedding i)
    {j : B → C'} (hj : IsOpenEmbedding j) {g : A → B} (hg : IsLocalHomeomorph g)
    (e : d ∘ i = j ∘ g) (u : HomologicalOrientation C' E n) :
    (raise hd u).comap hi = raise hg (u.comap hj) := by
  rw [← raise_eq hi, raise_raise, raise_congr _ (hj.isLocalHomeomorph.comp hg) e,
    ← raise_raise hg hj.isLocalHomeomorph, raise_eq hj]

end Square

/-- The lifted orientation of the joined cover fits the lifted orientation of the cover. -/
theorem trio_up (D : Duo π z w) (T : Tube π z w τ) (hπ : IsLocalHomeomorph π)
    [CompactSpace (Upper π τ)] (U : C(S, Circle)) [ChartedSpace V (Upper π τ)]
    [ChartedSpace E (Upper π τ × ℂ)] [ChartedSpace E (Join τ U)]
    [ChartedSpace E (Join (lift_tube D T) (Up (π := π) (τ := τ) U))]
    {o : HomologicalOrientation Y E n} {u : HomologicalOrientation (Join τ U) E n}
    (hu : Trio T.emb o u) :
    Trio (lift_open D T hπ) (raise hπ o) (raise (fall_loc D T hπ U) u) := by
  constructor
  · let f : Upper π τ × ℂ → S × ℂ := Prod.map (feet π τ) id
    have hf : IsLocalHomeomorph f := (foot_loc T hπ).prodMap IsOpenEmbedding.id.isLocalHomeomorph
    let g : hole (Upper π τ) → hole S := fun p ↦ ⟨f p, p.2⟩
    have hg : IsLocalHomeomorph g :=
      IsLocalHomeomorph.of_comp (g := within (hole S))
        (hf.comp (within_open (hole (Upper π τ))).isLocalHomeomorph)
        (within_open _).isLocalHomeomorph ((hf.continuous.comp continuous_subtypeVal).subtype_mk _)
    rw [square _ _ (core_open T.emb) hg (funext (fall_core D T hπ U)), hu.mid,
      square _ _ T.emb hf (funext (lift_foot D T))]
    exact (square hf (within_open (hole (Upper π τ))) (within_open (hole S)) hg rfl _).symm
  · intro r
    let g : Outer (lift_open D T hπ) → Outer T.emb := fun x ↦ ⟨π x, (outer_up D T hπ x).1 x.2⟩
    have hg : IsLocalHomeomorph g :=
      IsLocalHomeomorph.of_comp (g := within (Outer T.emb))
        (hπ.comp (within_open (Outer (lift_open D T hπ))).isLocalHomeomorph)
        (within_open _).isLocalHomeomorph ((hπ.continuous.comp continuous_subtypeVal).subtype_mk _)
    rw [square _ _ (sheet_open T.emb r) hg (funext (fall_sheet D T hπ U r)), hu.top]
    exact (square hπ (within_open (Outer (lift_open D T hπ))) (within_open (Outer T.emb)) hg
      rfl _).symm

/-- **The signature law with a pair of functions.** -/
theorem Duo.law (D : Duo π z w) (T : Tube π z w τ) (hπ : IsLocalHomeomorph π)
    (o : HomologicalOrientation Y E n) (hn : finrank ℝ E = n) (hV : finrank ℝ V + 2 = n)
    {p : ℕ} (hp : p + p = n) (ep : Even p) :
    Chiral.Level.total (inter (raise hπ o) hn hp) = 3 * Chiral.Level.total (inter o hn hp) := by
  have := upper_compact (π := π) T.emb
  obtain ⟨U, hU⟩ := twist D T hπ
  let _ : ChartedSpace V (Upper π τ) := charts (foot_loc T hπ)
  let _ : ChartedSpace E (Upper π τ × ℂ) :=
    charts ((foot_loc T hπ).prodMap IsOpenEmbedding.id.isLocalHomeomorph)
  obtain ⟨_, u, hu⟩ := join (U := U) T.emb hV o
  let _ : ChartedSpace E (Join (lift_tube D T) (Up (π := π) (τ := τ) U)) :=
    charts (fall_loc D T hπ U)
  have T' := trio_up (V := V) D T hπ U hu
  have : CompactSpace (Join τ U) := isCompact_iff_compactSpace.1 (join_compact T.emb)
  have : CompactSpace (Join (lift_tube D T) (Up (π := π) (τ := τ) U)) :=
    isCompact_iff_compactSpace.1 (join_compact (lift_open D T hπ))
  obtain ⟨θ, φ, c⟩ := joined_cube D T hπ U hU
  have a := circle u _ hn c (raise_lifted (fall_loc D T hπ U) u) hp ep
  have b := hu.law T.emb o hn hV hp ep
  have d := T'.law (lift_open D T hπ) (raise hπ o) hn hV hp ep
  linarith

end Chiral.Carrier
