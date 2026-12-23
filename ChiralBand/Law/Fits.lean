-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Law.Local

@[expose] public section

/-! All conditions of the signature law for the capped trace. -/

noncomputable section

namespace Chiral.Fit

open Topology LensTower LensTower.Cyclic FreePlug GlueCover DoubleCyl Chiral.Cap Chiral.Cap.Principal
  Chiral.Carrier Chiral.Generic Chiral.Begin Chiral.Column Chiral.Slab Chiral.Box

/-- Two functions of the same weight have a quotient on the base. -/
theorem quotient {M N : Type} [TopologicalSpace M] [TopologicalSpace N] {π : C(N, M)}
    {σ : Fin 3 → N → N} (T : Turns π σ) (sur : Function.Surjective π) {ω : ℂ} (h : ω ≠ 0) {z w : N → ℂ}
    (hz : ∀ j y, z (σ j y) = ω ^ (j : ℕ) * z y) (hw : ∀ j y, w (σ j y) = ω ^ (j : ℕ) * w y) :
    ∃ v : M → ℂ, ∀ y, v (π y) = z y / w y := by
  refine ⟨fun x ↦ z (Function.surjInv sur x) / w (Function.surjInv sur x), fun y ↦ ?_⟩
  obtain ⟨j, hj⟩ := T.all y _ (Function.surjInv_eq sur (π y)).symm
  simp only
  rw [← hj, hz, hw, mul_div_mul_left _ _ (pow_ne_zero _ h)]

theorem down_onto (R : SmoothData) {b : R.surgery.trace.W}
    (χ : FundamentalGroup R.surgery.trace.W b →* Deck) (hs : Function.Surjective χ) :
    Function.Surjective (projection R χ hs) := by
  intro x
  rcases split _ _ x with ⟨x, rfl⟩ | ⟨⟨i, x⟩, rfl⟩ | ⟨⟨i, x⟩, t, -, -, rfl⟩
  · obtain ⟨y, rfl⟩ := drop_onto R χ x
    exact ⟨left _ _ y, rfl⟩
  · obtain ⟨y, rfl⟩ := Quot.exists_rep x
    exact ⟨right _ _ (i, y), rfl⟩
  · obtain ⟨y, rfl⟩ := covering9.toIsQuotientMap.surjective x
    exact ⟨upper i y t, under i y t⟩

variable {R : SmoothData} {b : R.surgery.trace.W}
  {χ : FundamentalGroup R.surgery.trace.W b →* Deck} {hs : Function.Surjective χ}
  (S : Stage R χ hs)

theorem full_zero {η : ℂ} (h : η ^ 3 = 1) {z : Pl → ℂ} {p : Pl} : full η z p = 0 ↔ z p = 0 := by
  rw [full, mul_eq_zero, mul_eq_zero, or_iff_right (coef_ne h _ _), or_iff_right]
  exact Complex.ofReal_ne_zero.2 (gain_pos p).ne'

/-- Points of the domain with a large clock. -/
theorem near_chart {p : Pl} (hp : p ∈ Dom) (l : 1 / 64 ≤ clock p) :
    ∀ᶠ r in 𝓝 p, r ∈ Dom ∧ 1 / 128 ≤ clock r := by
  filter_upwards [Dom.open.mem_nhds hp, (isOpen_lt continuous_const clock_cont).mem_nhds
    (show 1 / 128 < clock p by linarith)] with r a b
  exact ⟨a, le_of_lt b⟩

variable {S} in
theorem turn_wall (o : IsOpenEmbedding (slab S)) {v : Chiral.Cap.Base R → ℂ}
    (hv : ∀ y, v (projection R χ hs y) = zed S y / wye S y) {y : Top R χ hs} (e : zed S y = 0)
    {p : S.F × Sph} (hp : crust (slab S) (p, 0) = projection R χ hs y) :
    wye S y ≠ 0 ∧ ∀ᶠ x in 𝓝 (projection R χ hs y),
      Fits (Caps (both (bottom R.surgery.trace))) (turnover (crust (slab S))) x ∧
        v (turnover (crust (slab S)) x) = v x := by
  obtain ⟨i, x, t, ht, rfl, a, q, hq, hx⟩ := zero_wall S e hp
  constructor
  · rw [zed_slow S i x (by rw [ht]; norm_num) (by rw [ht]; norm_num)] at e
    rw [wye_slow S i x (by rw [ht]; norm_num) (by rw [ht]; norm_num)]
    intro k
    rcases (S.N i).apart (spot x) (spot_ne x) with l | l
    · exact l ((S.c i).map_eq_zero_iff.1 e)
    · exact l ((S.c i).map_eq_zero_iff.1 k)
  · have m : projection R χ hs (upper i x t) ∈ zone S i := by
      rw [under, hx]
      exact zone_mem S hq (by rw [ht]; norm_num) (by rw [ht]; norm_num)
    filter_upwards [(zone_open S o i).mem_nhds m] with y hy
    refine ⟨flip_fits S o hy, ?_⟩
    obtain ⟨a, q, t, hq, t0, t1, rfl⟩ := zone_out S hy
    obtain ⟨x, hx⟩ := covering9.toIsQuotientMap.surjective (S.j i (a, q))
    have hx : q9 x = S.j i (a, q) := hx
    let t' : unitInterval := ⟨1 / 4 - t, by linarith, by linarith⟩
    have h0 : 1 / 16 ≤ (t' : ℝ) := by change 1 / 16 ≤ 1 / 4 - (t : ℝ); linarith
    have h1 : (t' : ℝ) ≤ 1 / 4 := by change 1 / 4 - (t : ℝ) ≤ 1 / 4; linarith
    rw [flip_late S i hq (by linarith) (by linarith) (t' := t') rfl, ← hx, ← under (χ := χ) (hs := hs),
      ← under (χ := χ) (hs := hs), hv, hv,
      zed_slow S i x h0 h1, wye_slow S i x h0 h1, zed_slow S i x t0.le (by linarith),
      wye_slow S i x t0.le (by linarith)]

variable {S} in
theorem reg_chart {v : Chiral.Cap.Base R → ℂ}
    (hv : ∀ y, v (projection R χ hs y) = zed S y / wye S y) {i : Fin 2} {p : Pl} (hp : p ∈ Dom)
    (l : 1 / 64 ≤ clock p) (e : zed S (high3 (both (ends R χ hs)) i p) = 0)
    (e' : wye S (high3 (both (ends R χ hs)) i p) ≠ 0) :
    ContDiffAt ℝ 1 (v ∘ low9 (both (bottom R.surgery.trace)) i) p ∧
      Function.Surjective (fderiv ℝ (v ∘ low9 (both (bottom R.surgery.trace)) i) p) := by
  rw [zed_chart S i hp (by linarith), (S.c i).map_eq_zero_iff, full_zero S.root.pow_eq_one] at e
  rw [wye_chart S i hp (by linarith), Ne, (S.c i).map_eq_zero_iff, full_zero (sq_root S.root)] at e'
  obtain ⟨sm, on⟩ := rate_reg S.root (S.N i) hp e e'
  have k : v ∘ low9 (both (bottom R.surgery.trace)) i =ᶠ[𝓝 p] S.c i ∘ rate S.ω (S.z i) (S.w i) := by
    filter_upwards [near_chart hp l] with r hr
    rw [Function.comp_apply, Function.comp_apply, ← high_under (χ := χ) (hs := hs) i hr.1, hv,
      zed_chart S i hr.1 hr.2, wye_chart S i hr.1 hr.2, div_map (S.cm i)]
    exact congrArg (S.c i) (rate_eq _ _ _)
  refine ⟨((S.c i).contDiff.contDiffAt.comp p sm).congr_of_eventuallyEq k, ?_⟩
  rw [k.fderiv_eq, (S.c i).comp_fderiv]
  exact (S.c i).surjective.comp on

theorem twin_chart {i : Fin 2} {p : Pl} (hp : p ∈ Dom)
    (l : 1 / 64 ≤ clock p) (e : zed S (high3 (both (ends R χ hs)) i p) = 0)
    (e' : wye S (high3 (both (ends R χ hs)) i p) = 0) :
    ContDiffAt ℝ 1 (fun t ↦ (zed S (high3 (both (ends R χ hs)) i t),
        wye S (high3 (both (ends R χ hs)) i t))) p ∧
      Function.Bijective (fderiv ℝ (fun t ↦ (zed S (high3 (both (ends R χ hs)) i t),
        wye S (high3 (both (ends R χ hs)) i t))) p) := by
  rw [zed_chart S i hp (by linarith), (S.c i).map_eq_zero_iff, full_zero S.root.pow_eq_one] at e
  rw [wye_chart S i hp (by linarith), (S.c i).map_eq_zero_iff, full_zero (sq_root S.root)] at e'
  obtain ⟨s1, s2, inj⟩ := full_twin S.root (S.N i) hp e e'
  have k : (fun t ↦ (zed S (high3 (both (ends R χ hs)) i t), wye S (high3 (both (ends R χ hs)) i t)))
      =ᶠ[𝓝 p] fun t ↦ (S.c i (full S.ω (S.z i) t), S.c i (full (S.ω ^ 2) (S.w i) t)) := by
    filter_upwards [near_chart hp l] with r hr
    rw [zed_chart S i hr.1 hr.2, wye_chart S i hr.1 hr.2]
  have c1 := (S.c i).contDiff.contDiffAt.comp p s1
  have c2 := (S.c i).contDiff.contDiffAt.comp p s2
  refine ⟨(c1.prodMk c2).congr_of_eventuallyEq k, ?_⟩
  rw [k.fderiv_eq]
  have d := (c1.differentiableAt one_ne_zero).hasFDerivAt.prodMk (c2.differentiableAt one_ne_zero).hasFDerivAt
  have d' := d.fderiv
  rw [show fderiv ℝ (fun t ↦ (S.c i (full S.ω (S.z i) t), S.c i (full (S.ω ^ 2) (S.w i) t))) p = _ from d']
  have j : Function.Injective ((fderiv ℝ (S.c i ∘ full S.ω (S.z i)) p).prod
      (fderiv ℝ (S.c i ∘ full (S.ω ^ 2) (S.w i)) p)) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    obtain ⟨h1, h2⟩ := Prod.mk.inj hx
    rw [(S.c i).comp_fderiv] at h1 h2
    exact inj x ((S.c i).map_eq_zero_iff.1 h1) ((S.c i).map_eq_zero_iff.1 h2)
  exact ⟨j, LinearMap.surjective_of_injective (f := (_ : Pl →L[ℝ] ℂ × ℂ).toLinearMap) j⟩

/-- Every condition of the signature law on the outside of the region. -/
theorem local_side (H : Domains) [ChartedSpace E4 (Chiral.Cap.Base R)] : ∃ v : Chiral.Cap.Base R → ℂ,
    Side (projection R χ hs) (crust (slab S)) (rest (slab S)) (turns R χ hs) S.ω
      (Caps (both (bottom R.surgery.trace))) (zed S) (wye S) v := by
  have := baseHaus R
  have o := open_slab H (slab_cont S) (slab_inj S)
  have k := open_crust H (slab_cont S) (slab_inj S)
  have W := wall o k
  obtain ⟨v, hv⟩ := quotient (turns_ok R χ hs) (down_onto R χ hs) (S.root.ne_zero (by decide))
    (zed_turn S) (wye_turn S)
  refine ⟨v, ?_⟩
  exact {
    soft := Caps.soft _ H
    surj := down_onto R χ hs
    turns := turns_ok R χ hs
    root := S.root
    turn_z := zed_turn S
    turn_w := wye_turn S
    quot := hv
    reg := fun y hy e e' ↦ by
      have out : projection R χ hs y ∉ core (slab S) := by
        rcases hy with h | ⟨p, h⟩
        · exact fun k ↦ Set.disjoint_left.1 W.apart k h
        · exact h ▸ wall_out S p
      obtain ⟨i, p, hp, l, rfl⟩ := zero_out S e out
      exact ⟨_, p, ⟨i, rfl, hp⟩, (high_under i hp).symm, reg_chart hv hp l e e'⟩
    wall := fun y p h e ↦ turn_wall o hv e h
    twin := fun y hy e e' ↦ by
      obtain ⟨i, p, hp, l, rfl⟩ := zero_out S e fun k ↦ Set.disjoint_left.1 W.apart k hy
      refine ⟨_, p, high3 (both (ends R χ hs)) i, ⟨i, rfl, hp⟩, rfl, ?_, twin_chart S hp l e e'⟩
      filter_upwards [Dom.open.mem_nhds hp] with r hr
      exact ⟨(high3_cont _ i).continuousAt (Dom.open.mem_nhds hr), high_under i hr⟩ }

theorem sheets (H : Domains) [ChartedSpace E4 (Chiral.Cap.Base R)] :
    Sheets (projection R χ hs) (core (slab S) ∪ Set.range (crust (slab S))) :=
  slab_sheets (turns_ok R χ hs) (down_onto R χ hs) (open_slab H (slab_cont S) (slab_inj S))
    (lift_cont S) (lift_slab S)

end Chiral.Fit
