-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Law.Stage
public import ChiralBand.Law.Reg

@[expose] public section

/-! The two sections on the capped cover, and where the first one vanishes. -/

noncomputable section

namespace Chiral.Fit

open Topology LensTower LensTower.Cyclic FreePlug GlueCover DoubleCyl Chiral.Cap Chiral.Cap.Principal
  Chiral.Carrier Chiral.Generic Chiral.Begin
open scoped unitInterval

/-- The level in a double mapping cylinder. -/
def lev {A B L : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace L]
    (f : C(L, A)) (g : C(L, B)) : D f g → ℝ :=
  Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 1) fun z ↦ ((z.2 : I) : ℝ))

section Lev

variable {A B L : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace L]
  (f : C(L, A)) (g : C(L, B))

theorem lev_left (x : A) : lev f g (left f g x) = 0 := rfl
theorem lev_right (x : B) : lev f g (right f g x) = 1 := rfl

theorem lev_mid (l : L) (t : I) : lev f g (mid f g (l, t)) = t := by
  rcases eq_or_ne t 0 with rfl | h0
  · rw [mid_zero]; rfl
  rcases eq_or_ne t 1 with rfl | h1
  · rw [mid_one]; rfl
  · exact congrArg (lev f g) (mid_center f g l ⟨t, unitInterval.pos_iff_ne_zero.2 h0, unitInterval.lt_one_iff_ne_one.2 h1⟩)

theorem mid_inj {l l' : L} {t t' : I} (h0 : 0 < t) (h1 : t < 1)
    (e : mid f g (l, t) = mid f g (l', t')) : l = l' ∧ t = t' := by
  have k := congrArg (lev f g) e
  rw [lev_mid, lev_mid] at k
  obtain rfl : t = t' := Subtype.ext k
  have a := mid_center f g l ⟨t, h0, h1⟩
  have b := mid_center f g l' ⟨t, h0, h1⟩
  exact ⟨(Prod.mk.inj (Sum.inr.inj (Sum.inr.inj (a.symm.trans (e.trans b))))).1, rfl⟩

theorem split (y : D f g) : (∃ a, y = left f g a) ∨ (∃ a, y = right f g a) ∨
    ∃ l, ∃ t : I, 0 < t ∧ t < 1 ∧ y = mid f g (l, t) :=
  DoubleCyl.cases (P := fun y ↦ (∃ a, y = left f g a) ∨ (∃ a, y = right f g a) ∨
    ∃ l, ∃ t : I, 0 < t ∧ t < 1 ∧ y = mid f g (l, t)) f g y (fun a ↦ .inl ⟨a, rfl⟩)
    (fun a ↦ .inr (.inl ⟨a, rfl⟩))
    fun l t ↦ .inr (.inr ⟨l, t, t.2.1, t.2.2, (mid_center f g l t).symm⟩)

end Lev

theorem sq_root {ω : ℂ} (h : IsPrimitiveRoot ω 3) : (ω ^ 2) ^ 3 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, h.pow_eq_one, one_pow]

variable {R : SmoothData} {b : R.surgery.trace.W}
  {χ : FundamentalGroup R.surgery.trace.W b →* Deck} {hs : Function.Surjective χ}
  (S : Stage R χ hs)

/-- The first section. -/
def zed : C(Top R χ hs, ℂ) :=
  glob (both (ends R χ hs)) S.u S.c (fun i ↦ (S.N i).lip_z) S.root.pow_eq_one

/-- The second section. -/
def wye : C(Top R χ hs, ℂ) :=
  glob (both (ends R χ hs)) 0 S.c (fun i ↦ (S.N i).lip_w) (sq_root S.root)

theorem zed_turn (j : Fin 3) (y : Top R χ hs) : zed S (turns R χ hs j y) = S.ω ^ (j : ℕ) * zed S y := by
  have one (y : Top R χ hs) : zed S (step R χ hs generator y) = S.ω * zed S y :=
    glob_step _ _ S.hg S.hu S.hc y
  fin_cases j
  · change zed S (step R χ hs (generator ^ 0) y) = S.ω ^ 0 * _
    rw [pow_zero, pow_zero, step_one, one_mul]
  · change zed S (step R χ hs (generator ^ 1) y) = S.ω ^ 1 * _
    rw [pow_one, pow_one, one]
  · change zed S (step R χ hs (generator ^ 2) y) = S.ω ^ 2 * _
    rw [pow_two, step_mul, one, one, pow_two, mul_assoc]

theorem wye_turn (j : Fin 3) (y : Top R χ hs) : wye S (turns R χ hs j y) = S.ω ^ (j : ℕ) * wye S y := by
  have one (y : Top R χ hs) : wye S (step R χ hs generator y) = S.ω * wye S y :=
    glob_step _ _ S.hg (fun _ ↦ (mul_zero _).symm) S.hc y
  fin_cases j
  · change wye S (step R χ hs (generator ^ 0) y) = S.ω ^ 0 * _
    rw [pow_zero, pow_zero, step_one, one_mul]
  · change wye S (step R χ hs (generator ^ 1) y) = S.ω ^ 1 * _
    rw [pow_one, pow_one, one]
  · change wye S (step R χ hs (generator ^ 2) y) = S.ω ^ 2 * _
    rw [pow_two, step_mul, one, one, pow_two, mul_assoc]

/-- The point of the cover over `x` at the level `t`. -/
def upper (i : Fin 2) (x : S3) (t : I) : Top R χ hs := mid (both (ends R χ hs)) (two rim) ((i, q3 x), t)

/-- The point of the base under `x` at the level `t`. -/
def lower (i : Fin 2) (x : L9) (t : I) : Chiral.Cap.Base R := mid (both (bottom R.surgery.trace)) (two lowRim) ((i, x), t)

theorem under (i : Fin 2) (x : S3) (t : I) :
    projection R χ hs (upper i x t) = lower i (q9 x) t := project_mid _ _ _

theorem zed_slow (i : Fin 2) (x : S3) {t : I} (h : 1 / 16 ≤ (t : ℝ)) (h' : (t : ℝ) ≤ 1 / 4) :
    zed S (upper i x t) = S.c i (S.f i (spot x)) := by
  have t0 : 0 < (t : ℝ) := by linarith
  refine (glob_mid _ _ _ _ _ i x t).trans ?_
  rw [band_high _ _ _ (fun i ↦ (S.N i).lip_z) i x h, (S.N i).low_z _ (by rw [clock_place _ t0.le]; linarith),
    place, (S.N i).hom_f _ (place_scale x t0)]

theorem wye_slow (i : Fin 2) (x : S3) {t : I} (h : 1 / 16 ≤ (t : ℝ)) (h' : (t : ℝ) ≤ 1 / 4) :
    wye S (upper i x t) = S.c i (S.k i (spot x)) := by
  have t0 : 0 < (t : ℝ) := by linarith
  refine (glob_mid _ _ _ _ _ i x t).trans ?_
  rw [band_high _ _ _ (fun i ↦ (S.N i).lip_w) i x h, (S.N i).low_w _ (by rw [clock_place _ t0.le]; linarith),
    place, (S.N i).hom_k _ (place_scale x t0)]

/-- Near the ends the first section vanishes only in the tube. -/
theorem zed_tube {i : Fin 2} {x : S3} {t : I} (h : (t : ℝ) ≤ 1 / 4) (e : zed S (upper i x t) = 0) :
    ∃ a q, ‖q‖ < 1 / 2 ∧ q9 x = S.j i (a, q) := by
  rcases le_total (t : ℝ) (1 / 16) with l | l
  · have k := (glob_mid _ _ _ _ _ i x t).symm.trans e
    rw [Generic.band, ite_eq_left l] at k
    exact S.zero_end i x (16 * t) (by linarith [t.2.1]) (by linarith) k
  · rw [zed_slow S i x l h] at e
    exact S.zero_end i x 1 zero_le_one le_rfl (by rw [e]; simp)

theorem high_low (i : Fin 2) {p : Pl} (l : clock p ≤ 1 / 8) :
    high3 (both (ends R χ hs)) i p = upper i (dir p) (pos p) := big_low _ rim q3 id l

theorem place_dom (x : S3) {t : ℝ} (h : 0 < t) (h' : t ≤ 1) : place x t ∈ Dom :=
  near_dom (place_ne x h) (by rw [clock_place x h.le]; linarith)

theorem high_place (i : Fin 2) (x : S3) {t : I} (h : 0 < (t : ℝ)) :
    high3 (both (ends R χ hs)) i (place x t) = upper i x t := by
  have c := clock_place x h.le
  rw [high_low i (by rw [c]; linarith [t.2.2]), dir_place x h]
  congr 1
  apply Subtype.ext
  rw [pos_val (by rw [c]; positivity) (by rw [c]; linarith [t.2.2]), c]
  ring

/-- The charts correspond. -/
theorem high_under (i : Fin 2) {p : Pl} (hp : p ∈ Dom) :
    projection R χ hs (high3 (both (ends R χ hs)) i p) = low9 (both (bottom R.surgery.trace)) i p := by
  rcases le_total (clock p) (1 / 8) with l | l
  · rw [high_low i l, under, low9, big_low _ lowRim q9 _ l]; rfl
  · rw [high3, big_high _ rim q3 id (fun _ ↦ rfl) hp l, low9,
      big_high _ lowRim q9 _ (fun x ↦ low_rim x) hp l]
    rfl

/-- The points where the first section vanishes. -/
theorem zeros {y : Top R χ hs} (e : zed S y = 0) :
    (∃ a t, projection R χ hs y = left (both (bottom R.surgery.trace)) (two lowRim) (S.p ((a, 0), t))) ∨
    (∃ i x t, y = upper i x t ∧ (t : ℝ) ≤ 1 / 4 ∧ ∃ a q, ‖q‖ < 1 / 2 ∧ q9 x = S.j i (a, q)) ∨
    ∃ i p, p ∈ Dom ∧ 1 / 32 < clock p ∧ y = high3 (both (ends R χ hs)) i p := by
  rcases split _ _ y with ⟨y, rfl⟩ | ⟨⟨i, y⟩, rfl⟩ | ⟨⟨i, l⟩, t, t0, -, rfl⟩
  · obtain ⟨a, t, h⟩ := S.zero_in y e
    exact .inl ⟨a, t, congrArg (left (both (bottom R.surgery.trace)) (two lowRim)) h⟩
  · have e' : S.c i (plug S.root.pow_eq_one y) = 0 := e
    obtain ⟨p, hp, l, h⟩ := plug_zero S.root y ((S.c i).map_eq_zero_iff.1 e')
    refine .inr (.inr ⟨i, p, hp, by linarith, ?_⟩)
    rw [high3, big_high _ rim q3 id (fun _ ↦ rfl) hp l, h]; rfl
  · obtain ⟨x, rfl⟩ := covering3.toIsQuotientMap.surjective l
    rcases le_or_gt (t : ℝ) (1 / 4) with k | k
    · exact .inr (.inl ⟨i, x, t, rfl, k, zed_tube S k e⟩)
    · have t0 : 0 < (t : ℝ) := t0
      exact .inr (.inr ⟨i, place x t, place_dom x t0 t.2.2,
        by rw [clock_place x t0.le]; linarith, (high_place i x t0).symm⟩)

/-- In the charts the sections are the standard ones. -/
theorem zed_chart (i : Fin 2) {p : Pl} (hp : p ∈ Dom) (l : 1 / 128 ≤ clock p) :
    zed S (high3 (both (ends R χ hs)) i p) = S.c i (full S.ω (S.z i) p) :=
  glob_chart _ _ _ _ _ i hp l

theorem wye_chart (i : Fin 2) {p : Pl} (hp : p ∈ Dom) (l : 1 / 128 ≤ clock p) :
    wye S (high3 (both (ends R χ hs)) i p) = S.c i (full (S.ω ^ 2) (S.w i) p) :=
  glob_chart _ _ _ _ _ i hp l

end Chiral.Fit
