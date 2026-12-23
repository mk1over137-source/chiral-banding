-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Law.Region

@[expose] public section

/-! The zeros of the first section outside the product region, and the reflection of
the wall in the charts.

`zero_out` : away from the region the first section vanishes only in the charts.
`zero_wall` : on the wall it vanishes only at the level `t = 1/8` of the outer cylinders.
`flip_fits` : the reflection of the wall is of class `C¹` in the charts on `zone`.
The local conditions of the signature law are put together in `Fits.lean`. -/

noncomputable section

namespace Chiral.Fit

open Topology LensTower LensTower.Cyclic FreePlug GlueCover DoubleCyl Chiral.Cap Chiral.Cap.Principal
  Chiral.Carrier Chiral.Generic Chiral.Begin Chiral.Column Chiral.Slab Chiral.Box
open scoped unitInterval

/-- The reflection of the outer cylinder in the chart. -/
def bounce (p : Pl) : Pl := ((1 / 32 - clock p) / clock p) ^ (6⁻¹ : ℝ) • p

theorem bounce_place (x : S3) {t : ℝ} (h0 : 0 < t) (h1 : t < 1 / 4) :
    bounce (place x t) = place x (1 / 4 - t) := by
  rw [bounce, clock_place x h0.le, place, place, smul_smul]
  congr 1
  rw [mul_left_comm, ← Real.mul_rpow (div_nonneg (by linarith) (by linarith)) (by linarith),
    div_mul_cancel₀ _ (by linarith)]
  congr 2
  ring

theorem bounce_smooth {p : Pl} (h0 : 0 < clock p) (h1 : clock p < 1 / 32) : ContDiffAt ℝ 1 bounce p := by
  have c : ContDiffAt ℝ 1 clock p := (clock_smooth.of_le (by norm_num)).contDiffAt
  exact (((contDiffAt_const.sub c).div c h0.ne').rpow_const_of_ne
    (div_pos (by linarith) h0).ne').smul contDiffAt_id

theorem div_map {c : ℂ ≃L[ℝ] ℂ} (h : ∀ x y, c (x * y) = c x * c y) (x y : ℂ) :
    c x / c y = c (x / y) := by
  rcases eq_or_ne y 0 with rfl | k
  · simp
  · have k' : c y ≠ 0 := fun e ↦ k (c.map_eq_zero_iff.1 e)
    rw [div_eq_iff k', ← h, div_mul_cancel₀ _ k]

/-- The time after the end `i`. -/
def back (i : Fin 2) (s : ℝ) : ℝ := if i = 0 then -s else s - 1

theorem late_back (i : Fin 2) (s : ℝ) : late i (back i s) = s := by
  fin_cases i <;> simp [late, back]

theorem back_late (i : Fin 2) (s : ℝ) : back i (late i s) = s := by
  fin_cases i <;> simp [late, back]

theorem back_cont (i : Fin 2) : Continuous (back i) := by
  unfold back
  split_ifs <;> fun_prop

variable {R : SmoothData} {b : R.surgery.trace.W}
  {χ : FundamentalGroup R.surgery.trace.W b →* Deck} {hs : Function.Surjective χ}
  (S : Stage R χ hs)

theorem slab_core {q : S.F × ℂ} (hq : ‖q.2‖ < 1 / 2) {s : ℝ} (h0 : -(1 / 8) < s) (h1 : s < 9 / 8)
    {x : Chiral.Cap.Base R} (h : ∀ h, hour h = s → slab S (q, h) = x) : x ∈ core (slab S) := by
  obtain ⟨u, hu, e⟩ := hour_onto h0 h1
  exact ⟨(q, u), ⟨by simp only; linarith, hu⟩, h u e⟩

theorem late_in (i : Fin 2) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1 / 8) :
    -(1 / 8) < late i t ∧ late i t < 9 / 8 := by
  fin_cases i <;> simp only [late] <;> constructor <;> norm_num <;> linarith

/-- The wall is not in the region. -/
theorem wall_out (p : S.F × Sph) : crust (slab S) (p, 0) ∉ core (slab S) := by
  rintro ⟨⟨⟨a, q⟩, h⟩, ⟨u, v⟩, e⟩
  have k := slab_inj S e
  rw [box_zero] at k
  obtain ⟨k1, rfl⟩ := Prod.mk.inj k
  obtain ⟨-, rfl⟩ := Prod.mk.inj k1
  exact (max_lt u v).ne (bd_max _)

/-- Away from the region the first section vanishes only in the charts. -/
theorem zero_out {y : Top R χ hs} (e : zed S y = 0) (o : projection R χ hs y ∉ core (slab S)) :
    ∃ i p, p ∈ Dom ∧ 1 / 64 ≤ clock p ∧ y = high3 (both (ends R χ hs)) i p := by
  rcases zeros S e with ⟨a, t, h⟩ | ⟨i, x, t, rfl, h, a, q, hq, hx⟩ | ⟨i, p, hp, l, rfl⟩
  · refine absurd (slab_core S (q := (a, 0)) (by norm_num) (s := t) (by linarith [t.2.1])
      (by linarith [t.2.2]) fun h' e' ↦ ?_) o
    rw [h, slab_left S _ e']
  · rcases lt_or_ge (t : ℝ) (1 / 8) with l | l
    · obtain ⟨u, v⟩ := late_in i t.2.1 l
      refine absurd (slab_core S (q := (a, q)) hq u v fun h' e' ↦ ?_) o
      rw [slab_late S i _ e', under, hx]
    · have t0 : 0 < (t : ℝ) := by linarith
      exact ⟨i, place x t, place_dom x t0 t.2.2, by rw [clock_place x t0.le]; linarith,
        (high_place i x t0).symm⟩
  · exact ⟨i, p, hp, by linarith, rfl⟩

/-- On the wall the first section vanishes only at the level `t = 1/8` of the outer cylinders. -/
theorem zero_wall {y : Top R χ hs} (e : zed S y = 0) {p : S.F × Sph}
    (o : crust (slab S) (p, 0) = projection R χ hs y) :
    ∃ i x, ∃ t : I, (t : ℝ) = 1 / 8 ∧ y = upper i x t ∧ ∃ a q, ‖q‖ < 1 / 2 ∧ q9 x = S.j i (a, q) := by
  obtain ⟨i, p', hp, l, rfl⟩ := zero_out S e (o ▸ wall_out S p)
  have lv : lev (both (bottom R.surgery.trace)) (two lowRim)
      (projection R χ hs (high3 (both (ends R χ hs)) i p')) ≤ 1 / 8 := by
    rw [← o, crust, box_zero]
    exact slab_lev S _ (ht_le _)
  rw [high_under i hp] at lv
  have cp := clock_pos hp.1
  rcases le_total (clock p') (1 / 8) with m | m
  · rw [low9, big_low _ lowRim q9 _ m, lev_mid, pos_val cp.le m] at lv
    have t8 : ((pos p' : I) : ℝ) = 1 / 8 := by rw [pos_val cp.le m]; linarith
    rw [high_low i m] at e ⊢
    exact ⟨i, dir p', pos p', t8, rfl, zed_tube S (by rw [t8]; norm_num) e⟩
  · rw [low9, big_high _ lowRim q9 _ (fun x ↦ low_rim x) hp m, lev_right] at lv
    norm_num at lv

/-- The place where the reflection is known. -/
def zone (i : Fin 2) : Set (Chiral.Cap.Base R) :=
  slab S '' {z | ‖z.1.2‖ < 1 / 2 ∧ 1 / 16 < back i (hour z.2) ∧ back i (hour z.2) < 3 / 16}

theorem zone_open (o : IsOpenEmbedding (slab S)) (i : Fin 2) : IsOpen (zone S i) := by
  have c : Continuous fun z : (S.F × ℂ) × ℝ ↦ back i (hour z.2) :=
    (back_cont i).comp (hour_cont.comp continuous_snd)
  exact o.isOpenMap _ ((isOpen_lt continuous_fst.snd.norm continuous_const).inter
    ((isOpen_lt continuous_const c).inter (isOpen_lt c continuous_const)))

theorem zone_mem {i : Fin 2} {a : S.F} {q : ℂ} (hq : ‖q‖ < 1 / 2) {t : I} (h0 : 1 / 16 < (t : ℝ))
    (h1 : (t : ℝ) < 3 / 16) : lower i (S.j i (a, q)) t ∈ zone S i := by
  obtain ⟨s, hs⟩ := late_exp i (show 0 < (t : ℝ) by linarith) (by linarith)
  exact ⟨((a, q), _), ⟨hq, by simp only [hs, back_late]; exact ⟨h0, h1⟩⟩, slab_late S i _ hs⟩

theorem zone_out {i : Fin 2} {x : Chiral.Cap.Base R} (h : x ∈ zone S i) : ∃ a q, ∃ t : I, ‖q‖ < 1 / 2 ∧
    1 / 16 < (t : ℝ) ∧ (t : ℝ) < 3 / 16 ∧ x = lower i (S.j i (a, q)) t := by
  obtain ⟨⟨⟨a, q⟩, h⟩, ⟨hq, u, v⟩, rfl⟩ := h
  exact ⟨a, q, ⟨back i (hour h), by linarith, by linarith⟩, hq, u, v,
    slab_late S i _ (late_back i _).symm⟩

theorem low_place (i : Fin 2) (x : S3) {t : I} (h : 0 < (t : ℝ)) :
    low9 (both (bottom R.surgery.trace)) i (place x t) = lower i (q9 x) t := by
  rw [low9, big_low _ lowRim q9 _ (by rw [clock_place x h.le]; linarith [t.2.2]), dir_place x h]
  refine congrArg (lower i (q9 x)) (Subtype.ext ?_)
  rw [pos_val (by rw [clock_place x h.le]; positivity) (by rw [clock_place x h.le]; linarith [t.2.2]),
    clock_place x h.le]
  ring

/-- The reflection fits the charts. -/
theorem flip_fits (o : IsOpenEmbedding (slab S))
    {i : Fin 2} {x : Chiral.Cap.Base R} (h : x ∈ zone S i) :
    Fits (Caps (both (bottom R.surgery.trace))) (turnover (crust (slab S))) x := by
  obtain ⟨a, q, t, hq, t0, t1, rfl⟩ := zone_out S h
  obtain ⟨x, hx⟩ := covering9.toIsQuotientMap.surjective (S.j i (a, q))
  have hx : q9 x = S.j i (a, q) := hx
  let t' : I := ⟨1 / 4 - t, by linarith, by linarith⟩
  have t0' : 0 < (t : ℝ) := by linarith
  have t2 : 0 < (t' : ℝ) := by change 0 < 1 / 4 - (t : ℝ); linarith
  have hp := place_dom x t0' t.2.2
  have hc := clock_place x t0'.le
  refine ⟨_, place x t, _, place x t', bounce, ⟨i, rfl, hp⟩, by rw [low_place i x t0', hx],
    ⟨i, rfl, place_dom x t2 t'.2.2⟩, ?_, bounce_smooth (by rw [hc]; positivity) (by rw [hc]; linarith),
    bounce_place x t0' (by linarith), ?_⟩
  · rw [low_place i x t2, hx, flip_late S i hq t0' (by linarith) (t' := t') rfl]
  · have c := (low9_cont (b := both (bottom R.surgery.trace)) i).continuousAt (Dom.open.mem_nhds hp)
    have z : low9 (both (bottom R.surgery.trace)) i (place x t) ∈ zone S i := by
      rw [low_place i x t0', hx]; exact h
    filter_upwards [c.preimage_mem_nhds ((zone_open S o i).mem_nhds z), Dom.open.mem_nhds hp,
      (isOpen_lt clock_cont continuous_const).mem_nhds (show clock (place x t) < 1 / 32 by rw [hc]; linarith)]
      with r r1 r2 r3
    have r3 : clock r < 1 / 32 := r3
    have cr := clock_pos r2.1
    have pr := pos_val cr.le (show clock r ≤ 1 / 8 by linarith)
    have pp : 0 < ((pos r : I) : ℝ) := by rw [pr]; linarith
    obtain ⟨a', q', s, hq', -, -, k⟩ := zone_out S r1
    have er : r = place (dir r) (pos r) := by rw [pr, place_dir r2.1]
    have k1 : low9 (both (bottom R.surgery.trace)) i r = lower i (q9 (dir r)) (pos r) := by
      rw [low9, big_low _ lowRim q9 _ (by linarith)]; rfl
    have k2 : q9 (dir r) = S.j i (a', q') := by
      obtain ⟨m, -⟩ := mid_inj _ _ pp (show ((pos r : I) : ℝ) < 1 by rw [pr]; linarith) (k1.symm.trans k)
      exact (Prod.mk.inj m).2
    let s' : I := ⟨1 / 4 - pos r, by rw [pr]; linarith, by linarith⟩
    have s0 : 0 < (s' : ℝ) := by change 0 < 1 / 4 - ((pos r : I) : ℝ); rw [pr]; linarith
    rw [k1, k2, flip_late S i hq' pp (by rw [pr]; linarith) (t' := s') rfl, er,
      bounce_place _ pp (by rw [pr]; linarith), low_place i (dir r) (t := s') s0, k2]

end Chiral.Fit
