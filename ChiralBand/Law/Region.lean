-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Law.Ready
public import ChiralBand.Law.Slab

@[expose] public section

/-! The product region through the trace, and its wall. -/

noncomputable section

namespace Chiral.Fit

open Topology LensTower LensTower.Cyclic FreePlug GlueCover DoubleCyl Chiral.Cap Chiral.Cap.Principal
  Chiral.Carrier Chiral.Generic Chiral.Begin Chiral.Column Chiral.Slab Chiral.Box
open scoped unitInterval

/-- The height of the region as a time. -/
def hour (h : ℝ) : ℝ := 1 / 2 + 5 / 4 * (h / (1 + |h|))

theorem hour_cont : Continuous hour := by
  unfold hour
  exact continuous_const.add (continuous_const.mul (continuous_id.div (by fun_prop) fun h ↦ by positivity))

theorem frac_lt (h : ℝ) : |h / (1 + |h|)| < 1 := by
  rw [abs_div, abs_of_pos (by positivity : 0 < 1 + |h|), div_lt_one (by positivity)]
  linarith

theorem hour_low (h : ℝ) : -1 < hour h := by
  have := (abs_lt.1 (frac_lt h)).1
  rw [hour]; linarith

theorem hour_high (h : ℝ) : hour h < 2 := by
  have := (abs_lt.1 (frac_lt h)).2
  rw [hour]; linarith

theorem hour_frac (h : ℝ) : (hour h - 1 / 2) * (4 / 5) = h / (1 + |h|) := by rw [hour]; ring

theorem frac_back (h : ℝ) : h / (1 + |h|) / (1 - |h / (1 + |h|)|) = h := by
  have p : 0 < 1 + |h| := by positivity
  rw [abs_div, abs_of_pos p]
  field_simp
  ring

theorem hour_inj : Function.Injective hour := fun a b e ↦ by
  rw [← frac_back a, ← frac_back b, ← hour_frac, ← hour_frac, e]

theorem hour_in {h : ℝ} (a : |h| ≤ 1) : -(1 / 8) ≤ hour h ∧ hour h ≤ 9 / 8 := by
  have p : 0 < 1 + |h| := by positivity
  have k : |h / (1 + |h|)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos p, div_le_iff₀ p]; linarith
  obtain ⟨u, v⟩ := abs_le.1 k
  rw [hour]; constructor <;> linarith

theorem hour_onto {s : ℝ} (a : -(1 / 8) < s) (b : s < 9 / 8) : ∃ h, |h| < 1 ∧ hour h = s := by
  let u : ℝ := (s - 1 / 2) * (4 / 5)
  have hu : |u| < 1 / 2 := by
    rw [abs_lt]; constructor <;> simp only [u] <;> linarith
  have p : 0 < 1 - |u| := by linarith
  refine ⟨u / (1 - |u|), ?_, ?_⟩
  · rw [abs_div, abs_of_pos p, div_lt_one p]; linarith
  · have e : u / (1 - |u|) / (1 + |u / (1 - |u|)|) = u := by
      rw [abs_div, abs_of_pos p]
      field_simp
      ring
    rw [hour, e]; simp only [u]; ring

theorem hour_exp {e : ℝ} (he : |e| = 1) (t : ℝ) : hour (Real.exp t * e) = 1 / 2 + 5 / 4 * e * (Real.exp t / (1 + Real.exp t)) := by
  rw [hour, abs_mul, he, mul_one, abs_of_pos (Real.exp_pos t)]
  ring

theorem hour_flip {e : ℝ} (he : |e| = 1) (t : ℝ) :
    hour (Real.exp (-t) * e) = 1 + 5 / 4 * e - hour (Real.exp t * e) := by
  rw [hour_exp he, hour_exp he, Real.exp_neg]
  have := Real.exp_pos t
  field_simp
  ring

/-- The time at the end `i`, `t` after the end. -/
def late (i : Fin 2) (t : ℝ) : ℝ := if i = 0 then -t else 1 + t

/-- The sign of the end `i`. -/
def side (i : Fin 2) : ℝ := if i = 0 then -1 else 1

theorem side_abs (i : Fin 2) : |side i| = 1 := by fin_cases i <;> simp [side]

theorem late_flip (i : Fin 2) (t : ℝ) : 1 + 5 / 4 * side i - late i t = late i (1 / 4 - t) := by
  fin_cases i <;> simp [side, late] <;> ring

theorem late_exp (i : Fin 2) {t : ℝ} (h0 : 0 < t) (h1 : t < 1 / 4) :
    ∃ s, hour (Real.exp s * side i) = late i t := by
  let r : ℝ := (t + 1 / 2) * (4 / 5)
  have r0 : 0 < r := by simp only [r]; linarith
  have r1 : 0 < 1 - r := by simp only [r]; linarith
  refine ⟨Real.log (r / (1 - r)), ?_⟩
  rw [hour_exp (side_abs i), Real.exp_log (div_pos r0 r1)]
  have : r / (1 - r) / (1 + r / (1 - r)) = r := by field_simp; ring
  rw [this]
  fin_cases i <;> simp [side, late, r] <;> ring

variable {R : SmoothData} {b : R.surgery.trace.W}
  {χ : FundamentalGroup R.surgery.trace.W b →* Deck} {hs : Function.Surjective χ}
  (S : Stage R χ hs)

instance : TopologicalSpace S.F := S.top
instance : CompactSpace S.F := S.cpt
instance : ChartedSpace ℝ S.F := S.charts

/-- The region downstairs. -/
def slab (x : (S.F × ℂ) × ℝ) : Chiral.Cap.Base R :=
  col (both (bottom R.surgery.trace)) (two lowRim) S.j S.p (x.1, hour x.2)

/-- The region upstairs. -/
def lift (x : (S.F × ℂ) × ℝ) : Top R χ hs :=
  col (both (ends R χ hs)) (two rim) S.i S.l (x.1, hour x.2)

theorem slab_cont : Continuous (slab S) :=
  (col_cont S.p0 S.p1).comp (continuous_fst.prodMk (hour_cont.comp continuous_snd))

theorem lift_cont : Continuous (lift S) :=
  (col_cont S.l0 S.l1).comp (continuous_fst.prodMk (hour_cont.comp continuous_snd))

theorem slab_inj : Function.Injective (slab S) := by
  rintro ⟨q, h⟩ ⟨q', h'⟩ e
  obtain ⟨rfl, k⟩ := col_inj S.p0 S.p1 S.p_inj S.j_inj (hour_low h) (hour_high h) (hour_low h')
    (hour_high h') e
  rw [hour_inj k]

theorem lift_slab (x : (S.F × ℂ) × ℝ) : projection R χ hs (lift S x) = slab S x := by
  obtain ⟨q, h⟩ := x
  rw [lift, slab]
  simp only
  rcases le_total (hour h) 0 with a | a
  · rw [col_low a, col_low a]
    refine (project_mid _ _ _).trans ?_
    exact congrArg (fun y ↦ lower 0 y (clip (-hour h))) (S.hi 0 q)
  rcases le_total (hour h) 1 with c | c
  · rw [col_mid S.l0 a c, col_mid S.p0 a c]
    exact congrArg (left (both (bottom R.surgery.trace)) (two lowRim)) (S.hl _)
  · rw [col_high S.l1 c, col_high S.p1 c]
    refine (project_mid _ _ _).trans ?_
    exact congrArg (fun y ↦ lower 1 y (clip (hour h - 1))) (S.hi 1 q)

/-- The region near the ends. -/
theorem slab_late (i : Fin 2) (q : S.F × ℂ) {t : I} {h : ℝ} (e : hour h = late i t) :
    slab S (q, h) = lower i (S.j i q) t := by
  rw [slab]
  simp only
  rw [e]
  fin_cases i
  · change col _ _ _ _ (q, -(t : ℝ)) = _
    rw [col_low (by linarith [t.2.1]), neg_neg]
    exact congrArg (lower 0 (S.j 0 q)) (Subtype.ext (clip_val t.2.1 t.2.2))
  · change col _ _ _ _ (q, 1 + (t : ℝ)) = _
    rw [col_high S.p1 (by linarith [t.2.1]), add_sub_cancel_left]
    exact congrArg (lower 1 (S.j 1 q)) (Subtype.ext (clip_val t.2.1 t.2.2))

theorem slab_left (q : S.F × ℂ) {t : I} {h : ℝ} (e : hour h = t) :
    slab S (q, h) = left (both (bottom R.surgery.trace)) (two lowRim) (S.p (q, t)) := by
  rw [slab]
  simp only
  rw [e, col_mid S.p0 t.2.1 t.2.2]
  congr 3
  exact Subtype.ext (clip_val t.2.1 t.2.2)

/-- The level of a point of the closed region. -/
theorem slab_lev (q : S.F × ℂ) {h : ℝ} (a : |h| ≤ 1) :
    lev (both (bottom R.surgery.trace)) (two lowRim) (slab S (q, h)) ≤ 1 / 8 := by
  obtain ⟨u, v⟩ := hour_in a
  rcases le_total (hour h) 0 with l | l
  · rw [slab_late S 0 q (t := ⟨-hour h, by linarith, by linarith⟩) (by simp [late]), lower, lev_mid]
    change -hour h ≤ _
    linarith
  rcases le_total (hour h) 1 with c | c
  · rw [slab_left S q (t := ⟨hour h, l, c⟩) rfl, lev_left]; norm_num
  · rw [slab_late S 1 q (t := ⟨hour h - 1, by linarith, by linarith⟩) (by simp [late]), lower, lev_mid]
    change hour h - 1 ≤ _
    linarith

/-- The reflection near the ends. -/
theorem flip_late (i : Fin 2) {a : S.F} {q : ℂ} (hq : ‖q‖ < 1 / 2) {t t' : I} (h0 : 0 < (t : ℝ))
    (h1 : (t : ℝ) < 1 / 4) (e : (t' : ℝ) = 1 / 4 - t) :
    turnover (crust (slab S)) (lower i (S.j i (a, q)) t) = lower i (S.j i (a, q)) t' := by
  obtain ⟨s, hs⟩ := late_exp i h0 h1
  obtain ⟨p, hp⟩ := box_pole hq (side_abs i)
  have k (s : ℝ) : crust (slab S) ((a, p), s) = slab S ((a, q), Real.exp s * side i) := by
    rw [crust]; simp only; rw [hp]
  rw [← slab_late S i (a, q) hs, ← k, turnover_apply (crust_inj (slab_inj S))]
  change crust (slab S) ((a, p), -s) = _
  rw [k]
  exact slab_late S i (a, q) (by rw [hour_flip (side_abs i), hs, late_flip, e])

end Chiral.Fit
