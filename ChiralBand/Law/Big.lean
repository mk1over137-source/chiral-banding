-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Law.Fib
public import ChiralBand.Joint.CapGlued

@[expose] public section

/-! The chart on a cap together with its collar, upstairs and downstairs. -/

noncomputable section

namespace Chiral.Generic

open Topology LensTower FreePlug DoubleCyl CapForm GlueCover
open scoped unitInterval ComplexConjugate

/-- The level in the outer cylinder. -/
def pos (p : Pl) : I := Set.projIcc 0 1 zero_le_one (8 * clock p)

theorem pos_cont : Continuous pos := continuous_projIcc.comp (continuous_const.mul clock_cont)

theorem pos_val {p : Pl} (a : 0 ≤ clock p) (b : clock p ≤ 1 / 8) : (pos p : ℝ) = 8 * clock p := by
  rw [pos, Set.projIcc_of_mem zero_le_one (x := 8 * clock p) ⟨by linarith, by linarith⟩]

theorem six_root {s : ℝ} (h : s ^ 6 = 8) : s ^ 2 = 2 := by
  have : (s ^ 2) ^ 3 = 2 ^ 3 := by rw [← pow_mul, h]; norm_num
  exact (pow_left_inj₀ (sq_nonneg s) (by norm_num) (by decide)).1 this

/-- The chart meets the outer face of the shell in the standard way. -/
theorem up_rim {p : Pl} (hp : p ∈ Dom) (l : clock p = 1 / 8) : up p = rim (q3 (dir p)) := by
  have lp := len_pos hp.1
  have ln : (len p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 lp.ne'
  set s : ℝ := factor (dir p) * (len p)⁻¹ with hs
  have s0 : 0 < s := mul_pos (factor_pos _) (inv_pos.2 lp)
  have c0 : co (dir p) 0 = (s : ℂ) * p.1 := by
    rw [co_coord, dir_zero hp.1, hs]; push_cast; ring
  have c1 : co (dir p) 1 = (s : ℂ) * p.2 := by
    rw [co_coord, dir_one hp.1, hs]; push_cast; ring
  have s6 : s ^ 6 = 8 := by
    have := sextic_co (dir p)
    rw [sextic, c0, c1] at this
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos s0, mul_pow] at this
    rw [← mul_add, ← clock_eq, l] at this
    linarith
  have s2 := six_root s6
  have cp := cub_ne' hp.1
  have ls : (len (cub p))⁻¹ = s ^ 3 := by
    have h1 : len (cub p) ^ 2 = 1 / 8 := by rw [len, Real.sq_sqrt (quad_pos cp).le, quad_cub, l]
    have h2 : ((len (cub p))⁻¹) ^ 2 = (s ^ 3) ^ 2 := by
      rw [inv_pow, h1, ← pow_mul, s6]; norm_num
    exact (pow_left_inj₀ (inv_pos.2 (len_pos cp)).le (pow_pos s0 3).le two_ne_zero).1 h2
  rw [up_low (by rw [l]; norm_num)]
  refine congrArg (left _ _) (Subtype.ext ?_)
  have hh : hgt p = 1 := by
    apply Subtype.ext
    rw [hgt_val l.ge (by rw [l]; norm_num), l]
    norm_num
  rw [sh_val hp, hh]
  change _ = (cubicPair (dir p), (1 : I), co (dir p) 0 * conj (co (dir p) 1))
  refine Prod.ext (s3_eq ?_ ?_) (Prod.ext rfl ?_)
  · change _ = (co (dir p) 0) ^ 3
    rw [dir_zero cp, c0, ← Complex.ofReal_inv, ls, cub]
    push_cast
    ring
  · change _ = (conj (co (dir p) 1)) ^ 3
    rw [dir_one cp, c1, ← Complex.ofReal_inv, ls, cub, map_mul, Complex.conj_ofReal]
    push_cast
    ring
  · change zet p = _
    have k : core p = ((8 : ℝ) : ℂ) := by
      rw [core, cutoff_high (by rw [l]; norm_num), l]
      push_cast
      norm_num
    have r : core p ^ (3⁻¹ : ℂ) = ((s ^ 2 : ℝ) : ℂ) := by
      rw [k, s2, show (3⁻¹ : ℂ) = ((3⁻¹ : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (by norm_num)]
      congr 1
      rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [zet, r, c0, c1, map_mul, Complex.conj_ofReal]
    push_cast
    ring

theorem near_dom {p : Pl} (h : p ≠ 0) (l : clock p ≤ 1 / 8) : p ∈ Dom := by
  have q := quad_cub p
  rw [quad_eq] at q
  have c := clock_pos h
  have a := sq_nonneg ‖(cub p).1‖
  have b := sq_nonneg ‖(cub p).2‖
  exact ⟨h, Or.inl (by linarith), by linarith, by linarith⟩

section Glue

variable {T W A Λ : Type} [TopologicalSpace T] [TopologicalSpace W] [TopologicalSpace A]
  [TopologicalSpace Λ] (e : C(Fin 2 × Λ, T)) (r : C(Λ, A)) (k : S3 → Λ) (d : Upper → A)

/-- The chart on the cap with number `i` and its collar. -/
def big (i : Fin 2) (p : Pl) : D e (two r) :=
  if clock p ≤ 1 / 8 then mid e (two r) ((i, k (dir p)), pos p) else right e (two r) (i, d (up p))

variable (hr : ∀ x, r (k x) = d (rim (q3 x)))

theorem big_low {i : Fin 2} {p : Pl} (l : clock p ≤ 1 / 8) :
    big e r k d i p = mid e (two r) ((i, k (dir p)), pos p) := ite_eq_left l

include hr in
theorem big_high {i : Fin 2} {p : Pl} (hp : p ∈ Dom) (l : 1 / 8 ≤ clock p) :
    big e r k d i p = right e (two r) (i, d (up p)) := by
  rcases l.eq_or_lt with l | l
  · rw [big_low e r k d l.ge]
    have : pos p = 1 := by
      apply Subtype.ext
      rw [pos_val (by rw [← l]; norm_num) l.ge, ← l]
      norm_num
    rw [this, mid_one, two_apply, hr, up_rim hp l.symm]
  · rw [big, ite_eq_right (not_le.2 l)]

include hr in
theorem big_cont (hk : Continuous k) (hd : Continuous d) (i : Fin 2) :
    ContinuousOn (big e r k d i) Dom := by
  have c : Continuous fun p : Dom ↦ clock p.val := clock_cont.comp continuous_subtypeVal
  have a : ContinuousOn (big e r k d i) (Dom ∩ {p | clock p ≤ 1 / 8}) := by
    have dc : ContinuousOn (fun p ↦ k (dir p)) Dom :=
      hk.comp_continuousOn (dir_cont.mono fun p hp ↦ hp.1)
    have : ContinuousOn (fun p ↦ mid e (two r) ((i, k (dir p)), pos p)) Dom :=
      (mid_cont _ _).comp_continuousOn ((continuousOn_const.prodMk dc).prodMk pos_cont.continuousOn)
    exact (this.mono Set.inter_subset_left).congr fun p hp ↦ big_low e r k d hp.2
  have b : ContinuousOn (big e r k d i) (Dom ∩ {p | 1 / 8 ≤ clock p}) := by
    have : ContinuousOn (fun p ↦ right e (two r) (i, d (up p))) Dom :=
      (right_cont _ _).comp_continuousOn (continuousOn_const.prodMk (hd.comp_continuousOn up_cont))
    exact (this.mono Set.inter_subset_left).congr fun p hp ↦ big_high e r k d hr hp.1 hp.2
  rw [continuousOn_iff_continuous_domRestrict, ← continuousOn_univ]
  have a' : ContinuousOn (Dom.domRestrict (big e r k d i)) {p | clock p.val ≤ 1 / 8} :=
    a.comp continuous_subtypeVal.continuousOn fun p hp ↦ ⟨p.2, hp⟩
  have b' : ContinuousOn (Dom.domRestrict (big e r k d i)) {p | 1 / 8 ≤ clock p.val} :=
    b.comp continuous_subtypeVal.continuousOn fun p hp ↦ ⟨p.2, hp⟩
  exact (a'.union_of_isClosed b' (isClosed_le c continuous_const)
    (isClosed_le continuous_const c)).mono fun p _ ↦ le_total (clock p.val) (1 / 8)

include hr in
/-- Two points of the charts over the same point. -/
theorem big_fib {i j : Fin 2} {p s : Pl} (hp : p ∈ Dom) (hs : s ∈ Dom)
    (h : big e r k d i p = big e r k d j s) :
    i = j ∧ (clock p < 1 / 8 ∧ clock s = clock p ∧ k (dir p) = k (dir s) ∨
      1 / 8 ≤ clock p ∧ 1 / 8 ≤ clock s ∧ d (up p) = d (up s)) := by
  have cp := clock_pos hp.1
  have cs := clock_pos hs.1
  have key {p : Pl} (c : 0 < clock p) (l : clock p < 1 / 8) : 0 < pos p ∧ pos p < 1 := by
    constructor
    · rw [← Subtype.coe_lt_coe, pos_val c.le l.le, Set.Icc.coe_zero]; linarith
    · rw [← Subtype.coe_lt_coe, pos_val c.le l.le, Set.Icc.coe_one]; linarith
  rcases lt_or_ge (clock p) (1 / 8) with l | l <;> rcases lt_or_ge (clock s) (1 / 8) with m | m
  · rw [big_low e r k d l.le, big_low e r k d m.le, mid_center (t := ⟨pos p, key cp l⟩),
      mid_center (t := ⟨pos s, key cs m⟩)] at h
    have h' := Sum.inr.inj (Sum.inr.inj h)
    refine ⟨congrArg (fun x ↦ x.1.1) h', Or.inl ⟨l, ?_, congrArg (fun x ↦ x.1.2) h'⟩⟩
    have := congrArg (fun x ↦ (x.2.val : ℝ)) h'
    change (pos p : ℝ) = pos s at this
    rw [pos_val cp.le l.le, pos_val cs.le m.le] at this
    linarith
  · rw [big_low e r k d l.le, big_high e r k d hr hs m, mid_center (t := ⟨pos p, key cp l⟩)] at h
    exact absurd (Sum.inr.inj h) Sum.inr_ne_inl
  · rw [big_low e r k d m.le, big_high e r k d hr hp l, mid_center (t := ⟨pos s, key cs m⟩)] at h
    exact absurd (Sum.inr.inj h) Sum.inl_ne_inr
  · rw [big_high e r k d hr hp l, big_high e r k d hr hs m] at h
    have h' := Sum.inl.inj (Sum.inr.inj h)
    exact ⟨congrArg Prod.fst h', Or.inr ⟨l, m, congrArg Prod.snd h'⟩⟩

end Glue

end Chiral.Generic
