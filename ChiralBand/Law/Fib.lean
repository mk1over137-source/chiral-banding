-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Law.Zero

@[expose] public section

/-! The fibres of the chart on the free plug. -/

noncomputable section

namespace Chiral.Generic

open Topology LensTower FreePlug DoubleCyl CapForm GlueCover
open scoped unitInterval ComplexConjugate

/-- The rotation of the plane by a number. -/
def rot (a : ℂ) (p : Pl) : Pl := (a * p.1, a * p.2)

theorem rot_rot (a b : ℂ) (p : Pl) : rot a (rot b p) = rot (a * b) p :=
  Prod.ext (mul_assoc _ _ _).symm (mul_assoc _ _ _).symm

theorem rot_one (p : Pl) : rot 1 p = p := Prod.ext (one_mul _) (one_mul _)

theorem nine_norm {a : ℂ} (h : a ^ 9 = 1) : ‖a‖ = 1 := by
  have := congrArg norm h
  rw [norm_pow, norm_one] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide)).1 this

theorem conj_mul_self {a : ℂ} (h : ‖a‖ = 1) : a * conj a = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]; simp

theorem clock_rot {a : ℂ} (h : ‖a‖ = 1) (p : Pl) : clock (rot a p) = clock p := by
  rw [clock_eq, clock_eq, rot]
  simp [h]

theorem prod_rot {a : ℂ} (h : ‖a‖ = 1) (p : Pl) :
    (rot a p).1 * conj (rot a p).2 = p.1 * conj p.2 := by
  change a * p.1 * conj (a * p.2) = _
  rw [map_mul]
  linear_combination (p.1 * conj p.2) * conj_mul_self h

theorem disc_rot {a : ℂ} (h : ‖a‖ = 1) (p : Pl) : disc (rot a p) = disc p := by
  rw [disc_eq, disc_eq, prod_rot h]

theorem root_unit (g : H) : ‖root g‖ = 1 := by
  have := congrArg norm (root_cube g)
  rw [norm_pow, norm_one] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide)).1 this

theorem cub_rot {a : ℂ} {g : H} (e : root g = a ^ 3) (p : Pl) :
    cub (rot a p) = (root g * (cub p).1, root g ^ 2 * (cub p).2) := by
  have k : conj a ^ 3 = root g ^ 2 := by
    rw [← root_conj, e, map_pow]
  refine Prod.ext ?_ ?_
  · change (a * p.1) ^ 3 = _ * p.1 ^ 3
    rw [e]; ring
  · change conj (a * p.2) ^ 3 = _ * conj p.2 ^ 3
    rw [map_mul, mul_pow, k]

theorem dir_rot {a : ℂ} {g : H} (e : root g = a ^ 3) {p : Pl} (hp : p ≠ 0) :
    dir (cub (rot a p)) = twist g (dir (cub p)) := by
  have c := clock_pos hp
  have q : cub (rot a p) = at_ (clock p) (twist g (dir (cub p))) := by
    rw [cub_rot e]
    have k := at_dir (cub_ne' hp)
    rw [quad_cub] at k
    conv_lhs => rw [← k]
    refine Prod.ext ?_ ?_
    · simp only [at_, twist_left]; ring
    · simp only [at_, twist_right]; ring
  rw [q, dir_at c]

theorem Dom_rot {a : ℂ} (h : ‖a‖ = 1) {p : Pl} (hp : p ∈ Dom) : rot a p ∈ Dom := by
  obtain ⟨p0, p1, p2, p3⟩ := hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z
    apply p0
    have a0 : a ≠ 0 := by rintro rfl; simp at h
    have z1 := congrArg Prod.fst z
    have z2 := congrArg Prod.snd z
    simp only [rot, Prod.fst_zero, Prod.snd_zero, mul_eq_zero, a0, false_or] at z1 z2
    exact Prod.ext z1 z2
  · rwa [clock_rot h, disc_rot h]
  · rw [clock_rot h]
    simpa [cub, rot, h] using p2
  · rw [clock_rot h]
    simpa [cub, rot, h] using p3

theorem hgt_rot {a : ℂ} (h : ‖a‖ = 1) (p : Pl) : hgt (rot a p) = hgt p := by rw [hgt, clock_rot h, hgt]
theorem lev_rot {a : ℂ} (h : ‖a‖ = 1) (p : Pl) : lev (rot a p) = lev p := by rw [lev, clock_rot h, lev]
theorem mark_rot {a : ℂ} (h : ‖a‖ = 1) (p : Pl) : mark (rot a p) = mark p := by
  rw [mark, prod_rot h, disc_rot h, mark]
theorem core_rot {a : ℂ} (h : ‖a‖ = 1) (p : Pl) : core (rot a p) = core p := by
  rw [core, hgt_rot h, disc_rot h, clock_rot h, core]
theorem zet_rot {a : ℂ} (h : ‖a‖ = 1) (p : Pl) : zet (rot a p) = zet p := by
  rw [zet, prod_rot h, core_rot h, zet]
theorem sheet_rot {a : ℂ} (h : ‖a‖ = 1) {p : Pl} (d : disc p ≠ 0) : sheet (rot a p) = sheet p :=
  sheet_eq (by rwa [disc_rot h]) d (mark_rot h p)

theorem smul_mid (g : H) (i : Fin 3) (x : S3) (t : I) :
    g • mid (seams inner) (seams FreePlug.face) (seam i x, t) =
      mid (seams inner) (seams FreePlug.face) (seam i (twist g x), t) := by
  rcases t.2.1.eq_or_lt with z | l0
  · have : t = 0 := Subtype.ext z.symm
    subst this
    rw [mid_zero, mid_zero]
    exact congrArg (left _ _) (inner_equiv i g x)
  · rcases t.2.2.eq_or_lt with z | l1
    · have : t = 1 := Subtype.ext z
      subst this
      rw [mid_one, mid_one]
      exact congrArg (right _ _) (face_equiv i g x)
    · rw [mid_center (t := ⟨t, l0, l1⟩), mid_center (t := ⟨t, l0, l1⟩)]
      rfl

theorem up_rot {a : ℂ} {g : H} (e : root g = a ^ 3) {p : Pl} (hp : p ∈ Dom) :
    up (rot a p) = g • up p := by
  have h : ‖a‖ = 1 := nine_norm (by rw [show 9 = 3 * 3 from rfl, pow_mul, ← e, root_cube])
  have hr := Dom_rot h hp
  have cr := clock_rot h p
  rcases le_total (clock p) (1 / 4) with l | l
  · rw [up_low l, up_low (cr.trans_le l)]
    refine congrArg (left _ _) (Subtype.ext ?_)
    change (sh (rot a p)).val = (twist g (sh p).val.1, (sh p).val.2.1, (sh p).val.2.2)
    rw [sh_val hr, sh_val hp, dir_rot e hp.1, hgt_rot h, zet_rot h]
  · have d0 := Complex.slitPlane_ne_zero (slit_of hp l)
    rcases le_total (clock p) 1 with k | k
    · rw [up_mid hp l k, up_mid hr (l.trans_eq cr.symm) (cr.trans_le k), tubeUp, tubeUp, smul_mid,
        sheet_rot h d0, dir_rot e hp.1, lev_rot h]
    · have k' : 1 ≤ clock (rot a p) := k.trans_eq cr.symm
      rw [up_high hp k, up_high hr k', highUp, highUp, pl_val (mem_quad hp k _),
        pl_val (mem_quad hr k' _)]
      refine congrArg (right _ _) ?_
      change _ = q (diag g _)
      have sr : scale (cub (rot a p)) = scale (cub p) := by
        rw [scale, scale, quad_cub, quad_cub, cr]
      refine (qeq _ _).2 ⟨rootCircle g ^ (3 - (sheet p).val), Subtype.ext (funext fun j ↦ ?_)⟩
      change (↑(rootCircle g ^ (3 - (sheet p).val)) : ℂ) * (root g ^ j.val * vec (sheet p) (cub p) j) =
        vec (sheet (rot a p)) (cub (rot a p)) j
      rw [Circle.coe_pow, sheet_rot h d0]
      change root g ^ _ * (_ * ((scale (cub p) : ℂ) * ![2, (cub p).1, (cub p).2] (j - sheet p))) =
        (scale (cub (rot a p)) : ℂ) * ![2, (cub (rot a p)).1, (cub (rot a p)).2] (j - sheet p)
      rw [sr, cub_rot e]
      have c3 := root_cube g
      have c4 : root g ^ 4 = root g := by rw [show 4 = 3 + 1 from rfl, pow_succ, c3, one_mul]
      have c5 : root g ^ 5 = root g ^ 2 := by rw [show 5 = 3 + 2 from rfl, pow_add, c3, one_mul]
      generalize sheet p = i
      fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;> simp only [c3, c4, c5] <;> ring

/-- The level of a point of the free plug. -/
def height : C(Upper, ℝ) :=
  desc (seams inner) (seams FreePlug.face) ⟨fun s : Shell ↦ (2 - (s.val.2.1 : ℝ)) / 8, by fun_prop⟩
    ⟨fun _ ↦ 1, continuous_const⟩ ⟨fun z : Seams × I ↦ (1 + 3 * (z.2 : ℝ)) / 4, by fun_prop⟩
    (fun l ↦ by
      change (1 + 3 * ((0 : I) : ℝ)) / 4 = (2 - ((0 : I) : ℝ)) / 8
      norm_num)
    (fun l ↦ by
      change (1 + 3 * ((1 : I) : ℝ)) / 4 = 1
      norm_num)

theorem height_up {p : Pl} (hp : p ∈ Dom) (l : 1 / 8 ≤ clock p) : height (up p) = min (clock p) 1 := by
  rcases le_total (clock p) (1 / 4) with a | a
  · rw [up_low a, min_eq_left (by linarith)]
    change (2 - ((sh p).val.2.1 : ℝ)) / 8 = _
    rw [sh_val hp]
    change (2 - (hgt p : ℝ)) / 8 = _
    rw [hgt_val l a]
    ring
  · rcases le_total (clock p) 1 with b | b
    · rw [up_mid hp a b, min_eq_left b, tubeUp]
      refine (desc_mid _ _ _ _ _ _ _ _).trans ?_
      change (1 + 3 * (lev p : ℝ)) / 4 = _
      rw [lev_val a b]
      ring
    · rw [up_high hp b, min_eq_right b]
      rfl

theorem cub_eq {p r : Pl} (hp : p ≠ 0) (hr : r ≠ 0) (e : dir (cub p) = dir (cub r))
    (c : clock p = clock r) : cub p = cub r := by
  rw [← at_dir (cub_ne' hp), ← at_dir (cub_ne' hr), e, quad_cub, quad_cub, c]

theorem orbit_of {p r : Pl} (e : cub p = cub r) (f : p.1 * conj p.2 = r.1 * conj r.2) :
    ∃ a : ℂ, a ^ 3 = 1 ∧ r = rot a p := by
  obtain ⟨g, u, v⟩ := cube_orbit r.1 r.2 p.1 p.2 (congrArg Prod.fst e).symm (congrArg Prod.snd e).symm f.symm
  exact ⟨root g, root_cube g, Prod.ext u v⟩

theorem prod_of_mark {p r : Pl} (d : disc p ≠ 0) (m : mark p = mark r) (e : cub p = cub r) :
    p.1 * conj p.2 = r.1 * conj r.2 := by
  have de : disc p = disc r := by rw [disc, e, disc]
  rw [mark, mark, ← de] at m
  refine mul_right_cancel₀ (fun z ↦ inv_ne_zero d ?_) m
  rw [← cube_root (disc p)⁻¹, z]
  simp

theorem mark_of_sheet {p r : Pl} (d : disc p ≠ 0) (d' : disc r ≠ 0) (e : sheet p = sheet r) :
    mark p = mark r := by rw [← sheet_root d, ← sheet_root d', e]

/-- Two points of the chart over the same point of the free plug. -/
theorem up_fib {p r : Pl} (hp : p ∈ Dom) (hr : r ∈ Dom) (lp : 1 / 8 ≤ clock p) (lr : 1 / 8 ≤ clock r)
    (e : up p = up r) : (∃ a : ℂ, a ^ 3 = 1 ∧ r = rot a p) ∨
      1 ≤ clock p ∧ 1 ≤ clock r ∧ sheet p ≠ sheet r ∧
        ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ j, vec (sheet r) (cub r) j = u * vec (sheet p) (cub p) j := by
  have he := congrArg height e
  rw [height_up hp lp, height_up hr lr] at he
  rcases le_or_gt 1 (clock p) with k | k
  · have k' : 1 ≤ clock r := by
      rw [min_eq_right k] at he
      exact he.trans_le (min_le_left _ _)
    have dp := Complex.slitPlane_ne_zero (slit_of hp (by linarith))
    have dr := Complex.slitPlane_ne_zero (slit_of hr (by linarith))
    rw [up_high hp k, up_high hr k', highUp, highUp, pl_val (mem_quad hp k _),
      pl_val (mem_quad hr k' _)] at e
    obtain ⟨u, hu⟩ := (qeq _ _).1 (Sum.inl.inj (Sum.inr.inj e)).symm
    have hu' : ∀ j, vec (sheet r) (cub r) j = (u : ℂ) * vec (sheet p) (cub p) j := fun j ↦
      (congrFun (congrArg Subtype.val hu) j).symm
    by_cases s : sheet p = sheet r
    · left
      have h0 (i : Fin 3) (c : Pl) : vec i c i = (scale c : ℂ) * 2 := by
        change _ * ![2, c.1, c.2] (i - i) = _
        rw [sub_self]; rfl
      have h1 (i : Fin 3) (c : Pl) : vec i c (i + 1) = (scale c : ℂ) * c.1 := by
        change _ * ![2, c.1, c.2] (i + 1 - i) = _
        rw [add_sub_cancel_left]; rfl
      have h2 (i : Fin 3) (c : Pl) : vec i c (i + 2) = (scale c : ℂ) * c.2 := by
        change _ * ![2, c.1, c.2] (i + 2 - i) = _
        rw [add_sub_cancel_left]; rfl
      rw [← s] at hu'
      have a0 := hu' (sheet p)
      have a1 := hu' (sheet p + 1)
      have a2 := hu' (sheet p + 2)
      rw [h0, h0] at a0
      rw [h1, h1] at a1
      rw [h2, h2] at a2
      have sp := scale_pos (cub p)
      have sr := scale_pos (cub r)
      have n := congrArg norm a0
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos sp, abs_of_pos sr,
        Circle.norm_coe, one_mul, Complex.norm_ofNat] at n
      have n' : scale (cub r) = scale (cub p) := by linarith
      have sc : (scale (cub p) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 sp.ne'
      rw [n'] at a0 a1 a2
      have u1 : (u : ℂ) = 1 := by
        refine mul_right_cancel₀ (mul_ne_zero sc two_ne_zero) ?_
        rw [← a0, one_mul]
      rw [u1, one_mul] at a1 a2
      have ce : cub p = cub r := Prod.ext (mul_left_cancel₀ sc a1).symm (mul_left_cancel₀ sc a2).symm
      exact orbit_of ce (prod_of_mark dp (mark_of_sheet dp dr s) ce)
    · exact Or.inr ⟨k, k', s, u, u.norm_coe, hu'⟩
  · left
    have k' : clock r < 1 := by
      rw [min_eq_left k.le] at he
      by_contra z
      rw [min_eq_right (not_lt.1 z)] at he
      linarith
    rw [min_eq_left k.le, min_eq_left k'.le] at he
    rcases le_or_gt (clock p) (1 / 4) with l | l
    · rw [up_low l, up_low (he ▸ l)] at e
      have e' := congrArg Subtype.val (Sum.inl.inj e)
      rw [sh_val hp, sh_val hr] at e'
      have ce := cub_eq hp.1 hr.1 (congrArg Prod.fst e') he
      refine orbit_of ce ?_
      have z : zet p = zet r := congrArg (fun x ↦ x.2.2) e'
      have co : core p = core r := by rw [core, core, disc, disc, ce, he, hgt, hgt, he]
      rw [zet, zet, ← co] at z
      refine mul_right_cancel₀ (fun w ↦ Complex.slitPlane_ne_zero (core_slit hp) ?_) z
      rw [← cube_root (core p), w]
      simp
    · have l' : 1 / 4 < clock r := he ▸ l
      have dp := Complex.slitPlane_ne_zero (slit_of hp l.le)
      have dr := Complex.slitPlane_ne_zero (slit_of hr l'.le)
      have jp : 0 < lev p ∧ lev p < 1 := by
        constructor
        · rw [← Subtype.coe_lt_coe, lev_val l.le k.le, Set.Icc.coe_zero]; linarith
        · rw [← Subtype.coe_lt_coe, lev_val l.le k.le, Set.Icc.coe_one]; linarith
      have jr : 0 < lev r ∧ lev r < 1 := by
        constructor
        · rw [← Subtype.coe_lt_coe, lev_val l'.le k'.le, Set.Icc.coe_zero]; linarith
        · rw [← Subtype.coe_lt_coe, lev_val l'.le k'.le, Set.Icc.coe_one]; linarith
      rw [up_mid hp l.le k.le, up_mid hr l'.le k'.le, tubeUp, tubeUp,
        mid_center (t := ⟨lev p, jp⟩), mid_center (t := ⟨lev r, jr⟩)] at e
      have e' := Sum.inr.inj (Sum.inr.inj e)
      have ce := cub_eq hp.1 hr.1 (congrArg (fun x ↦ x.1.2) e') he
      exact orbit_of ce (prod_of_mark dp (mark_of_sheet dp dr (congrArg (fun x ↦ x.1.1) e')) ce)

end Chiral.Generic
