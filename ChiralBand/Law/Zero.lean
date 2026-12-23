-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Law.Cup

@[expose] public section

/-! Every zero of the section on the free plug lies in the chart. -/

noncomputable section

namespace Chiral.Generic

open Topology LensTower FreePlug DoubleCyl CapForm GlueCover
open scoped unitInterval ComplexConjugate

variable {ω : ℂ}

theorem low_slit (h : IsPrimitiveRoot ω 3) {c : Pl} (c0 : c ≠ 0) (a : ‖c.1‖ ≤ 2) (b : ‖c.2‖ ≤ 2)
    (e : low ω c = 0) : c.1 * c.2 ∈ Complex.slitPlane := by
  by_contra k
  rw [Complex.mem_slitPlane_iff_not_le_zero, not_not] at k
  obtain ⟨r, r0, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ c.1 * c.2 = -(r : ℂ) := by
    refine ⟨-(c.1 * c.2).re, ?_, ?_⟩
    · have := (Complex.le_def.1 k).1
      simp only [Complex.zero_re] at this
      linarith
    · have := (Complex.le_def.1 k).2
      simp only [Complex.zero_im] at this
      apply Complex.ext <;> simp [this]
  have hw : conj ω = ω ^ 2 := conj_root h
  have h3 : ω ^ 3 = 1 := h.pow_eq_one
  have hs := sum_root h
  have n1 : c.1 * conj c.1 = ((‖c.1‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have n2 : c.2 * conj c.2 = ((‖c.2‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hr' : conj c.1 * conj c.2 = -(r : ℂ) := by
    rw [← map_mul, hr, map_neg, Complex.conj_ofReal]
  have key : ‖c.1‖ ^ 2 + r + ‖c.2‖ ^ 2 = ‖c.1‖ ^ 2 * ‖c.2‖ ^ 2 / 4 := by
    have e1 : c.1 + ω ^ 2 * conj c.2 = -(ω / 2 * (conj c.1 * c.2)) := by
      rw [low] at e; linear_combination e
    have e2 := congrArg conj e1
    simp only [map_add, map_mul, map_neg, map_div₀, map_pow, hw, Complex.conj_conj, map_ofNat] at e2
    have e3 := congrArg₂ (· * ·) e1 e2
    beta_reduce at e3
    apply Complex.ofReal_injective
    push_cast at n1 n2 ⊢
    have h4 : ω ^ 4 = ω := by rw [show 4 = 3 + 1 from rfl, pow_succ, h3, one_mul]
    have h6 : ω ^ 6 = 1 := by rw [show 6 = 3 * 2 from rfl, pow_mul, h3, one_pow]
    linear_combination e3 + (-1 + conj c.2 * c.2 / 4 * ω ^ 3) * n1 +
      (-ω ^ 6 + (‖c.1‖ : ℂ) ^ 2 * ω ^ 3 / 4) * n2 - ω ^ 4 * hr - ω ^ 2 * hr' +
      (r : ℂ) * hs + (r : ℂ) * h4 - (‖c.2‖ : ℂ) ^ 2 * h6 +
      ((‖c.1‖ : ℂ) ^ 2 * (‖c.2‖ : ℂ) ^ 2 / 4) * h3
  have rr : r = ‖c.1‖ * ‖c.2‖ := by
    rw [← norm_mul, hr, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg r0]
  have p1 := norm_nonneg c.1
  have p2 := norm_nonneg c.2
  have q : ‖c.1‖ * ‖c.2‖ ≤ 4 := by nlinarith
  have q0 : 0 ≤ ‖c.1‖ * ‖c.2‖ := by positivity
  have z : ‖c.1‖ ^ 2 + ‖c.2‖ ^ 2 ≤ 0 := by nlinarith
  apply c0
  have z1 : ‖c.1‖ = 0 := by nlinarith
  have z2 : ‖c.2‖ = 0 := by nlinarith
  exact Prod.ext (norm_eq_zero.1 z1) (norm_eq_zero.1 z2)

theorem cub_lift {c : Pl} {z : ℂ} (e : z ^ 3 = c.1 * c.2) : ∃ p : Pl, cub p = c ∧ p.1 * conj p.2 = z := by
  obtain ⟨a, b, u, v, w⟩ := cube_lift_pair _ _ _ e
  exact ⟨(a, b), Prod.ext u v, w⟩

theorem quad_at {r : ℝ} (hr : 0 ≤ r) (x : S3) : quad (at_ r x) = r := by
  have s := (Puncture.sphere_iff _).1 x.2
  rw [quad_eq]
  simp only [at_, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg r),
    mul_pow, Real.sq_sqrt hr]
  rw [← mul_add, s, mul_one]

theorem dir_at {r : ℝ} (hr : 0 < r) (x : S3) : dir (at_ r x) = x := by
  have q := quad_at hr.le x
  have n : at_ r x ≠ 0 := by
    intro e
    rw [e, quad_eq] at q
    simp at q
    exact hr.ne q
  have l : (len (at_ r x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (len_pos n).ne'
  have l' : (len (at_ r x) : ℂ) = (√r : ℂ) := by rw [len, q]
  apply s3_eq
  · rw [dir_zero n]
    change _ * ((√r : ℂ) * _) = _
    rw [l'] at l ⊢
    rw [inv_mul_cancel_left₀ l]
  · rw [dir_one n]
    change _ * ((√r : ℂ) * _) = _
    rw [l'] at l ⊢
    rw [inv_mul_cancel_left₀ l]

theorem mem_of_small {p : Pl} (h0 : 0 < clock p) (h1 : clock p ≤ 1)
    (s : disc p ∈ Complex.slitPlane) : p ∈ Dom := by
  have q := quad_cub p
  rw [quad_eq] at q
  have a := sq_nonneg ‖(cub p).1‖
  have b := sq_nonneg ‖(cub p).2‖
  refine ⟨?_, Or.inr s, by linarith, by linarith⟩
  rintro rfl
  simp [clock] at h0

theorem small_norm {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (x : S3) :
    ‖(at_ r x).1‖ ≤ 2 ∧ ‖(at_ r x).2‖ ≤ 2 := by
  have q := quad_at h0 x
  rw [quad_eq] at q
  constructor <;> nlinarith [sq_nonneg ‖(at_ r x).1‖, sq_nonneg ‖(at_ r x).2‖,
    norm_nonneg (at_ r x).1, norm_nonneg (at_ r x).2]

theorem at_ne {r : ℝ} (hr : 0 < r) (x : S3) : at_ r x ≠ 0 := by
  intro e
  have q := quad_at hr.le x
  rw [e, quad_eq] at q
  simp at q
  exact hr.ne q

theorem zero_left (h : IsPrimitiveRoot ω 3) (s : Shell) (e : plug h.pow_eq_one (left _ _ s) = 0) :
    ∃ p ∈ Dom, 1 / 8 ≤ clock p ∧ up p = left _ _ s := by
  obtain ⟨⟨x, t, ζ⟩, hs⟩ := s
  have t0 : (0 : ℝ) ≤ t := t.2.1
  have t1 : (t : ℝ) ≤ 1 := t.2.2
  rw [plug_left] at e
  change low ω (at_ ((2 - (t : ℝ)) / 8) x) = 0 at e
  change ζ ^ 3 = rhs x t at hs
  set r : ℝ := (2 - (t : ℝ)) / 8 with hr
  have r0 : 0 < r := by linarith
  have r1 : r ≤ 1 := by linarith
  obtain ⟨b1, b2⟩ := small_norm r0.le r1 x
  have sl := low_slit h (at_ne r0 x) b1 b2 e
  have d0 := Complex.slitPlane_ne_zero sl
  set c := at_ r x with hc
  have qc : quad c = r := quad_at r0.le x
  have cr : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 r0.ne'
  have dx : c.1 * c.2 = r * (x.val 0 * x.val 1) := by
    have : ((√r : ℝ) : ℂ) ^ 2 = r := by rw [← Complex.ofReal_pow, Real.sq_sqrt r0.le]
    rw [hc, at_]
    linear_combination (x.val 0 * x.val 1) * this
  set k : ℂ := (1 - (cutoff t : ℂ)) / (c.1 * c.2) + (cutoff t : ℂ) / (r : ℂ) with hk
  have zk : ζ ^ 3 = c.1 * c.2 * k := by
    have : (x.val 0 * x.val 1 : ℂ) ≠ 0 := by
      intro e
      rw [dx, e, mul_zero] at d0
      exact d0 rfl
    have a0 := left_ne_zero_of_mul this
    have b0 := right_ne_zero_of_mul this
    rw [hs, rhs, hk, dx]
    field_simp
  have k0 : k ≠ 0 := by
    obtain ⟨c0, c1⟩ := cutoff_bounds t
    have i := inv_slit sl
    have ek : k = ((1 - cutoff t : ℝ) : ℂ) * (c.1 * c.2)⁻¹ + ((cutoff t / r : ℝ) : ℂ) := by
      rw [hk]; push_cast; ring
    intro kz
    rw [ek] at kz
    rcases c1.lt_or_eq with s | s
    · have : (c.1 * c.2)⁻¹ = ((-(cutoff t / r) / (1 - cutoff t) : ℝ) : ℂ) := by
        have : ((1 - cutoff t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
        rw [Complex.ofReal_div, eq_div_iff this, Complex.ofReal_neg]
        linear_combination kz
      rw [this, Complex.ofReal_mem_slitPlane] at i
      have : -(cutoff t / r) / (1 - cutoff t) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (div_nonneg c0 r0.le)) (by linarith)
      linarith
    · rw [s] at kz
      simp at kz
      exact r0.ne' kz
  have kr : k ^ (3⁻¹ : ℂ) ≠ 0 := fun e ↦ k0 (by rw [← cube_root k, e]; simp)
  obtain ⟨p, pc, pz⟩ := cub_lift (c := c) (z := ζ / k ^ (3⁻¹ : ℂ)) (by
    rw [div_pow, cube_root, zk, mul_div_cancel_right₀ _ k0])
  have cp : clock p = r := by rw [← quad_cub, pc, qc]
  have dp : disc p ∈ Complex.slitPlane := by rw [disc, pc]; exact sl
  have mp : p ∈ Dom := mem_of_small (by rw [cp]; exact r0) (by rw [cp]; exact r1) dp
  have hp : hgt p = t := by
    apply Subtype.ext
    rw [hgt_val (by rw [cp]; linarith) (by rw [cp]; linarith), cp, hr]
    ring
  refine ⟨p, mp, by rw [cp]; linarith, ?_⟩
  rw [up_low (by rw [cp]; linarith)]
  refine congrArg _ (Subtype.ext ?_)
  rw [sh_val mp, pc, hp, dir_at r0]
  have ck : core p = k := by rw [core, hp, disc, pc, cp]
  rw [zet, ck, pz, div_mul_cancel₀ _ kr]

theorem zero_mid (h : IsPrimitiveRoot ω 3) (i : Fin 3) (x : S3) (t : I)
    (e : plug h.pow_eq_one (mid (seams inner) (seams FreePlug.face) (seam i x, t)) = 0) :
    ∃ p ∈ Dom, 1 / 8 ≤ clock p ∧ up p = mid (seams inner) (seams FreePlug.face) (seam i x, t) := by
  have t0 : (0 : ℝ) ≤ t := t.2.1
  have t1 : (t : ℝ) ≤ 1 := t.2.2
  replace e := (plug_mid h.pow_eq_one i x t).symm.trans e
  rw [mul_eq_zero, or_iff_right (coef_ne h.pow_eq_one _ _)] at e
  set r : ℝ := (1 + 3 * (t : ℝ)) / 4 with hr
  have r0 : 0 < r := by linarith
  have r1 : r ≤ 1 := by linarith
  obtain ⟨b1, b2⟩ := small_norm r0.le r1 x
  have sl := low_slit h (at_ne r0 x) b1 b2 e
  have d0 := Complex.slitPlane_ne_zero sl
  set c := at_ r x with hc
  have qc : quad c = r := quad_at r0.le x
  have k0 := inv_ne_zero d0
  have kr : ((c.1 * c.2)⁻¹) ^ (3⁻¹ : ℂ) ≠ 0 := fun e ↦ k0 (by rw [← cube_root (c.1 * c.2)⁻¹, e]; simp)
  obtain ⟨p, pc, pz⟩ := cub_lift (c := c) (z := root (label i) / ((c.1 * c.2)⁻¹) ^ (3⁻¹ : ℂ)) (by
    rw [div_pow, cube_root, root_cube, one_div, inv_inv])
  have cp : clock p = r := by rw [← quad_cub, pc, qc]
  have dp : disc p ∈ Complex.slitPlane := by rw [disc, pc]; exact sl
  have mp : p ∈ Dom := mem_of_small (by rw [cp]; exact r0) (by rw [cp]; exact r1) dp
  have hp : lev p = t := by
    apply Subtype.ext
    rw [lev_val (by rw [cp]; linarith) (by rw [cp]; linarith), cp, hr]
    ring
  have si : sheet p = i := by
    refine label.injective (root_inj ?_)
    rw [sheet_root (Complex.slitPlane_ne_zero dp), mark, pz, disc, pc, div_mul_cancel₀ _ kr]
  refine ⟨p, mp, by rw [cp]; linarith, ?_⟩
  rw [up_mid mp (by rw [cp]; linarith) (by rw [cp]; linarith), tubeUp, si, pc, dir_at r0, hp]

theorem zero_right (h : IsPrimitiveRoot ω 3) (v : Frame)
    (e : plug h.pow_eq_one (right (seams inner) (seams FreePlug.face) (q v)) = 0) :
    ∃ p ∈ Dom, 1 / 8 ≤ clock p ∧ up p = right (seams inner) (seams FreePlug.face) (q v) := by
  rw [plug_right] at e
  obtain ⟨b, s⟩ := (frame_iff _).1 v.2
  obtain ⟨i, hi⟩ := Finite.exists_max fun j ↦ ‖v.val j‖
  have ss : ‖v.val i‖ ^ 2 + ‖v.val (i + 1)‖ ^ 2 + ‖v.val (i + 2)‖ ^ 2 = 5 := by
    rw [← s, Fin.sum_univ_three]
    fin_cases i <;> simp <;> ring
  have p0 := norm_nonneg (v.val i)
  have p1 := norm_nonneg (v.val (i + 1))
  have p2 := norm_nonneg (v.val (i + 2))
  have m1 := hi (i + 1)
  have m2 := hi (i + 2)
  have n0 : 0 < ‖v.val i‖ := by nlinarith
  have v0 : v.val i ≠ 0 := norm_pos_iff.1 n0
  set c : Pl := (2 * v.val (i + 1) / v.val i, 2 * v.val (i + 2) / v.val i) with hc
  have c1 : ‖c.1‖ = 2 * ‖v.val (i + 1)‖ / ‖v.val i‖ := by simp [hc]
  have c2 : ‖c.2‖ = 2 * ‖v.val (i + 2)‖ / ‖v.val i‖ := by simp [hc]
  have b1 : ‖c.1‖ ≤ 2 := by rw [c1, div_le_iff₀ n0]; linarith
  have b2 : ‖c.2‖ ≤ 2 := by rw [c2, div_le_iff₀ n0]; linarith
  have qc : (4 + quad c) * ‖v.val i‖ ^ 2 = 20 := by
    rw [quad_eq, c1, c2]
    field_simp
    linarith
  have bi := b i
  have q1 : 1 ≤ quad c := by
    have : ‖v.val i‖ ^ 2 ≤ 4 := by nlinarith
    have := quad_nonneg c
    nlinarith
  have sc : scale c = ‖v.val i‖ / 2 := by
    refine (pow_left_inj₀ (scale_pos c).le (by positivity) two_ne_zero).1 ?_
    have := scale_sq c
    have := quad_nonneg c
    have n : 4 + quad c ≠ 0 := by positivity
    apply mul_right_cancel₀ n
    linarith
  set g : ℂ := ‖v.val i‖ / v.val i with hg
  have ng : ‖g‖ = 1 := by rw [hg]; simp [n0.ne']
  have vc : ∀ j, vec i c j = g * v.val j := by
    have three (P : Fin 3 → Prop) (a0 : P i) (a1 : P (i + 1)) (a2 : P (i + 2)) : ∀ j, P j := by
      intro j
      fin_cases i <;> fin_cases j <;> assumption
    refine three _ ?_ ?_ ?_
    · change (scale c : ℂ) * ![2, c.1, c.2] (i - i) = _
      rw [sub_self, sc, hg]
      push_cast
      field_simp
    · change (scale c : ℂ) * ![2, c.1, c.2] (i + 1 - i) = _
      rw [add_sub_cancel_left, sc, hg]
      change _ * (2 * v.val (i + 1) / v.val i) = _
      push_cast
      field_simp
    · change (scale c : ℂ) * ![2, c.1, c.2] (i + 2 - i) = _
      rw [add_sub_cancel_left, sc, hg]
      change _ * (2 * v.val (i + 2) / v.val i) = _
      push_cast
      field_simp
  have lz : low ω c = 0 := by
    have f := frameSec_vec i c h.pow_eq_one
    have a := frameSec_phase ω ⟨g, mem_sphere_zero_iff_norm.2 ng⟩ v
    have : (vec i c) = (phase ⟨g, mem_sphere_zero_iff_norm.2 ng⟩ v).val := funext vc
    rw [this, a, e] at f
    have w0 : ω ≠ 0 := h.ne_zero (by decide)
    have s0 : (scale c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (scale_pos c).ne'
    rcases mul_eq_zero.1 f.symm with f | f
    · exact absurd f (pow_ne_zero _ w0)
    · exact (mul_eq_zero.1 f).resolve_left (pow_ne_zero _ s0)
  have cn : c ≠ 0 := by
    intro z
    rw [z, quad_eq] at q1
    norm_num at q1
  have sl := low_slit h cn b1 b2 lz
  have d0 := Complex.slitPlane_ne_zero sl
  have k0 := inv_ne_zero d0
  have kr : ((c.1 * c.2)⁻¹) ^ (3⁻¹ : ℂ) ≠ 0 := fun e ↦ k0 (by rw [← cube_root (c.1 * c.2)⁻¹, e]; simp)
  obtain ⟨p, pc, pz⟩ := cub_lift (c := c) (z := root (label i) / ((c.1 * c.2)⁻¹) ^ (3⁻¹ : ℂ)) (by
    rw [div_pow, cube_root, root_cube, one_div, inv_inv])
  have cp : clock p = quad c := by rw [← quad_cub, pc]
  have dp : disc p ∈ Complex.slitPlane := by rw [disc, pc]; exact sl
  have qe := quad_eq c
  have mp : p ∈ Dom := by
    refine ⟨?_, Or.inr dp, ?_, ?_⟩
    · rintro rfl
      apply cn
      rw [← pc]
      simp [cub]
    · rw [pc, cp]
      rcases q1.eq_or_lt with z | z <;> nlinarith [norm_nonneg c.1, norm_nonneg c.2, sq_nonneg ‖c.2‖]
    · rw [pc, cp]
      rcases q1.eq_or_lt with z | z <;> nlinarith [norm_nonneg c.1, norm_nonneg c.2, sq_nonneg ‖c.1‖]
  have si : sheet p = i := by
    refine label.injective (root_inj ?_)
    rw [sheet_root (Complex.slitPlane_ne_zero dp), mark, pz, disc, pc, div_mul_cancel₀ _ kr]
  refine ⟨p, mp, by rw [cp]; linarith, ?_⟩
  rw [up_high mp (by rw [cp]; exact q1), highUp, pl_val (mem_quad mp (by rw [cp]; exact q1) _)]
  refine congrArg _ ((qeq _ _).2 ⟨⟨g, mem_sphere_zero_iff_norm.2 ng⟩, Subtype.ext (funext fun j ↦ ?_)⟩)
  change g * v.val j = vec (sheet p) (cub p) j
  rw [si, pc, vc]

/-- Every zero of the section on the free plug is in the chart. -/
theorem plug_zero (h : IsPrimitiveRoot ω 3) (y : Upper) (e : plug h.pow_eq_one y = 0) :
    ∃ p ∈ Dom, 1 / 8 ≤ clock p ∧ up p = y := by
  revert e
  refine cases (P := fun y ↦ plug h.pow_eq_one y = 0 → ∃ p ∈ Dom, 1 / 8 ≤ clock p ∧ up p = y)
    _ _ y (fun s e ↦ zero_left h s e) (fun a ↦ ?_) (fun l t e ↦ ?_)
  · obtain ⟨v, rfl⟩ := FreePlug.quotient.surjective a
    exact zero_right h v
  · rw [← mid_center] at e ⊢
    obtain ⟨i, x⟩ := l
    exact zero_mid h i x t.val e

end Chiral.Generic
