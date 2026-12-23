-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Law.Low

@[expose] public section

/-! Central projection charts on the lens space. -/

noncomputable section

namespace Chiral.Generic

open Topology LensTower FreePlug CapForm Chiral.Carrier
open scoped ComplexConjugate

/-- Three-dimensional coordinates. -/
abbrev Tri := ℝ × ℂ

/-- Unit points. -/
def One (s : Pl) : Prop := s.1 * conj s.1 + s.2 * conj s.2 = 1

/-- The coordinate along the centre. -/
def pair (s x : Pl) : ℂ := x.1 * conj s.1 + x.2 * conj s.2

/-- The coordinate across the centre. -/
def side (s x : Pl) : ℂ := x.2 * s.1 - x.1 * s.2

/-- The affine three-space through `s`. -/
def gno (s : Pl) (t : Tri) : Pl :=
  ((1 + t.1 * Complex.I) * s.1 - t.2 * conj s.2, (1 + t.1 * Complex.I) * s.2 + t.2 * conj s.1)

/-- Coordinates of a direction. -/
def cog (s : Pl) (x : Pl) : Tri :=
  ((pair s x).im / (pair s x).re, (((pair s x).re)⁻¹ : ℝ) * side s x)

theorem pair_smooth (s : Pl) : ContDiff ℝ 1 (pair s) :=
  (contDiff_fst.mul contDiff_const).add (contDiff_snd.mul contDiff_const)

theorem side_smooth (s : Pl) : ContDiff ℝ 1 (side s) :=
  (contDiff_snd.mul contDiff_const).sub (contDiff_fst.mul contDiff_const)

theorem gno_smooth (s : Pl) : ContDiff ℝ 1 (gno s) := by
  have a : ContDiff ℝ 1 fun t : Tri ↦ (1 + t.1 * Complex.I : ℂ) :=
    contDiff_const.add ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)
  exact ((a.mul contDiff_const).sub (contDiff_snd.mul contDiff_const)).prodMk
    ((a.mul contDiff_const).add (contDiff_snd.mul contDiff_const))

theorem cog_smooth {s x : Pl} (h : (pair s x).re ≠ 0) : ContDiffAt ℝ 1 (cog s) x := by
  have r : ContDiffAt ℝ 1 (fun x ↦ (pair s x).re) x :=
    (Complex.reCLM.contDiff.comp (pair_smooth s)).contDiffAt
  have i : ContDiffAt ℝ 1 (fun x ↦ (pair s x).im) x :=
    (Complex.imCLM.contDiff.comp (pair_smooth s)).contDiffAt
  exact (i.div r h).prodMk
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp x (r.inv h)).mul (side_smooth s).contDiffAt)

theorem pair_gno {s : Pl} (h : One s) (t : Tri) : pair s (gno s t) = 1 + t.1 * Complex.I := by
  unfold One at h
  simp only [pair, gno]
  linear_combination (1 + t.1 * Complex.I) * h

theorem side_gno {s : Pl} (h : One s) (t : Tri) : side s (gno s t) = t.2 := by
  unfold One at h
  simp only [side, gno]
  linear_combination t.2 * h

theorem gno_re {s : Pl} (h : One s) (t : Tri) : (pair s (gno s t)).re = 1 := by
  rw [pair_gno h]; simp

theorem cog_gno {s : Pl} (h : One s) (t : Tri) : cog s (gno s t) = t := by
  rw [cog, gno_re h, side_gno h, pair_gno h]
  ext <;> simp

theorem cog_scale (s x : Pl) {r : ℝ} (hr : r ≠ 0) : cog s (r • x) = cog s x := by
  have a : pair s (r • x) = r * pair s x := by simp [pair]; ring
  have b : side s (r • x) = r * side s x := by simp [side]; ring
  rw [cog, cog, a, b, Complex.re_ofReal_mul, Complex.im_ofReal_mul, mul_div_mul_left _ _ hr]
  refine Prod.ext rfl ?_
  change (((r * (pair s x).re)⁻¹ : ℝ) : ℂ) * (r * side s x) = _
  have : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
  rw [mul_inv]; push_cast; field_simp

theorem gno_cog {s x : Pl} (h : One s) (p : (pair s x).re ≠ 0) : (pair s x).re • gno s (cog s x) = x := by
  unfold One at h
  have c : (((pair s x).re : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 p
  have a : ((pair s x).re : ℂ) * (1 + ((cog s x).1 : ℂ) * Complex.I) = pair s x := by
    rw [cog]; push_cast
    rw [mul_add, mul_one, ← mul_assoc, mul_div_cancel₀ _ c]
    exact Complex.re_add_im _
  have b : ((pair s x).re : ℂ) * (cog s x).2 = side s x := by
    rw [cog]; push_cast
    rw [← mul_assoc, mul_inv_cancel₀ c, one_mul]
  refine Prod.ext ?_ ?_
  · change ((pair s x).re : ℂ) * ((1 + ((cog s x).1 : ℂ) * Complex.I) * s.1 - (cog s x).2 * conj s.2) = _
    calc _ = (((pair s x).re : ℂ) * (1 + ((cog s x).1 : ℂ) * Complex.I)) * s.1 -
          (((pair s x).re : ℂ) * (cog s x).2) * conj s.2 := by ring
      _ = _ := by rw [a, b]; simp only [pair, side]; linear_combination x.1 * h
  · change ((pair s x).re : ℂ) * ((1 + ((cog s x).1 : ℂ) * Complex.I) * s.2 + (cog s x).2 * conj s.1) = _
    calc _ = (((pair s x).re : ℂ) * (1 + ((cog s x).1 : ℂ) * Complex.I)) * s.2 +
          (((pair s x).re : ℂ) * (cog s x).2) * conj s.1 := by ring
      _ = _ := by rw [a, b]; simp only [pair, side]; linear_combination x.2 * h

theorem gno_ne {s : Pl} (h : One s) (t : Tri) : gno s t ≠ 0 := by
  intro k
  have := gno_re h t
  rw [k] at this
  simp [pair] at this

theorem clock_onto {p : Pl} (hp : p ≠ 0) {t : ℝ} (ht : 0 < t) : ∃ r : ℝ, 0 < r ∧ clock (r • p) = t := by
  refine ⟨(t / clock p) ^ (6⁻¹ : ℝ), Real.rpow_pos_of_pos (div_pos ht (clock_pos hp)) _, ?_⟩
  rw [clock_real, ← Real.rpow_natCast, ← Real.rpow_mul (div_pos ht (clock_pos hp)).le]
  norm_num
  exact div_mul_cancel₀ _ (clock_pos hp).ne'

theorem dir_pos {p : Pl} (hp : p ≠ 0) {r : ℝ} (hr : 0 < r) : dir (r • p) = dir p := by
  have n : r • p ≠ 0 := smul_ne_zero hr.ne' hp
  have l : len (r • p) = r * len p := by
    rw [len, len, quad_eq, quad_eq]
    simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [← mul_add, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  have lp : (len p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (len_pos hp).ne'
  have rp : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  refine Subtype.ext ?_
  ext i; fin_cases i
  · change (dir (r • p)).val 0 = (dir p).val 0
    rw [dir_zero n, dir_zero hp, l]
    simp only [Prod.smul_fst, Complex.real_smul]; push_cast; field_simp
  · change (dir (r • p)).val 1 = (dir p).val 1
    rw [dir_one n, dir_one hp, l]
    simp only [Prod.smul_snd, Complex.real_smul]; push_cast; field_simp

/-- Points with the same direction differ by a positive factor. -/
theorem dir_eq {p s : Pl} (hp : p ≠ 0) (hs : s ≠ 0) (e : dir p = dir s) :
    ∃ r : ℝ, 0 < r ∧ s = r • p := by
  obtain ⟨r, hr, c⟩ := clock_onto hp (clock_pos hs)
  exact ⟨r, hr, (dir_det (smul_ne_zero hr.ne' hp) hs c ((dir_pos hp hr).trans e)).symm⟩

/-- Points with the same image in the lens space. -/
theorem nine_eq {p s : Pl} (hp : p ≠ 0) (hs : s ≠ 0) (e : q9 (dir p) = q9 (dir s)) :
    ∃ (a : ℂ) (r : ℝ), a ^ 9 = 1 ∧ 0 < r ∧ s = r • rot a p := by
  obtain ⟨g, hg⟩ := (show ∃ g : G, g • dir p = dir s from Quotient.exact e.symm)
  rw [← dir_smul hp] at hg
  have n : rot (g.val : ℂˣ) p ≠ 0 := by
    intro z
    have := clock_rot (nine_norm (mem_nine g)) p
    rw [z] at this
    exact (clock_pos hp).ne' (this.symm.trans (by simp [clock]))
  obtain ⟨r, hr, h⟩ := dir_eq n hs hg
  exact ⟨_, r, mem_nine g, hr, h⟩

/-- The chart of the lens space at a unit point. -/
def lens3 (s : Pl) (t : Tri) : L9 := q9 (dir (gno s t))

theorem dir_gno_cont {s : Pl} (h : One s) : Continuous fun t ↦ dir (gno s t) :=
  dir_cont.comp_continuous (gno_smooth s).continuous fun t ↦ gno_ne h t

theorem dir_gno_open {s : Pl} (h : One s) : IsOpenEmbedding fun t ↦ dir (gno s t) := by
  let U : Set S3 := {x | 0 < (pair s (x.val 0, x.val 1)).re}
  have hU : IsOpen U := isOpen_lt continuous_const (by unfold pair; fun_prop)
  let v (x : S3) : Pl := (x.val 0, x.val 1)
  have vc : Continuous v := by unfold v; fun_prop
  have dv {p : Pl} (hp : p ≠ 0) : v (dir p) = (len p)⁻¹ • p := by
    refine Prod.ext ?_ ?_
    · change (dir p).val 0 = _
      rw [dir_zero hp]; simp
    · change (dir p).val 1 = _
      rw [dir_one hp]; simp
  have vn (x : S3) : v x ≠ 0 := by
    intro k
    have := (Puncture.sphere_iff _).1 x.2
    rw [show x.val 0 = 0 from congrArg Prod.fst k, show x.val 1 = 0 from congrArg Prod.snd k] at this
    norm_num at this
  have vd (x : S3) : dir (v x) = x := by
    have l : len (v x) = 1 := by
      rw [len, quad_eq, (Puncture.sphere_iff _).1 x.2, Real.sqrt_one]
    refine Subtype.ext ?_
    ext i; fin_cases i
    · change (dir (v x)).val 0 = _
      rw [dir_zero (vn x), l]; simp [v]
    · change (dir (v x)).val 1 = _
      rw [dir_one (vn x), l]; simp [v]
  have inj (t : Tri) : cog s (v (dir (gno s t))) = t := by
    rw [dv (gno_ne h t), cog_scale _ _ (inv_pos.2 (len_pos (gno_ne h t))).ne', cog_gno h]
  have mem (t : Tri) : dir (gno s t) ∈ U := by
    change 0 < (pair s (v (dir (gno s t)))).re
    have : pair s (v (dir (gno s t))) = ((len (gno s t))⁻¹ : ℝ) * pair s (gno s t) := by
      rw [dv (gno_ne h t)]; simp [pair]; ring
    rw [this, Complex.re_ofReal_mul, gno_re h, mul_one]
    exact inv_pos.2 (len_pos (gno_ne h t))
  refine .of_continuous_injective_isOpenMap (dir_gno_cont h)
    (Function.LeftInverse.injective (g := fun x ↦ cog s (v x)) inj) fun O hO ↦ ?_
  have e : (fun t ↦ dir (gno s t)) '' O = U ∩ (fun x ↦ cog s (v x)) ⁻¹' O := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨mem t, by change cog s _ ∈ O; rwa [inj]⟩
    · rintro ⟨hx, ho⟩
      refine ⟨_, ho, ?_⟩
      change dir (gno s (cog s (v x))) = x
      have hx' : 0 < (pair s (v x)).re := hx
      rw [← dir_pos (gno_ne h _) hx', gno_cog h hx'.ne', vd]
  rw [e]
  refine ContinuousOn.isOpen_inter_preimage (fun x hx ↦ ?_) hU hO
  have hx' : 0 < (pair s (v x)).re := hx
  exact ((cog_smooth hx'.ne').continuousAt.comp (f := v) vc.continuousAt).continuousWithinAt

/-- The charts of the lens space. -/
def Lens3 (q : Tri → L9) (_ : Tri) : Prop := ∃ s, One s ∧ q = lens3 s

theorem lens3_local {s : Pl} (h : One s) : IsLocalHomeomorph (lens3 s) :=
  covering9.isCoveringMap.isLocalHomeomorph.comp (dir_gno_open h).isLocalHomeomorph

theorem Lens3.soft : Soft Lens3 where
  emb := by
    rintro q u ⟨s, h, rfl⟩
    obtain ⟨e, hu, he⟩ := lens3_local h u
    exact ⟨e, hu, fun x _ ↦ ⟨(congrFun he x).symm, s, h, rfl⟩⟩
  join := by
    rintro q u q' u' ⟨s, h, rfl⟩ ⟨s', h', rfl⟩ e
    obtain ⟨a, r, a9, hr, e⟩ := nine_eq (gno_ne h u) (gno_ne h' u') e
    let g (t : Tri) : Tri := cog s' (rot a (gno s t))
    have e' : rot a (gno s u) = r⁻¹ • gno s' u' := by rw [e, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    have pr (x : Pl) (r : ℝ) : pair s' (r • x) = r * pair s' x := by simp [pair]; ring
    have pos : 0 < (pair s' (rot a (gno s u))).re := by
      rw [e', pr, Complex.re_ofReal_mul, gno_re h', mul_one]; exact inv_pos.2 hr
    have rs : ContDiff ℝ 1 (rot a) := by
      exact (contDiff_const.mul contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)
    have gs : ContDiffAt ℝ 1 g u :=
      ContDiffAt.comp (f := fun t ↦ rot a (gno s t)) u (cog_smooth pos.ne') (rs.comp (gno_smooth s)).contDiffAt
    refine ⟨g, gs, ?_, ?_⟩
    · change cog s' (rot a (gno s u)) = u'
      rw [e', cog_scale _ _ (inv_pos.2 hr).ne', cog_gno h']
    · have c : Continuous fun t ↦ (pair s' (rot a (gno s t))).re :=
        Complex.continuous_re.comp ((pair_smooth s').continuous.comp
          (rs.continuous.comp (gno_smooth s).continuous))
      filter_upwards [(isOpen_lt continuous_const c).mem_nhds pos] with t ht
      have ht' : 0 < (pair s' (rot a (gno s t))).re := ht
      change q9 (dir (gno s' (cog s' (rot a (gno s t))))) = q9 (dir (gno s t))
      rw [← dir_pos (gno_ne h' _) ht', gno_cog h' ht'.ne', q9_rot a9 (gno_ne h t)]

end Chiral.Generic
