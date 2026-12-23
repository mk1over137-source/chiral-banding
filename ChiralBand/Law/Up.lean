-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Law.CapSec

@[expose] public section

/-! Coordinates for one chart of the whole free plug, taken from the lens collar.

The chart itself is defined in `Cup.lean`. It sends `p` to the point of the free
plug with coordinates `cub p`. On the shell the third coordinate is `zet p`, which
is `p.1 * conj p.2` times a principal cube root, and this fixes the number `sheet p`
of the inner cylinder and of the face of the plane. -/

noncomputable section

namespace Chiral.Generic

open Topology LensTower FreePlug DoubleCyl CapForm GlueCover
open scoped unitInterval ComplexConjugate

/-- The point of the sphere in the direction of `p`. -/
def dir (p : Pl) : S3 := by
  classical exact
  if h : p ≠ 0 then ⟨!₂[(len p : ℂ)⁻¹ * p.1, (len p : ℂ)⁻¹ * p.2], (Puncture.sphere_iff _).mpr (by
    change ‖(len p : ℂ)⁻¹ * p.1‖ ^ 2 + ‖(len p : ℂ)⁻¹ * p.2‖ ^ 2 = 1
    have l := len_pos h
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos l]
    have q : len p ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
      rw [len, Real.sq_sqrt (quad_pos h).le, quad_eq]
    field_simp
    linarith)⟩
  else ⟨!₂[1, 0], (Puncture.sphere_iff _).mpr (by
    change ‖(1 : ℂ)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 = 1
    simp)⟩

theorem dir_zero {p : Pl} (h : p ≠ 0) : (dir p).val 0 = (len p : ℂ)⁻¹ * p.1 := by
  rw [dir, dite_eq_left h]; rfl

theorem dir_one {p : Pl} (h : p ≠ 0) : (dir p).val 1 = (len p : ℂ)⁻¹ * p.2 := by
  rw [dir, dite_eq_left h]; rfl

theorem dir_cont : ContinuousOn dir {p | p ≠ 0} := by
  refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
  have l : ContinuousOn (fun p : Pl ↦ (len p : ℂ)⁻¹) {p | p ≠ 0} := by
    refine ContinuousOn.inv₀ (Complex.continuous_ofReal.comp_continuousOn fun p hp ↦
      (len_smooth hp).continuousAt.continuousWithinAt) fun p hp ↦ ?_
    exact Complex.ofReal_ne_zero.2 (len_pos hp).ne'
  have c : ContinuousOn (fun p : Pl ↦ (!₂[(len p : ℂ)⁻¹ * p.1, (len p : ℂ)⁻¹ * p.2] : V)) {p | p ≠ 0} := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℂ)).comp_continuousOn ?_
    refine continuousOn_pi.2 fun i ↦ ?_
    fin_cases i
    · exact l.mul continuousOn_fst
    · exact l.mul continuousOn_snd
  refine c.congr fun p hp ↦ ?_
  have hp' : p ≠ 0 := hp
  change (dir p).val = _
  rw [dir, dite_eq_left hp']

theorem at_dir {p : Pl} (h : p ≠ 0) : at_ (quad p) (dir p) = p := by
  have l : (len p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (len_pos h).ne'
  rw [at_, dir_zero h, dir_one h]
  change ((len p : ℂ) * _, (len p : ℂ) * _) = p
  rw [mul_inv_cancel_left₀ l, mul_inv_cancel_left₀ l]

theorem quad_cub (p : Pl) : quad (cub p) = clock p := by
  rw [quad_eq, clock_eq, cub]
  simp only [norm_pow, Complex.norm_conj]
  ring

theorem cub_ne' {p : Pl} (h : p ≠ 0) : cub p ≠ 0 := by
  intro e
  have a := congrArg Prod.fst e
  have b := congrArg Prod.snd e
  simp only [cub, Prod.fst_zero, Prod.snd_zero, pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, map_eq_zero] at a b
  exact h (Prod.ext a b)

theorem clock_pos {p : Pl} (h : p ≠ 0) : 0 < clock p := by
  rw [← quad_cub]
  exact quad_pos (cub_ne' h)

theorem cub_cont : Continuous cub := cub_smooth.continuous

theorem clock_cont : Continuous clock := clock_smooth.continuous

theorem dir_mul {c : Pl} (h : c ≠ 0) :
    (dir c).val 0 * (dir c).val 1 = c.1 * c.2 / (quad c : ℂ) := by
  have l : (len c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (len_pos h).ne'
  have q : (quad c : ℂ) = (len c : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, len, Real.sq_sqrt (quad_pos h).le]
  rw [dir_zero h, dir_one h, q]
  field_simp

/-- The product of the two cubes. -/
def disc (p : Pl) : ℂ := (cub p).1 * (cub p).2

theorem disc_eq (p : Pl) : disc p = (p.1 * conj p.2) ^ 3 := by
  rw [disc, cub]; ring

theorem disc_cont : Continuous disc := by
  unfold disc
  exact (continuous_fst.comp cub_cont).mul (continuous_snd.comp cub_cont)

/-- The height in the shell. -/
def hgt (p : Pl) : I := Set.projIcc 0 1 zero_le_one (2 - 8 * clock p)

theorem hgt_cont : Continuous hgt :=
  continuous_projIcc.comp (continuous_const.sub (continuous_const.mul clock_cont))

theorem hgt_val {p : Pl} (a : 1 / 8 ≤ clock p) (b : clock p ≤ 1 / 4) : (hgt p : ℝ) = 2 - 8 * clock p := by
  rw [hgt, Set.projIcc_of_mem zero_le_one (x := 2 - 8 * clock p) ⟨by linarith, by linarith⟩]

/-- The number under the cube root. -/
def core (p : Pl) : ℂ :=
  (1 - (cutoff (hgt p) : ℂ)) / disc p + (cutoff (hgt p) : ℂ) / (clock p : ℂ)

/-- The third coordinate. -/
def zet (p : Pl) : ℂ := p.1 * conj p.2 * core p ^ (3⁻¹ : ℂ)

theorem cube_root (c : ℂ) : (c ^ (3⁻¹ : ℂ)) ^ 3 = c := by
  have := Complex.cpow_nat_inv_pow c (n := 3) (by decide)
  rwa [Nat.cast_ofNat] at this

theorem cutoff_high {p : Pl} (h : clock p ≤ 1 / 6) : cutoff (hgt p) = 1 := by
  have : (2 : ℝ) / 3 ≤ hgt p := by
    rw [hgt, Set.coe_projIcc]
    refine le_max_of_le_right (le_min (by norm_num) (by linarith))
  rw [cutoff, min_eq_left (le_max_of_le_right (by linarith))]

/-- The part of the plane covered by the chart. -/
def Dom : Set Pl := {p | p ≠ 0 ∧ (clock p < 1 / 6 ∨ disc p ∈ Complex.slitPlane) ∧
  5 * ‖(cub p).1‖ ^ 2 < 4 * (4 + clock p) ∧ 5 * ‖(cub p).2‖ ^ 2 < 4 * (4 + clock p)}

theorem Dom.open : IsOpen Dom := by
  have c := clock_cont
  have a : Continuous fun p ↦ 5 * ‖(cub p).1‖ ^ 2 :=
    continuous_const.mul ((continuous_fst.comp cub_cont).norm.pow 2)
  have b : Continuous fun p ↦ 5 * ‖(cub p).2‖ ^ 2 :=
    continuous_const.mul ((continuous_snd.comp cub_cont).norm.pow 2)
  have d : Continuous fun p ↦ 4 * (4 + clock p) := continuous_const.mul (continuous_const.add c)
  refine isOpen_ne.inter (((isOpen_lt c continuous_const).union
    (Complex.isOpen_slitPlane.preimage disc_cont)).inter
    ((isOpen_lt a d).inter (isOpen_lt b d)))

theorem Dom.slit {p : Pl} (h : p ∈ Dom) (l : 1 / 6 ≤ clock p) : disc p ∈ Complex.slitPlane :=
  h.2.1.resolve_left (not_lt.2 l)

theorem zet_cube {p : Pl} (h : p ∈ Dom) : zet p ^ 3 = rhs (dir (cub p)) (hgt p) := by
  have c0 : (clock p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (clock_pos h.1).ne'
  rw [zet, mul_pow, cube_root, ← disc_eq, rhs, dir_mul (cub_ne' h.1), quad_cub, core]
  change _ = 1 - (cutoff (hgt p) : ℂ) + (cutoff (hgt p) : ℂ) * (disc p / clock p)
  rcases h.2.1 with l | l
  · rw [cutoff_high l.le]
    simp
    ring
  · have d0 := Complex.slitPlane_ne_zero l
    field_simp

theorem inv_slit {z : ℂ} (l : z ∈ Complex.slitPlane) : z⁻¹ ∈ Complex.slitPlane := by
  have d0 := Complex.slitPlane_ne_zero l
  rcases l with l | l
  · exact Or.inl (by rw [Complex.inv_re]; exact div_pos l (Complex.normSq_pos.2 d0))
  · refine Or.inr ?_
    rw [Complex.inv_im]
    exact div_ne_zero (neg_ne_zero.2 l) (Complex.normSq_pos.2 d0).ne'

theorem core_slit {p : Pl} (h : p ∈ Dom) : core p ∈ Complex.slitPlane := by
  have k := clock_pos h.1
  rcases h.2.1 with l | l
  · rw [core, cutoff_high l.le, Complex.ofReal_one, sub_self, zero_div, zero_add, one_div,
      ← Complex.ofReal_inv]
    exact Complex.ofReal_mem_slitPlane.2 (inv_pos.2 k)
  · obtain ⟨b0, b1⟩ := cutoff_bounds (hgt p)
    have i := inv_slit l
    have e : core p = ((1 - cutoff (hgt p) : ℝ) : ℂ) * (disc p)⁻¹ +
        ((cutoff (hgt p) / clock p : ℝ) : ℂ) := by
      rw [core]; push_cast; ring
    rw [e]
    have nn : 0 ≤ cutoff (hgt p) / clock p := div_nonneg b0 k.le
    rcases b1.lt_or_eq with s | s
    · rcases i with i | i
      · refine Or.inl ?_
        rw [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
        exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) i) nn
      · refine Or.inr ?_
        rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]
        exact mul_ne_zero (by linarith) i
    · rw [s]
      refine Or.inl ?_
      simpa using k

theorem core_cont : ContinuousOn core Dom := by
  intro p h
  refine ContinuousAt.continuousWithinAt ?_
  have c0 : (clock p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (clock_pos h.1).ne'
  have cc : Continuous fun p ↦ (clock p : ℂ) := Complex.continuous_ofReal.comp clock_cont
  have ct : Continuous fun p ↦ (cutoff (hgt p) : ℂ) :=
    Complex.continuous_ofReal.comp (cutoff_continuous.comp hgt_cont)
  rcases h.2.1 with l | l
  · have e : core =ᶠ[𝓝 p] fun p ↦ (clock p : ℂ)⁻¹ := by
      filter_upwards [(isOpen_lt clock_cont continuous_const).mem_nhds l] with q hq
      rw [core, cutoff_high (le_of_lt hq)]
      simp
    exact (cc.continuousAt.inv₀ c0).congr e.symm
  · have d0 := Complex.slitPlane_ne_zero l
    exact ((continuous_const.sub ct).continuousAt.div disc_cont.continuousAt d0).add
      (ct.continuousAt.div cc.continuousAt c0)

theorem zet_cont : ContinuousOn zet Dom := by
  have m : Continuous fun p : Pl ↦ p.1 * conj p.2 := by fun_prop
  exact m.continuousOn.mul (core_cont.cpow continuousOn_const fun p h ↦ core_slit h)

/-- The point of the shell. -/
def sh (p : Pl) : Shell := by
  classical exact
  if h : zet p ^ 3 = rhs (dir (cub p)) (hgt p) then ⟨(dir (cub p), hgt p, zet p), h⟩ else
    FreePlug.inner 0 (dir p)

theorem sh_val {p : Pl} (h : p ∈ Dom) : (sh p).val = (dir (cub p), hgt p, zet p) := by
  rw [sh, dite_eq_left (zet_cube h)]

theorem sh_cont : ContinuousOn sh Dom := by
  refine (IsInducing.subtypeVal (t := {p : S3 × I × ℂ | p.2.2 ^ 3 = rhs p.1 p.2.1})).continuousOn_iff.2
    (ContinuousOn.congr ?_ fun p h ↦ sh_val h)
  refine ContinuousOn.prodMk ?_ (hgt_cont.continuousOn.prodMk zet_cont)
  exact dir_cont.comp cub_cont.continuousOn fun p h ↦ cub_ne' h.1

/-- The cube root of unity that numbers the sheet. -/
def mark (p : Pl) : ℂ := p.1 * conj p.2 * ((disc p)⁻¹) ^ (3⁻¹ : ℂ)

theorem mark_cube {p : Pl} (h : disc p ≠ 0) : mark p ^ 3 = 1 := by
  rw [mark, mul_pow, cube_root, ← disc_eq, mul_inv_cancel₀ h]

theorem mark_cont : ContinuousOn mark {p | disc p ∈ Complex.slitPlane} := by
  intro p l
  have d0 := Complex.slitPlane_ne_zero l
  have m : Continuous fun p : Pl ↦ p.1 * conj p.2 := by fun_prop
  exact (m.continuousAt.mul (ContinuousAt.cpow (disc_cont.continuousAt.inv₀ d0)
    continuousAt_const (inv_slit l))).continuousWithinAt

theorem mark_label {p : Pl} (h : disc p ≠ 0) : ∃ i : Fin 3, root (label i) = mark p := by
  obtain ⟨g, hg⟩ := cube_lift (mark p) (mark_cube h)
  exact ⟨label.symm g, by rw [Equiv.apply_symm_apply, hg]⟩

/-- The number of the sheet. -/
def sheet (p : Pl) : Fin 3 := by
  classical exact if h : disc p ≠ 0 then (mark_label h).choose else 0

theorem sheet_root {p : Pl} (h : disc p ≠ 0) : root (label (sheet p)) = mark p := by
  rw [sheet, dite_eq_left h]
  exact (mark_label h).choose_spec

theorem sheet_eq {p q : Pl} (h : disc p ≠ 0) (k : disc q ≠ 0) (e : mark p = mark q) :
    sheet p = sheet q :=
  label.injective (root_inj (by rw [sheet_root h, sheet_root k, e]))

theorem sheet_near {p : Pl} (h : disc p ∈ Complex.slitPlane) : ∀ᶠ q in 𝓝 p, sheet q = sheet p := by
  have d0 := Complex.slitPlane_ne_zero h
  have o : IsOpen {p | disc p ∈ Complex.slitPlane} := Complex.isOpen_slitPlane.preimage disc_cont
  have c := mark_cont.continuousAt (o.mem_nhds h)
  have fin : (Set.range fun i : Fin 3 ↦ root (label i)).Finite := Set.finite_range _
  have : {z | z = mark p} ∪ (Set.range fun i : Fin 3 ↦ root (label i))ᶜ ∈ 𝓝 (mark p) := by
    have cl : IsClosed ((Set.range fun i : Fin 3 ↦ root (label i)) \ {mark p}) :=
      (fin.subset Set.sdiff_subset).isClosed
    refine Filter.mem_of_superset (cl.isOpen_compl.mem_nhds (by simp)) fun z hz ↦ ?_
    by_cases a : z = mark p
    · exact Or.inl a
    · exact Or.inr fun b ↦ hz ⟨b, a⟩
  filter_upwards [c this, o.mem_nhds h] with q hq hd
  have dq := Complex.slitPlane_ne_zero hd
  refine sheet_eq dq d0 (hq.resolve_right fun n ↦ n ?_)
  exact ⟨sheet q, sheet_root dq⟩

theorem sheet_cont : ContinuousOn sheet {p | disc p ∈ Complex.slitPlane} := fun _ h ↦
  (continuousAt_const.congr (Filter.EventuallyEq.symm (sheet_near h))).continuousWithinAt

/-- The scale of the frame. -/
def scale (c : Pl) : ℝ := √(5 / (4 + quad c))

theorem quad_nonneg (c : Pl) : 0 ≤ quad c := by rw [quad_eq]; positivity

theorem scale_sq (c : Pl) : scale c ^ 2 * (4 + quad c) = 5 := by
  have := quad_nonneg c
  rw [scale, Real.sq_sqrt (by positivity)]
  field_simp

theorem scale_pos (c : Pl) : 0 < scale c := by
  have := quad_nonneg c
  exact Real.sqrt_pos.2 (by positivity)

/-- The frame with coordinates `c` in the affine chart with number `i`. -/
def vec (i : Fin 3) (c : Pl) : F := fun j ↦ (scale c : ℂ) * ![2, c.1, c.2] (j - i)

theorem vec_mem {i : Fin 3} {c : Pl} (h : 1 ≤ quad c) (a : 5 * ‖c.1‖ ^ 2 ≤ 4 * (4 + quad c))
    (b : 5 * ‖c.2‖ ^ 2 ≤ 4 * (4 + quad c)) : vec i c ∈ FrameSet := by
  have s := scale_sq c
  have p := scale_pos c
  have q := quad_eq c
  have n (x : ℂ) (hx : 5 * ‖x‖ ^ 2 ≤ 4 * (4 + quad c)) : ‖(scale c : ℂ) * x‖ ≤ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos p]
    refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
    rw [mul_pow]
    have := mul_le_mul_of_nonneg_left hx (sq_nonneg (scale c))
    nlinarith
  refine (frame_iff _).2 ⟨fun j ↦ ?_, ?_⟩
  · change ‖(scale c : ℂ) * ![2, c.1, c.2] (j - i)‖ ≤ 2
    generalize j - i = k
    fin_cases k
    · exact n 2 (by norm_num; linarith)
    · exact n _ a
    · exact n _ b
  · have e : ∑ j, ‖vec i c j‖ ^ 2 = scale c ^ 2 * (4 + quad c) := by
      rw [Fin.sum_univ_three, q]
      fin_cases i <;> simp [vec, abs_of_pos p, mul_pow] <;> ring
    rw [e, s]

/-- The point of the plane. -/
def pl (i : Fin 3) (c : Pl) : Plane := by
  classical exact if h : vec i c ∈ FrameSet then q ⟨vec i c, h⟩ else q (faceRep 0 (dir c))

theorem pl_val {i : Fin 3} {c : Pl} (h : vec i c ∈ FrameSet) : pl i c = q ⟨vec i c, h⟩ := by
  rw [pl, dite_eq_left h]

theorem vec_cont (i : Fin 3) : Continuous (vec i) := by
  have s : Continuous fun c : Pl ↦ (scale c : ℂ) := by
    refine Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp ?_)
    refine continuous_const.div (continuous_const.add quad_smooth.continuous) fun c ↦ ?_
    have := quad_nonneg c
    positivity
  refine continuous_pi fun j ↦ ?_
  change Continuous fun c : Pl ↦ (scale c : ℂ) * ![2, c.1, c.2] (j - i)
  generalize j - i = k
  refine s.mul ?_
  fin_cases k
  · exact continuous_const
  · exact continuous_fst
  · exact continuous_snd

theorem pl_cont (i : Fin 3) : ContinuousOn (pl i) {c | vec i c ∈ FrameSet} := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : Set.domRestrict {c | vec i c ∈ FrameSet} (pl i) = fun c ↦ q ⟨vec i c.val, c.property⟩ :=
    funext fun c ↦ pl_val c.property
  rw [this]
  exact FreePlug.quotient.continuous.comp (((vec_cont i).comp continuous_subtypeVal).subtype_mk _)

end Chiral.Generic
