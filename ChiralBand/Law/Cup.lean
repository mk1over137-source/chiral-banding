-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Law.Up

@[expose] public section

/-! The chart `up` of the free plug: its definition, its continuity (`up_cont`) and
the value of the section in the chart (`plug_up`). That every zero of the section
lies in the chart is proved in `Zero.lean`. -/

noncomputable section

namespace Chiral.Generic

open Topology LensTower FreePlug DoubleCyl CapForm GlueCover
open scoped unitInterval ComplexConjugate

/-- The level in the inner cylinder. -/
def lev (p : Pl) : I := Set.projIcc 0 1 zero_le_one ((4 * clock p - 1) / 3)

theorem lev_cont : Continuous lev :=
  continuous_projIcc.comp (((continuous_const.mul clock_cont).sub continuous_const).div_const _)

theorem lev_val {p : Pl} (a : 1 / 4 ≤ clock p) (b : clock p ≤ 1) : (lev p : ℝ) = (4 * clock p - 1) / 3 := by
  rw [lev, Set.projIcc_of_mem zero_le_one (x := (4 * clock p - 1) / 3) ⟨by linarith, by linarith⟩]

/-- The seam with number `i`. -/
def seam (i : Fin 3) (x : S3) : Seams := (i, x)

theorem seam_cont : Continuous fun z : Fin 3 × S3 ↦ seam z.1 z.2 := continuous_id

/-- The part of the chart in the inner cylinders. -/
def tubeUp (p : Pl) : Upper :=
  mid (seams inner) (seams FreePlug.face) (seam (sheet p) (dir (cub p)), lev p)

/-- The part of the chart in the plane. -/
def highUp (p : Pl) : Upper := right (seams inner) (seams FreePlug.face) (pl (sheet p) (cub p))

/-- The chart. -/
def up (p : Pl) : Upper :=
  if clock p ≤ 1 / 4 then left (seams inner) (seams FreePlug.face) (sh p)
  else if clock p ≤ 1 then tubeUp p else highUp p

theorem up_low {p : Pl} (h : clock p ≤ 1 / 4) : up p = left _ _ (sh p) := ite_eq_left h

theorem slit_of {p : Pl} (h : p ∈ Dom) (l : 1 / 4 ≤ clock p) : disc p ∈ Complex.slitPlane :=
  Dom.slit h (by linarith)

theorem mem_quad {p : Pl} (h : p ∈ Dom) (l : 1 ≤ clock p) (i : Fin 3) : vec i (cub p) ∈ FrameSet := by
  refine vec_mem ?_ ?_ ?_
  · rw [quad_cub]; exact l
  · rw [quad_cub]; exact h.2.2.1.le
  · rw [quad_cub]; exact h.2.2.2.le

theorem sh_edge {p : Pl} (h : p ∈ Dom) (l : clock p = 1 / 4) :
    sh p = FreePlug.inner (sheet p) (dir (cub p)) := by
  have s := slit_of h l.ge
  have d0 := Complex.slitPlane_ne_zero s
  have hh : hgt p = 0 := by
    apply Subtype.ext
    rw [hgt_val (by rw [l]; norm_num) l.le, l]
    norm_num
  have c0 : cutoff (0 : I) = 0 := by
    rw [cutoff, Set.Icc.coe_zero, max_eq_left (by norm_num), min_eq_right zero_le_one]
  apply Subtype.ext
  rw [sh_val h, hh]
  change _ = (dir (cub p), (0 : I), root (label (sheet p)))
  rw [sheet_root d0, mark, zet, core, hh, c0]
  simp

theorem vec_one {i : Fin 3} {c : Pl} (h : quad c = 1) : vec i c = faceVec i (dir c) := by
  have s : scale c = 1 := by rw [scale, h]; norm_num
  have hc : c ≠ 0 := by rintro rfl; simp [quad_eq] at h
  have l : len c = 1 := by rw [len, h, Real.sqrt_one]
  funext j
  change (scale c : ℂ) * ![2, c.1, c.2] (j - i) = ![2, (dir c).val 0, (dir c).val 1] (j - i)
  rw [dir_zero hc, dir_one hc, l, s]
  simp

theorem up_mid {p : Pl} (h : p ∈ Dom) (a : 1 / 4 ≤ clock p) (b : clock p ≤ 1) :
    up p = tubeUp p := by
  rcases a.eq_or_lt with e | l
  · rw [up_low e.symm.le, sh_edge h e.symm]
    have : lev p = 0 := by
      apply Subtype.ext
      rw [lev_val a b, ← e]
      norm_num
    rw [tubeUp, this, mid_zero]
    rfl
  · rw [up, ite_eq_right (not_le.2 l), ite_eq_left b]

theorem up_high {p : Pl} (h : p ∈ Dom) (a : 1 ≤ clock p) :
    up p = highUp p := by
  rcases a.eq_or_lt with e | l
  · rw [up_mid h (by linarith) e.symm.le]
    have : lev p = 1 := by
      apply Subtype.ext
      rw [lev_val (by linarith) e.symm.le, ← e]
      norm_num
    rw [tubeUp, highUp, this, mid_one, pl_val (mem_quad h a _)]
    change right _ _ (q (faceRep _ _)) = _
    refine congrArg (fun v ↦ right _ _ (q v)) (Subtype.ext ?_)
    exact (vec_one (by rw [quad_cub, ← e])).symm
  · rw [up, ite_eq_right (by linarith), ite_eq_right (not_le.2 l)]

theorem sheet_on : ContinuousOn sheet (Dom ∩ {p | 1 / 4 ≤ clock p}) := fun p hp ↦
  (sheet_cont p (slit_of hp.1 hp.2)).mono fun _ hx ↦ slit_of hx.1 hx.2

theorem low_on : ContinuousOn up (Dom ∩ {p | clock p ≤ 1 / 4}) := by
  have c : ContinuousOn (fun p ↦ left (seams inner) (seams FreePlug.face) (sh p)) Dom :=
    (left_cont _ _).comp_continuousOn sh_cont
  exact (c.mono Set.inter_subset_left).congr fun p hp ↦ up_low hp.2

theorem mid_on : ContinuousOn up (Dom ∩ {p | 1 / 4 ≤ clock p ∧ clock p ≤ 1}) := by
  have d : ContinuousOn (fun p ↦ dir (cub p)) Dom :=
    dir_cont.comp cub_cont.continuousOn fun p hp ↦ cub_ne' hp.1
  have e : ContinuousOn (fun p ↦ seam (sheet p) (dir (cub p))) (Dom ∩ {p | 1 / 4 ≤ clock p}) :=
    seam_cont.comp_continuousOn (sheet_on.prodMk (d.mono Set.inter_subset_left))
  have c : ContinuousOn tubeUp (Dom ∩ {p | 1 / 4 ≤ clock p}) :=
    (mid_cont _ _).comp_continuousOn (e.prodMk lev_cont.continuousOn)
  exact (c.mono fun p (hp : p ∈ Dom ∩ {p | 1 / 4 ≤ clock p ∧ clock p ≤ 1}) ↦ ⟨hp.1, hp.2.1⟩).congr
    fun p hp ↦ up_mid hp.1 hp.2.1 hp.2.2

theorem high_on : ContinuousOn up (Dom ∩ {p | 1 ≤ clock p}) := by
  have c : ContinuousOn (fun p ↦ pl (sheet p) (cub p)) (Dom ∩ {p | 1 ≤ clock p}) := by
    intro p hp
    have l : 1 ≤ clock p := hp.2
    have k : ContinuousWithinAt (fun x ↦ pl (sheet p) (cub x)) (Dom ∩ {p | 1 ≤ clock p}) p :=
      (pl_cont (sheet p)).comp cub_cont.continuousOn (fun x (hx : x ∈ Dom ∩ {p | 1 ≤ clock p}) ↦
        mem_quad hx.1 hx.2 _) p hp
    refine k.congr_of_eventuallyEq (Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_) rfl
    filter_upwards [sheet_near (slit_of hp.1 (by linarith))] with x hx
    rw [hx]
  exact ((right_cont _ _).comp_continuousOn c).congr fun p hp ↦ up_high hp.1 hp.2

theorem up_cont : ContinuousOn up Dom := by
  have c : Continuous fun p : Dom ↦ clock p.val := clock_cont.comp continuous_subtypeVal
  rw [continuousOn_iff_continuous_domRestrict, ← continuousOn_univ]
  have a : ContinuousOn (Dom.domRestrict up) {p | clock p.val ≤ 1 / 4} :=
    low_on.comp continuous_subtypeVal.continuousOn fun p hp ↦ ⟨p.2, hp⟩
  have b : ContinuousOn (Dom.domRestrict up) {p | 1 / 4 ≤ clock p.val ∧ clock p.val ≤ 1} :=
    mid_on.comp continuous_subtypeVal.continuousOn fun p hp ↦ ⟨p.2, hp⟩
  have d : ContinuousOn (Dom.domRestrict up) {p | 1 ≤ clock p.val} :=
    high_on.comp continuous_subtypeVal.continuousOn fun p hp ↦ ⟨p.2, hp⟩
  have ca : IsClosed {p : Dom | clock p.val ≤ 1 / 4} := isClosed_le c continuous_const
  have cb : IsClosed {p : Dom | 1 / 4 ≤ clock p.val ∧ clock p.val ≤ 1} :=
    (isClosed_le continuous_const c).inter (isClosed_le c continuous_const)
  have cd : IsClosed {p : Dom | 1 ≤ clock p.val} := isClosed_le continuous_const c
  refine ((a.union_of_isClosed b ca cb).union_of_isClosed d (ca.union cb) cd).mono fun p _ ↦ ?_
  rcases le_total (clock p.val) (1 / 4) with h | h
  · exact Or.inl (Or.inl h)
  · rcases le_total (clock p.val) 1 with k | k
    · exact Or.inl (Or.inr ⟨h, k⟩)
    · exact Or.inr k

/-- The positive factor on the plane. -/
def gain (p : Pl) : ℝ := if clock p ≤ 1 then 1 else 5 / (4 + clock p)

theorem gain_pos (p : Pl) : 0 < gain p := by
  have := quad_nonneg (cub p)
  rw [quad_cub] at this
  unfold gain
  split_ifs <;> positivity

theorem quad_smul_dir {c : Pl} (h : c ≠ 0) {r : ℝ} (e : r = quad c) : at_ r (dir c) = c := by
  rw [e, at_dir h]

variable {ω : ℂ} (h : ω ^ 3 = 1)

theorem frameSec_vec (i : Fin 3) (c : Pl) (h : ω ^ 3 = 1) :
    frameSec ω (vec i c) = ω ^ (i : ℕ) * ((scale c : ℂ) ^ 2 * low ω c) := by
  have e (j : Fin 3) : vec i c j = (scale c : ℂ) * ![2, c.1, c.2] (j - i) := rfl
  have e4 : ω ^ 4 = ω := by rw [show 4 = 3 + 1 from rfl, pow_succ, h, one_mul]
  have e2 : conj (2 : ℂ) = 2 := map_ofNat _ 2
  simp only [frameSec, e, low, map_mul, Complex.conj_ofReal]
  fin_cases i
  · simp [e2]; ring
  · simp [e2]; linear_combination (-(scale c : ℂ) ^ 2 * conj c.2) * h
  · simp [e2]; linear_combination (-(scale c : ℂ) ^ 2 * (conj c.1 * c.2 / 2 + ω * conj c.2)) * h

theorem plug_up {p : Pl} (hp : p ∈ Dom) (l : 1 / 8 ≤ clock p) :
    plug h (up p) = phasing ω (sheet p) ((4 * clock p - 1) / 3) * (gain p * cap ω p) := by
  have c0 := cub_ne' hp.1
  rcases le_total (clock p) 1 with b | b
  · rw [gain, ite_eq_left b, Complex.ofReal_one, one_mul]
    rcases le_total (clock p) (1 / 4) with a | a
    · rw [up_low a, plug_left, phasing_zero _ _ (by linarith), one_mul, sh_val hp]
      change low ω (at_ ((2 - (hgt p : ℝ)) / 8) (dir (cub p))) = low ω (cub p)
      rw [quad_smul_dir c0]
      rw [hgt_val l a, quad_cub]
      ring
    · rw [up_mid hp a b, tubeUp]
      refine (plug_mid h _ _ _).trans ?_
      rw [lev_val a b, quad_smul_dir c0]
      · rfl
      · rw [quad_cub]; ring
  · rw [up_high hp b, highUp, pl_val (mem_quad hp b _), plug_right, phasing_one _ _ (by linarith),
      frameSec_vec _ _ h]
    have g : (gain p : ℂ) = (scale (cub p) : ℂ) ^ 2 := by
      have s := scale_sq (cub p)
      rw [quad_cub] at s
      rw [gain, ← Complex.ofReal_pow]
      congr 1
      split_ifs with l
      · rw [le_antisymm l b] at s
        linarith
      · rw [← s]
        have : 4 + clock p ≠ 0 := by linarith
        field_simp
    rw [g]
    rfl

theorem coef_ne (h : ω ^ 3 = 1) (i : Fin 3) (t : ℝ) : phasing ω i t ≠ 0 := by
  have s0 := Real.smoothTransition.nonneg t
  have s1 := Real.smoothTransition.le_one t
  set s := Real.smoothTransition t with hs
  intro e
  have g : (ω ^ (i : ℕ)) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, h, one_pow]
  have e' : (s : ℂ) * ω ^ (i : ℕ) = -((1 - s : ℝ) : ℂ) := by
    rw [phasing, ← hs] at e
    push_cast
    linear_combination e
  have c := congrArg (· ^ 3) e'
  simp only [mul_pow, g, mul_one] at c
  have c' : s ^ 3 = -(1 - s) ^ 3 := by
    have : ((s ^ 3 : ℝ) : ℂ) = ((-(1 - s) ^ 3 : ℝ) : ℂ) := by push_cast; rw [c]; push_cast; ring
    exact Complex.ofReal_injective this
  nlinarith [sq_nonneg (s - 1 / 2), pow_nonneg s0 3, pow_nonneg (sub_nonneg.2 s1) 3]

end Chiral.Generic
