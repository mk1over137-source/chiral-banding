-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Law.Far
public import ChiralBand.Law.Rules

@[expose] public section

/-! The charts of the capped trace near the caps, and their compatibility. -/

noncomputable section

namespace Chiral.Generic

open Topology LensTower FreePlug DoubleCyl CapForm GlueCover Chiral.Cap Chiral.Carrier
open scoped unitInterval ComplexConjugate

/-- A ninth root of unity as an element of the group. -/
theorem nine_mem {a : ℂ} (h : a ^ 9 = 1) : ∃ g : G, (g.val : ℂ) = a := by
  have a0 : a ≠ 0 := by rintro rfl; norm_num at h
  exact ⟨⟨Units.mk0 a a0, (mem_rootsOfUnity' _ _).2 h⟩, rfl⟩

theorem mem_nine (g : G) : (g.val : ℂ) ^ 9 = 1 := (mem_rootsOfUnity' _ _).1 g.2

theorem dir_smul {p : Pl} (hp : p ≠ 0) (g : G) : dir (rot g.val p) = g • dir p := by
  have n : ‖((g.val : ℂˣ) : ℂ)‖ = 1 := nine_norm (mem_nine g)
  have h : rot g.val p ≠ 0 := by
    intro z
    have g0 : ((g.val : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
    have z1 := congrArg Prod.fst z
    have z2 := congrArg Prod.snd z
    simp only [rot, Prod.fst_zero, Prod.snd_zero, mul_eq_zero, g0, false_or] at z1 z2
    exact hp (Prod.ext z1 z2)
  have l : len (rot g.val p) = len p := by
    rw [len, len, quad_eq, quad_eq, rot]
    simp only [norm_mul, n, one_mul]
  apply s3_eq
  · rw [dir_zero h, l]
    change _ = ((g.val : ℂˣ) : ℂ) * (dir p).val 0
    rw [dir_zero hp, rot]; ring
  · rw [dir_one h, l]
    change _ = ((g.val : ℂˣ) : ℂ) * (dir p).val 1
    rw [dir_one hp, rot]; ring

theorem q9_rot {a : ℂ} (h : a ^ 9 = 1) {p : Pl} (hp : p ≠ 0) : q9 (dir (rot a p)) = q9 (dir p) := by
  obtain ⟨g, rfl⟩ := nine_mem h
  rw [dir_smul hp]
  exact Quotient.sound ⟨g, rfl⟩

theorem clock_real (r : ℝ) (p : Pl) : clock (r • p) = r ^ 6 * clock p := by
  rw [clock_eq, clock_eq]
  simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, mul_pow, Real.norm_eq_abs]
  rw [show |r| ^ 6 = r ^ 6 by rw [show 6 = 2 * 3 from rfl, pow_mul, sq_abs, ← pow_mul]]
  ring

theorem dir_det {p s : Pl} (hp : p ≠ 0) (hs : s ≠ 0) (c : clock p = clock s) (d : dir p = dir s) :
    p = s := by
  have a := at_dir hp
  have b := at_dir hs
  have lp := len_pos hp
  have ls := len_pos hs
  have e : s = (len s / len p) • p := by
    have h1 : ∀ x y : ℂ, (((len s / len p : ℝ) : ℂ) * ((len p : ℂ) * x), ((len s / len p : ℝ) : ℂ) *
        ((len p : ℂ) * y)) = ((len s : ℂ) * x, (len s : ℂ) * y) := by
      intro x y
      have : (len p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 lp.ne'
      push_cast
      refine Prod.ext ?_ ?_ <;> (simp only; field_simp)
    have h2 := h1 ((dir p).val 0) ((dir p).val 1)
    have h3 : (len s / len p) • p = (((len s / len p : ℝ) : ℂ) * p.1, ((len s / len p : ℝ) : ℂ) * p.2) := by
      refine Prod.ext ?_ ?_ <;> simp
    rw [h3]
    have h4 : p.1 = (len p : ℂ) * (dir p).val 0 := (congrArg Prod.fst a).symm
    have h5 : p.2 = (len p : ℂ) * (dir p).val 1 := (congrArg Prod.snd a).symm
    calc s = ((len s : ℂ) * (dir p).val 0, (len s : ℂ) * (dir p).val 1) := by rw [d]; exact b.symm
      _ = _ := by rw [← h2, ← h4, ← h5]
  have q : (len s / len p) ^ 6 = 1 := by
    have := c
    rw [e, clock_real] at this
    exact mul_right_cancel₀ (clock_pos hp).ne' (by rw [← this, one_mul])
  have o : len s / len p = 1 :=
    (pow_eq_one_iff_of_nonneg (div_pos ls lp).le (by decide)).1 q
  rw [e, o, one_smul]

theorem q9_eq {p s : Pl} (hp : p ≠ 0) (hs : s ≠ 0) (c : clock s = clock p)
    (e : q9 (dir p) = q9 (dir s)) : ∃ a : ℂ, a ^ 9 = 1 ∧ s = rot a p := by
  obtain ⟨g, hg⟩ := (show ∃ g : G, g • dir p = dir s from Quotient.exact e.symm)
  have n : ‖((g.val : ℂˣ) : ℂ)‖ = 1 := nine_norm (mem_nine g)
  refine ⟨g.val, mem_nine g, dir_det hs ?_ ?_ ?_⟩
  · intro z
    have g0 : ((g.val : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
    have z1 := congrArg Prod.fst z
    have z2 := congrArg Prod.snd z
    simp only [rot, Prod.fst_zero, Prod.snd_zero, mul_eq_zero, g0, false_or] at z1 z2
    exact hp (Prod.ext z1 z2)
  · rw [clock_rot n, c]
  · rw [dir_smul hp, hg]

theorem cube_nine {a : ℂ} (h : a ^ 9 = 1) : ∃ g : H, root g = a ^ 3 :=
  cube_lift _ (by rw [← pow_mul]; exact h)

theorem pi_rot {a : ℂ} (h : a ^ 9 = 1) {p : Pl} (hp : p ∈ Dom) :
    FreePlug.π (up (rot a p)) = FreePlug.π (up p) := by
  obtain ⟨g, hg⟩ := cube_nine h
  rw [up_rot hg hp]
  exact quot_smul H (seams inner) (seams FreePlug.face) g (up p)

section Low

variable {W : Type} [TopologicalSpace W] (b : C(Fin 2 × L9, W))

/-- The chart of the capped trace near the cap with number `i`. -/
def low9 (i : Fin 2) (p : Pl) : D b (two lowRim) := big b lowRim q9 FreePlug.π i p

theorem low_rim (x : S3) : lowRim (q9 x) = FreePlug.π (rim (q3 x)) := rfl

theorem low9_cont (i : Fin 2) : ContinuousOn (low9 b i) Dom :=
  big_cont b lowRim q9 _ low_rim covering9.toIsQuotientMap.continuous FreePlug.π.continuous i

theorem low9_rot {a : ℂ} (h : a ^ 9 = 1) (i : Fin 2) {p : Pl} (hp : p ∈ Dom) :
    low9 b i (rot a p) = low9 b i p := by
  have c := clock_rot (nine_norm h) p
  unfold low9
  rcases le_total (clock p) (1 / 8) with l | l
  · rw [big_low _ _ _ _ l, big_low _ _ _ _ (c.trans_le l), q9_rot h hp.1, pos, pos, c]
  · rw [big_high _ _ _ _ low_rim hp l, big_high _ _ _ _ low_rim (Dom_rot (nine_norm h) hp)
      (l.trans_eq c.symm), pi_rot h hp]

/-- The fibres of the charts. -/
theorem low9_fib {i j : Fin 2} {p s : Pl} (hp : p ∈ Dom) (hs : s ∈ Dom)
    (h : low9 b i p = low9 b j s) :
    i = j ∧ ∃ a : ℂ, a ^ 9 = 1 ∧ (s = rot a p ∨ Far (rot a p) s) := by
  obtain ⟨e, h⟩ := big_fib b lowRim q9 _ low_rim hp hs h
  refine ⟨e, ?_⟩
  rcases h with ⟨-, c, h⟩ | ⟨l, m, h⟩
  · obtain ⟨a, ha, h⟩ := q9_eq hp.1 hs.1 c h
    exact ⟨a, ha, Or.inl h⟩
  · obtain ⟨g, hg⟩ := (quot_eq H (seams inner) (seams FreePlug.face) _ _).1 h
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (root g) (by decide : 0 < 3)
    have a9 : a ^ 9 = 1 := by rw [show 9 = 3 * 3 from rfl, pow_mul, ha, root_cube]
    have n := nine_norm a9
    rw [← up_rot ha.symm hp] at hg
    rcases up_fib (Dom_rot n hp) hs (l.trans_eq (clock_rot n p).symm) m hg with ⟨c, hc, e⟩ | f
    · refine ⟨c * a, ?_, Or.inl (by rw [e, rot_rot])⟩
      rw [mul_pow, a9, show 9 = 3 * 3 from rfl, pow_mul, hc]; norm_num
    · exact ⟨a, a9, Or.inr f⟩

/-- The charts. -/
def Caps (q : Pl → D b (two lowRim)) (u : Pl) : Prop := ∃ i, q = low9 b i ∧ u ∈ Dom

theorem rot_smooth (a : ℂ) : ContDiff ℝ 1 (rot a) := by
  unfold rot
  fun_prop

theorem far_near {p r : Pl} (hp : p ∈ Dom) (hr : r ∈ Dom) (f : Far p r) (i : Fin 2) :
    ∃ g : Pl → Pl, ContDiffAt ℝ 1 g p ∧ g p = r ∧ ∀ᶠ x in 𝓝 p, low9 b i (g x) = low9 b i x := by
  obtain ⟨T, eT, sT, nT⟩ := f.cub hp
  obtain ⟨cp, cr⟩ := f.one_lt hp hr
  have dp := slit_of hp (by linarith)
  have dr := slit_of hr (by linarith)
  have d0 := Complex.slitPlane_ne_zero dr
  have r1 : r.1 ≠ 0 := fun z ↦ d0 (by rw [disc_eq, z]; simp)
  have r2 : r.2 ≠ 0 := fun z ↦ d0 (by rw [disc_eq, z]; simp)
  have bij : Function.Bijective (dcub r) :=
    ⟨(injective_iff_map_eq_zero _).2 fun d hd ↦ dcub_inj r1 r2 hd, dcub_onto r1 r2⟩
  let L : Pl ≃L[ℝ] Pl := (LinearEquiv.ofBijective (dcub r).toLinearMap bij).toContinuousLinearEquiv
  have hL : HasFDerivAt cub (L : Pl →L[ℝ] Pl) r := by
    have : (L : Pl →L[ℝ] Pl) = dcub r := ContinuousLinearMap.ext fun _ ↦ rfl
    rw [this]; exact cub_deriv r
  have sm : ContDiffAt ℝ 1 cub r := (cub_smooth.of_le (by norm_num)).contDiffAt
  let E := sm.toOpenPartialHomeomorph cub hL (by norm_num)
  have es : r ∈ E.source := sm.mem_toOpenPartialHomeomorph_source hL (by norm_num)
  have ec : ∀ x, E x = cub x := fun x ↦ rfl
  have et : cub r ∈ E.target := E.map_source es
  have si : ContDiffAt ℝ 1 E.symm (cub r) := sm.to_localInverse hL (by norm_num)
  have back : E.symm (cub r) = r := E.left_inv es
  have sg : ContDiffAt ℝ 1 (fun x ↦ E.symm (T (cub x))) p := by
    refine ContDiffAt.comp p (g := E.symm) (f := fun x ↦ T (cub x)) ?_ ?_
    · rw [← eT]; exact si
    · exact ContDiffAt.comp p (g := T) sT (cub_smooth.of_le (by norm_num)).contDiffAt
  have gp : E.symm (T (cub p)) = r := by rw [← eT, back]
  refine ⟨fun x ↦ E.symm (T (cub x)), sg, gp, ?_⟩
  have tc : Filter.Tendsto (fun x ↦ T (cub x)) (𝓝 p) (𝓝 (cub r)) := by
    rw [eT]
    exact (ContDiffAt.comp p (g := T) sT (cub_smooth.of_le (by norm_num)).contDiffAt).continuousAt
  have gc : Filter.Tendsto (fun x ↦ E.symm (T (cub x))) (𝓝 p) (𝓝 r) := by
    have := sg.continuousAt
    rwa [ContinuousAt, gp] at this
  filter_upwards [Dom.open.mem_nhds hp, (isOpen_lt continuous_const clock_cont).mem_nhds cp,
    sheet_near dp, gc.eventually (Dom.open.mem_nhds hr),
    gc.eventually ((isOpen_lt continuous_const clock_cont).mem_nhds cr), gc.eventually (sheet_near dr),
    tc.eventually (E.open_target.mem_nhds et), cub_cont.continuousAt.eventually nT]
    with x x1 x2 x3 x4 x5 x6 x7 ⟨u, hu, x8⟩
  have l : 1 ≤ clock x := le_of_lt x2
  have m : 1 ≤ clock (E.symm (T (cub x))) := le_of_lt x5
  unfold low9
  rw [big_high _ _ _ _ low_rim x1 (by linarith), big_high _ _ _ _ low_rim x4 (by linarith),
    up_high x1 l, up_high x4 m, highUp, highUp, pl_val (mem_quad x1 l _), pl_val (mem_quad x4 m _)]
  refine congrArg (fun v ↦ right b (two lowRim) (i, FreePlug.π (right _ _ v)))
    ((qeq _ _).2 ⟨⟨u, mem_sphere_zero_iff_norm.2 hu⟩, Subtype.ext (funext fun j ↦ ?_)⟩)
  change u * vec (sheet x) (cub x) j = vec (sheet (E.symm (T (cub x)))) (cub (E.symm (T (cub x)))) j
  have back' : cub (E.symm (T (cub x))) = T (cub x) := E.right_inv x7
  rw [back', x6, x3, x8]

theorem Caps.join {q q' : Pl → D b (two lowRim)} {u u' : Pl} (h : Caps b q u) (h' : Caps b q' u')
    (e : q u = q' u') : ∃ g : Pl → Pl, ContDiffAt ℝ 1 g u ∧ g u = u' ∧ ∀ᶠ x in 𝓝 u, q' (g x) = q x := by
  obtain ⟨i, rfl, hu⟩ := h
  obtain ⟨j, rfl, hu'⟩ := h'
  obtain ⟨rfl, a, ha, f⟩ := low9_fib b hu hu' e
  have n := Dom.open.mem_nhds hu
  rcases f with rfl | f
  · refine ⟨rot a, (rot_smooth a).contDiffAt, rfl, ?_⟩
    filter_upwards [n] with x hx
    exact low9_rot b ha i hx
  · have hr := Dom_rot (nine_norm ha) hu
    obtain ⟨g, sg, gr, ng⟩ := far_near b hr hu' f i
    refine ⟨g ∘ rot a, sg.comp u (rot_smooth a).contDiffAt, gr, ?_⟩
    filter_upwards [n, (rot_smooth a).continuous.continuousAt.eventually ng] with x hx k
    exact k.trans (low9_rot b ha i hx)

end Low

end Chiral.Generic
