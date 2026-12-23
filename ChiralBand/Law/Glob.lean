-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Law.Dom4

@[expose] public section

/-! A function on the capped cover, from a function on the trace and a collar function. -/

noncomputable section

namespace Chiral.Generic

open Topology LensTower FreePlug DoubleCyl CapForm GlueCover Chiral.Cap Chiral.Carrier
open scoped unitInterval ComplexConjugate

/-- The point of the plane over a point of the sphere. -/
def spot (x : S3) : Pl := (x.val 0, x.val 1)

theorem spot_cont : Continuous spot := by
  unfold spot
  fun_prop

theorem spot_ne (x : S3) : spot x ≠ 0 := by
  have := at_ne one_pos x
  rwa [at_, Real.sqrt_one, Complex.ofReal_one, one_mul, one_mul] at this

theorem spot_smul (g : G) (x : S3) : spot (g • x) = rot g.val (spot x) := rfl

/-- The point over `x` at the level `t` of the outer cylinder. -/
def place (x : S3) (t : ℝ) : Pl := (factor x * (t / 8) ^ (6⁻¹ : ℝ)) • spot x

theorem place_cont : Continuous fun p : S3 × ℝ ↦ place p.1 p.2 := by
  unfold place
  refine ((factor_cont.comp continuous_fst).mul ?_).smul (spot_cont.comp continuous_fst)
  exact (continuous_snd.div_const 8).rpow_const fun _ ↦ Or.inr (by norm_num)

theorem clock_spot (x : S3) : clock (spot x) = sextic x.val := clock_eq _

theorem clock_place (x : S3) {t : ℝ} (ht : 0 ≤ t) : clock (place x t) = t / 8 := by
  rw [place, clock_real, clock_spot, mul_pow]
  have h : ((t / 8) ^ (6⁻¹ : ℝ)) ^ 6 = t / 8 := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  rw [h]
  linear_combination (t / 8) * factor_pow x

theorem place_scale (x : S3) {t : ℝ} (ht : 0 < t) : 0 < factor x * (t / 8) ^ (6⁻¹ : ℝ) :=
  mul_pos (factor_pos x) (Real.rpow_pos_of_pos (by positivity) _)

theorem place_ne (x : S3) {t : ℝ} (ht : 0 < t) : place x t ≠ 0 :=
  smul_ne_zero (place_scale x ht).ne' (spot_ne x)

theorem place_smul (g : G) (x : S3) (t : ℝ) : place (g • x) t = rot g.val (place x t) := by
  have n : ‖((g.val : ℂˣ) : ℂ)‖ = 1 := nine_norm (mem_nine g)
  have f : factor (g • x) = factor x := by
    have := norm_co (g • x)
    rw [← this, co_smul, norm_smul, n, one_mul, norm_co]
  rw [place, place, f, spot_smul]
  refine Prod.ext ?_ ?_
  · simp [rot]; ring
  · simp [rot]; ring

theorem dir_scale {r : ℝ} (hr : 0 < r) (x : S3) : dir (r • spot x) = x := by
  have q : at_ (r ^ 2) x = r • spot x := by
    rw [at_, Real.sqrt_sq hr.le]
    exact Prod.ext rfl rfl
  rw [← q, dir_at (pow_pos hr 2)]

theorem dir_place (x : S3) {t : ℝ} (ht : 0 < t) : dir (place x t) = x := dir_scale (place_scale x ht) x

theorem place_dir {p : Pl} (hp : p ≠ 0) : place (dir p) (8 * clock p) = p := by
  have c := clock_pos hp
  have c' : 0 < 8 * clock p := by linarith
  refine dir_det (place_ne _ c') hp ?_ (dir_place _ c')
  rw [clock_place _ c'.le]
  ring

/-- A homogeneous function continued by the function on the cap. -/
structure Lip (η : ℂ) (f Z : Pl → ℂ) : Prop where
  cont_f : ContinuousOn f {p | p ≠ 0}
  cont_Z : ContinuousOn Z {p | p ≠ 0}
  weight_f : Weight f
  weight_Z : Weight Z
  hom : Hom f
  low : ∀ p, clock p ≤ 1 / 32 → Z p = f p
  high : ∀ p, 1 / 16 ≤ clock p → Z p = cap η p

section Data

variable {T : Type} [TopologicalSpace T] (e : C(Fin 2 × L3, T)) (u : C(T, ℂ))
  (c : Fin 2 → ℂ ≃L[ℝ] ℂ) {f Z : Fin 2 → Pl → ℂ} {η : ℂ} (h : ∀ i, Lip η (f i) (Z i))

/-- The function on the outer cylinder over the sphere. -/
def band (f Z : Fin 2 → Pl → ℂ) (i : Fin 2) (x : S3) (t : ℝ) : ℂ :=
  if t ≤ 1 / 16 then ((1 - 16 * t : ℝ) : ℂ) * u (e (i, q3 x)) + ((16 * t : ℝ) : ℂ) * c i (f i (spot x))
  else c i (Z i (place x t))

include h in
theorem band_high (i : Fin 2) (x : S3) {t : ℝ} (ht : 1 / 16 ≤ t) :
    band e u c f Z i x t = c i (Z i (place x t)) := by
  rcases ht.eq_or_lt with l | l
  · have t0 : 0 < t := by linarith
    have : t ≤ 1 / 16 := l.ge
    rw [band, ite_eq_left this, ← l, (h i).low _ (by rw [clock_place _ (by norm_num)]; norm_num), place,
      (h i).hom _ (place_scale x (by norm_num))]
    norm_num
  · rw [band, ite_eq_right (not_le.2 l)]

include h in
theorem band_cont (i : Fin 2) : ContinuousOn (fun p : S3 × ℝ ↦ band e u c f Z i p.1 p.2)
    {p | 0 ≤ p.2 ∧ p.2 ≤ 1} := by
  have a : ContinuousOn (fun p : S3 × ℝ ↦ band e u c f Z i p.1 p.2) {p | p.2 ≤ 1 / 16} := by
    have fc : Continuous fun x ↦ f i (spot x) := (h i).cont_f.comp_continuous spot_cont spot_ne
    have qc : Continuous q3 := covering3.toIsQuotientMap.continuous
    have : Continuous fun p : S3 × ℝ ↦ ((1 - 16 * p.2 : ℝ) : ℂ) * u (e (i, q3 p.1)) +
        ((16 * p.2 : ℝ) : ℂ) * c i (f i (spot p.1)) := by
      refine ((Complex.continuous_ofReal.comp (by fun_prop)).mul (u.continuous.comp
        (e.continuous.comp (continuous_const.prodMk (qc.comp continuous_fst))))).add
        ((Complex.continuous_ofReal.comp (by fun_prop)).mul
          ((c i).continuous.comp (fc.comp continuous_fst)))
    exact this.continuousOn.congr fun p hp ↦ ite_eq_left hp
  have b : ContinuousOn (fun p : S3 × ℝ ↦ band e u c f Z i p.1 p.2) {p | 1 / 16 ≤ p.2 ∧ p.2 ≤ 1} := by
    have : ContinuousOn (fun p : S3 × ℝ ↦ c i (Z i (place p.1 p.2))) {p | 1 / 16 ≤ p.2 ∧ p.2 ≤ 1} :=
      (c i).continuous.comp_continuousOn ((h i).cont_Z.comp place_cont.continuousOn
        fun p hp ↦ place_ne _ (by linarith [hp.1]))
    exact this.congr fun p hp ↦ band_high e u c h i _ hp.1
  refine (a.union_of_isClosed b (isClosed_le continuous_snd continuous_const)
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_snd continuous_const))).mono fun p hp ↦ ?_
  rcases le_total p.2 (1 / 16) with l | l
  · exact Or.inl l
  · exact Or.inr ⟨l, hp.2⟩

include h in
theorem band_q3 (i : Fin 2) {x y : S3} (k : q3 x = q3 y) (t : ℝ) :
    band e u c f Z i x t = band e u c f Z i y t := by
  obtain ⟨g, rfl⟩ := (show ∃ g : H, g • y = x from Quotient.exact k)
  have a3 : ((g.val.val : ℂˣ) : ℂ) ^ 3 = 1 := root_cube g
  have a9 : ((g.val.val : ℂˣ) : ℂ) ^ 9 = 1 := by
    linear_combination ((((g.val.val : ℂˣ) : ℂ) ^ 3) ^ 2 + ((g.val.val : ℂˣ) : ℂ) ^ 3 + 1) * a3
  have p1 : f i (spot (g • y)) = f i (spot y) := by
    have := (h i).weight_f _ a9 (spot y)
    rw [a3, one_mul] at this
    exact this
  have p2 : Z i (place (g • y) t) = Z i (place y t) := by
    have := (h i).weight_Z _ a9 (place y t)
    rw [a3, one_mul] at this
    rw [show g • y = g.val • y from rfl, place_smul]
    exact this
  rw [band, band, k, p1, p2]

/-- The function on the outer cylinder. -/
def strip : (Fin 2 × L3) × I → ℂ := fun z ↦
  Quotient.lift (fun x ↦ band e u c f Z z.1.1 x z.2) (fun _ _ k ↦ band_q3 e u c h _ (Quotient.sound k) _) z.1.2

theorem strip_cont : Continuous (strip e u c h) := by
  have o : IsOpenQuotientMap q3 := covering3.isOpenQuotientMap
  have m : IsOpenQuotientMap (fun z : (Fin 2 × S3) × I ↦ ((z.1.1, q3 z.1.2), z.2)) :=
    (IsOpenQuotientMap.id.prodMap o).prodMap IsOpenQuotientMap.id
  refine m.isQuotientMap.continuous_iff.2 ?_
  have : Continuous fun z : Fin 2 × (S3 × I) ↦ band e u c f Z z.1 z.2.1 z.2.2 := by
    refine continuous_prod_of_discrete_left.2 fun i ↦ ?_
    exact (band_cont e u c h i).comp_continuous
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)) fun p ↦ p.2.2
  exact this.comp ((continuous_fst.comp continuous_fst).prodMk
    ((continuous_snd.comp continuous_fst).prodMk continuous_snd))

variable (hη : η ^ 3 = 1)

theorem rim_value (x : S3) : plug hη (rim (q3 x)) = cap η (place x 1) := by
  have p0 := place_ne x one_pos
  have cl := clock_place x zero_le_one
  have pd : place x 1 ∈ Dom := near_dom p0 cl.le
  have r := up_rim pd cl
  rw [dir_place x one_pos] at r
  rw [← r, plug_up hη pd cl.ge, phasing_zero _ _ (by rw [cl]; norm_num), gain, ite_eq_left (by rw [cl]; norm_num)]
  simp

/-- The function on the capped cover. -/
def glob : C(D e (two rim), ℂ) :=
  desc e (two rim) u ⟨fun z ↦ c z.1 (plug hη z.2),
    continuous_prod_of_discrete_left.2 fun i ↦ (c i).continuous.comp (plug hη).continuous⟩
    ⟨strip e u c h, strip_cont e u c h⟩
    (by
      rintro ⟨i, l⟩
      obtain ⟨x, rfl⟩ := covering3.toIsQuotientMap.surjective l
      change band e u c f Z i x ((0 : I) : ℝ) = _
      rw [band, Set.Icc.coe_zero, ite_eq_left (by norm_num)]
      simp)
    (by
      rintro ⟨i, l⟩
      obtain ⟨x, rfl⟩ := covering3.toIsQuotientMap.surjective l
      change band e u c f Z i x ((1 : I) : ℝ) = c i (plug hη (rim (q3 x)))
      rw [Set.Icc.coe_one, band_high e u c h _ _ (by norm_num), rim_value,
        (h i).high _ (by rw [clock_place _ zero_le_one]; norm_num)])

theorem glob_right (i : Fin 2) (y : Upper) :
    glob e u c h hη (right e (two rim) (i, y)) = c i (plug hη y) := rfl
theorem glob_mid (i : Fin 2) (x : S3) (t : I) :
    glob e u c h hη (mid e (two rim) ((i, q3 x), t)) = band e u c f Z i x t :=
  desc_mid _ _ _ _ _ _ _ _

/-- The chart upstairs. -/
def high3 (i : Fin 2) (p : Pl) : D e (two rim) := big e rim q3 id i p

theorem high3_cont (i : Fin 2) : ContinuousOn (high3 e i) Dom :=
  big_cont e rim q3 _ (fun _ ↦ rfl) covering3.toIsQuotientMap.continuous continuous_id i

/-- The function in the chart. -/
theorem glob_chart (i : Fin 2) {p : Pl} (hp : p ∈ Dom) (l : 1 / 128 ≤ clock p) :
    glob e u c h hη (high3 e i p) =
      c i (phasing η (sheet p) ((4 * clock p - 1) / 3) * (gain p * Z i p)) := by
  have cp := clock_pos hp.1
  rcases le_total (clock p) (1 / 8) with m | m
  · rw [high3, big_low e rim q3 id m]
    refine (glob_mid e u c h hη i (dir p) (pos p)).trans ?_
    rw [pos_val cp.le m, band_high e u c h _ _ (by linarith), place_dir hp.1,
      phasing_zero _ _ (by linarith), gain, ite_eq_left (by linarith)]
    simp
  · rw [high3, big_high e rim q3 id (fun _ ↦ rfl) hp m]
    refine (glob_right e u c h hη i (up p)).trans ?_
    rw [plug_up hη hp m, (h i).high _ (by linarith)]

end Data

end Chiral.Generic
