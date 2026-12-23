-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PlaneBag

@[expose] public section

/-! A model `Strip` of the intersection of the two charts, and a map `arg` to the
circle. `slide` scales the first coordinate by t and interpolates the squared norm
of the second with weights t² and 1 - t², which keeps the point between the two
strict bounds. The homotopy equivalence with the circle is in
Joint/PlaneStripEquiv.lean. -/
noncomputable section
namespace PlanePatch
open FreePlug Topology Metric LensTower
open scoped ComplexConjugate unitInterval

abbrev Strip := ↥(Bag true)

theorem snd_pos (x : Strip) : 0 < ‖x.val.2‖ := by
  by_contra! h
  nlinarith [x.prop.2.2.2 rfl,x.prop.2.2.1,norm_nonneg (x.val.2)]

def arg : C(Strip,Circle) where
  toFun x := ⟨x.val.2 / (‖x.val.2‖ : ℂ),mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),div_self (snd_pos x).ne'])⟩
  continuous_toFun := by
    have c : Continuous (fun x : Strip => x.val.2) := continuous_snd.comp continuous_subtypeVal
    exact (c.div (Complex.continuous_ofReal.comp c.norm)
      (fun x => Complex.ofReal_ne_zero.mpr (snd_pos x).ne')).subtype_mk _

def lengthSq (t : I) (x : Strip) :=
  t.val ^ 2 * ‖x.val.2‖ ^ 2 + (1 - t.val ^ 2) * (5 / 2)

theorem coef_le (t : I) : t.val ^ 2 ≤ 1 := by nlinarith [t.prop.1,t.prop.2]

theorem lengthSq_nn (t : I) (x : Strip) : 0 ≤ lengthSq t x :=
  add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (mul_nonneg (sub_nonneg.mpr (coef_le t)) (by norm_num))

def slide (t : I) (x : Strip) : Pair :=
  (t.val • x.val.1,Real.sqrt (lengthSq t x) • (arg x : ℂ))

theorem slide_membership (t : I) (x : Strip) : slide t x ∈ Bag true := by
  have h : ‖(slide t x).1‖ = t.val * ‖x.val.1‖ := by
    rw [slide,norm_smul, Real.norm_of_nonneg t.prop.1]
  have l : ‖(slide t x).2‖ ^ 2 = lengthSq t x := by
    rw [slide,norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Circle.norm_coe,mul_one,Real.sq_sqrt (lengthSq_nn t x)]
  have u := coef_le t
  have p : 2 * ‖(slide t x).1‖ ^ 2 + 3 * ‖(slide t x).2‖ ^ 2 < 10 := by
    rw [h,l,mul_pow,lengthSq]
    by_cases e : t.val = 0
    · norm_num [e]
    have k := mul_lt_mul_of_pos_left x.prop.2.2.1 (sq_pos_of_ne_zero e)
    linarith
  have r : 5 < ‖(slide t x).1‖ ^ 2 + 3 * ‖(slide t x).2‖ ^ 2 := by
    rw [h,l,mul_pow,lengthSq]
    by_cases e : t.val = 0
    · norm_num [e]
    have k := mul_lt_mul_of_pos_left (x.prop.2.2.2 rfl) (sq_pos_of_ne_zero e)
    linarith
  refine ⟨?_,?_,p,fun _ => r⟩
  · linarith [sq_nonneg ‖(slide t x).1‖]
  · rw [h]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.prop.2).trans x.prop.2.1

theorem slide_cont : Continuous (fun p : I × Strip => slide p.1 p.2) := by
  have d : Continuous (fun p : I × Strip => Real.sqrt (lengthSq p.1 p.2)) := by
    unfold lengthSq
    fun_prop
  have e : Continuous (fun p : I × Strip => (arg p.2 : ℂ)) :=
    continuous_subtypeVal.comp (arg.continuous.comp continuous_snd)
  exact ((continuous_subtypeVal.comp continuous_fst).smul
    (continuous_fst.comp (continuous_subtypeVal.comp continuous_snd))).prodMk (d.smul e)

theorem slide_one (x : Strip) : slide 1 x = x.val := by
  have h : lengthSq 1 x = ‖x.val.2‖ ^ 2 := by simp [lengthSq]
  apply Prod.ext
  · simp [slide]
  · change Real.sqrt (lengthSq 1 x) • (x.val.2 / ↑‖x.val.2‖) = x.val.2
    rw [h,Real.sqrt_sq (norm_nonneg _),Complex.real_smul,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (snd_pos x).ne')]

end PlanePatch
