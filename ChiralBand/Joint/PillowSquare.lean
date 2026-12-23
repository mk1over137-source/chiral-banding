-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PillowFold

@[expose] public section

/-!
# An equivariant square chart for the chosen meridian

The existing filling uses the map Dual.standard.q rather than coordinates
on a literal square. Radial normalization in the sup norm gives a square
chart in which conjugation of the angular parameter reflects the second
coordinate.
-/
noncomputable section
namespace Pillow
open CapHomology (S1)
open CapHomology.RealHandle Topology
open scoped unitInterval ComplexConjugate

abbrev P := ℝ × ℝ
abbrev coord := Complex.equivRealProdCLM

def bar (z : S1) : S1 :=
  PiHandle.roundCircle.symm (PiHandle.roundCircle z)⁻¹

@[simp] theorem round_bar (z : S1) :
    PiHandle.roundCircle (bar z) = (PiHandle.roundCircle z)⁻¹ :=
  PiHandle.roundCircle.apply_symm_apply _

@[simp] theorem bar_bar (z : S1) : bar (bar z) = z := by
  apply PiHandle.roundCircle.injective
  simp

def neg (r : J) : J := ⟨-r.val,by constructor <;> linarith [r.property.1,r.property.2]⟩

@[simp] theorem neg_neg (r : J) : neg (neg r) = r := Subtype.ext (_root_.neg_neg _)

theorem continuous_neg : Continuous neg := by unfold neg; fun_prop

def vec (z : Circle) := coord (z : ℂ)

theorem vec_ne (z : Circle) : vec z ≠ 0 := by
  intro h
  exact Circle.coe_ne_zero z (coord.injective (h.trans (map_zero coord).symm))

theorem vec_norm (z : Circle) : ‖vec z‖ ≠ 0 := norm_ne_zero_iff.mpr (vec_ne z)

def unit (z : Circle) : P := ‖vec z‖⁻¹ • vec z

theorem unit_continuous : Continuous unit := by
  have hv : Continuous vec := by unfold vec; fun_prop
  exact (hv.norm.inv₀ vec_norm).smul hv

theorem unit_norm (z : Circle) : ‖unit z‖ = 1 := by
  rw [unit,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (vec_norm z)]

theorem unit_inj : Function.Injective unit := by
  intro z w h
  have eq : ‖vec z‖⁻¹ • (z : ℂ) = ‖vec w‖⁻¹ • (w : ℂ) := by
    apply coord.injective
    rw [map_smul,map_smul]
    exact h
  have he := congrArg norm eq
  simp only [norm_smul,Circle.norm_coe,mul_one,Real.norm_of_nonneg (inv_nonneg.mpr
    (norm_nonneg _))] at he
  rw [he] at eq
  exact Circle.ext (smul_right_injective _ (inv_ne_zero (vec_norm w)) eq)

theorem unit_onto (v : P) (hv : ‖v‖ = 1) : ∃ z, unit z = v := by
  let w := coord.symm v
  have hw : w ≠ 0 := by
    intro h
    have he : v = 0 := by rw [← coord.apply_symm_apply v,show coord.symm v = 0 from h,map_zero]
    simp [he] at hv
  have hn := norm_ne_zero_iff.mpr hw
  let z : Circle := ⟨‖w‖⁻¹ • w,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ hn])⟩
  have e : vec z = ‖w‖⁻¹ • v := by
    change coord (‖w‖⁻¹ • coord.symm v) = _
    rw [map_smul,coord.apply_symm_apply]
  refine ⟨z,?_⟩
  rw [unit,e,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    hv,mul_one,inv_inv,smul_inv_smul₀ hn]

theorem unit_inv (z : Circle) :
    unit z⁻¹ = ((unit z).1,-(unit z).2) := by
  have he : vec z⁻¹ = ((vec z).1,-(vec z).2) := by
    change (x z⁻¹,y z⁻¹) = (x z,-y z)
    rw [x_inv,y_inv]
  have hn : ‖vec z⁻¹‖ = ‖vec z‖ := by rw [he,Prod.norm_def,Prod.norm_def,norm_neg]
  unfold unit
  rw [hn,he]
  exact Prod.ext rfl (smul_neg _ _)

def plain (p : J × J) : P := (p.1.val,p.2.val)

theorem plain_inj : Function.Injective plain :=
  fun _ _ h => Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

theorem plain_bound (p : J × J) : ‖plain p‖ ≤ 1 := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (abs_le.mpr p.1.property) (abs_le.mpr p.2.property)

def cut (p : P) (h : ‖p‖ ≤ 1) : J × J :=
  (⟨p.1,abs_le.mp (by rw [← Real.norm_eq_abs]; exact (norm_fst_le p).trans h)⟩,
   ⟨p.2,abs_le.mp (by rw [← Real.norm_eq_abs]; exact (norm_snd_le p).trans h)⟩)

def pre (z : S1 × I) : P := z.2.val • unit (PiHandle.roundCircle z.1)

theorem pre_continuous : Continuous pre :=
  continuous_snd.subtypeVal.smul (unit_continuous.comp
    (PiHandle.roundCircle.continuous.comp continuous_fst))

theorem pre_norm (z : S1 × I) : ‖pre z‖ = z.2.val := by
  rw [pre,norm_smul,Real.norm_of_nonneg z.2.property.1,unit_norm,mul_one]

def param : C(S1 × I,J × J) :=
  ⟨fun z => cut (pre z) ((pre_norm z).le.trans z.2.property.2),
    (pre_continuous.fst.subtype_mk _).prodMk (pre_continuous.snd.subtype_mk _)⟩

theorem param_eq (z w : S1 × I) :
    param z = param w ↔ Dual.standard.q z = Dual.standard.q w := by
  rcases z with ⟨z,r⟩
  rcases w with ⟨w,t⟩
  rw [Dual.standard.eq,← plain_inj.eq_iff]
  change pre (z,r) = pre (w,t) ↔ _
  constructor
  · intro he
    have h : r = t := Subtype.ext ((pre_norm (z,r)).symm.trans
      ((congrArg norm he).trans (pre_norm (w,t))))
    subst t
    refine ⟨rfl,or_iff_not_imp_left.mpr fun h0 => ?_⟩
    exact PiHandle.roundCircle.injective (unit_inj (smul_right_injective _
      (unitInterval.coe_ne_zero.mpr h0) he))
  · rintro ⟨rfl,rfl|rfl⟩
    · simp [pre]
    · rfl

theorem param_onto : Function.Surjective param := by
  intro p
  let v := plain p
  by_cases hv : v = 0
  · refine ⟨(point,0),plain_inj ?_⟩
    change pre (point,0) = v
    simp [pre,hv]
  have hn := norm_ne_zero_iff.mpr hv
  obtain ⟨z,hz⟩ := unit_onto (‖v‖⁻¹ • v) (by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ hn])
  refine ⟨(PiHandle.roundCircle.symm z,⟨‖v‖,norm_nonneg _,plain_bound p⟩),plain_inj ?_⟩
  change ‖v‖ • unit (PiHandle.roundCircle (PiHandle.roundCircle.symm z)) = v
  rw [PiHandle.roundCircle.apply_symm_apply,hz,smul_inv_smul₀ hn]

theorem q_quotient : IsQuotientMap Dual.standard.q :=
  .of_surjective_continuous Dual.standard.onto Dual.standard.q.continuous

theorem factors : Function.FactorsThrough param Dual.standard.q :=
  fun z w h => (param_eq z w).mpr h

def squareMap : C(Disk,J × J) := q_quotient.lift param factors

theorem squareMap_apply (z : S1 × I) : squareMap (Dual.standard.q z) = param z :=
  lift_apply q_quotient param factors z

theorem squareMap_bijective : Function.Bijective squareMap := by
  constructor
  · intro a b
    obtain ⟨z,rfl⟩ := Dual.standard.onto a
    obtain ⟨w,rfl⟩ := Dual.standard.onto b
    rw [squareMap_apply,squareMap_apply,param_eq]
    exact id
  · intro p
    obtain ⟨z,rfl⟩ := param_onto p
    exact ⟨_,squareMap_apply z⟩

def square : Disk ≃ₜ J × J :=
  (Equiv.ofBijective squareMap squareMap_bijective).toHomeomorphOfContinuousClosed
    squareMap.continuous squareMap.continuous.isClosedMap

theorem square_apply (z : S1 × I) :
    plain (square (Dual.standard.q z)) = pre z := congrArg plain (squareMap_apply z)

theorem square_bar (z : S1) (r : I) :
    square (Dual.standard.q (bar z,r)) =
    ((square (Dual.standard.q (z,r))).1, neg (square (Dual.standard.q (z,r))).2) := by
  apply plain_inj
  rw [square_apply]
  change pre (bar z,r) = ((plain (square (Dual.standard.q (z,r)))).1,
    -(plain (square (Dual.standard.q (z,r)))).2)
  rw [square_apply]
  simp [pre,unit_inv]

end Pillow
