-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.FreePlugRoot

@[expose] public section

/-! A compact model for the equivariant A₂ smoothing. Projecting away z gives
a cyclic branched cover of the cylinder S³ × I. Use a cutoff so that both
ends have literal product neighborhoods. The free action changes the S³
coordinate and fixes z, unlike the action rotating the sheets of the branch. -/
noncomputable section
namespace FreePlug
open Topology Metric LensTower
open scoped ComplexConjugate
open scoped unitInterval

def cutoff (t : I) : ℝ := min 1 (max 0 (3*t.val-1))

theorem cutoff_bounds (t : I) : 0 ≤ cutoff t ∧ cutoff t ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

@[fun_prop] theorem cutoff_continuous : Continuous cutoff := by unfold cutoff; fun_prop

@[simp] theorem cutoff_zero : cutoff 0 = 0 := by norm_num [cutoff]
@[simp] theorem cutoff_one : cutoff 1 = 1 := by norm_num [cutoff]

def rhs (x : S3) (t : I) : ℂ :=
  1 - (cutoff t : ℂ) + (cutoff t : ℂ) * (x.val 0 * x.val 1)

theorem rhs_norm (x : S3) (t : I) : ‖rhs x t‖ ≤ 1 := by
  have a (i : Fin 2) : ‖x.val i‖ ≤ 1 := (PiLp.norm_apply_le x.val i).trans_eq
    (mem_sphere_zero_iff_norm.mp x.prop)
  obtain ⟨h,k⟩ := cutoff_bounds t
  unfold rhs
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr k), abs_of_nonneg h]
  calc
    _ ≤ 1 - cutoff t + cutoff t * (1 * 1) := by gcongr <;> apply a
    _ = 1 := by ring

theorem rhs_twist (h : H) (x : S3) (t : I) : rhs (twist h x) t = rhs x t := by
  simp only [rhs,twist_left,twist_right]
  rw [show root h * x.val 0 * (root h ^ 2 * x.val 1) =
    root h ^ 3 * (x.val 0 * x.val 1) by ring,root_cube,one_mul]

abbrev Shell := { p : S3 × I × ℂ // p.2.2 ^ 3 = rhs p.1 p.2.1 }

instance compactShell : CompactSpace Shell := by
  apply (isCompact_iff_compactSpace (s := {p : S3 × I × ℂ | p.2.2 ^ 3 = rhs p.1 p.2.1})).mp
  refine (isCompact_univ.prod (isCompact_univ.prod
    (isCompact_closedBall (0 : ℂ) 1))).of_isClosed_subset ?_ ?_
  · apply isClosed_eq
    · fun_prop
    · unfold rhs; fun_prop
  · rintro ⟨x,t,z⟩ hz
    change z ^ 3 = rhs x t at hz
    refine ⟨Set.mem_univ _,Set.mem_univ _,mem_closedBall_zero_iff.mpr ?_⟩
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one (by decide : 3 ≠ 0)).mp
    rw [← norm_pow, hz, one_pow]
    exact rhs_norm x t

theorem s3_eq {x y : S3} (e : x.val 0 = y.val 0) (f : x.val 1 = y.val 1) : x = y := by
  apply Subtype.ext
  ext i
  fin_cases i
  · exact e
  · exact f

theorem twist_cont (h : H) : Continuous (twist h) := by
  apply Continuous.subtype_mk
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
  apply continuous_pi
  intro i
  have c (j : Fin 2) : Continuous (fun x : S3 => x.val j) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℂ) j).comp continuous_subtypeVal
  fin_cases i
  · exact continuous_const.mul (c 0)
  · exact continuous_const.mul (c 1)

theorem twist_one (x : S3) : twist 1 x = x := by
  apply s3_eq <;> simp [twist_left, twist_right, root_one]

theorem twist_mul (h k : H) (x : S3) : twist (h*k) x = twist h (twist k x) := by
  apply s3_eq <;> simp [twist_left, twist_right, root_mul, mul_pow, mul_assoc]

theorem twist_free (h k : H) (x : S3) (e : twist h x = twist k x) : h = k := by
  apply root_inj
  by_cases a : x.val 0 = 0
  · have b : x.val 1 ≠ 0 := by
      intro c
      have u := (Puncture.sphere_iff _).mp x.prop
      simp [a,c] at u
    apply (starRingEnd ℂ).injective
    rw [root_conj, root_conj]
    exact mul_right_cancel₀ b (congrArg (fun y : S3 => y.val 1) e)
  · exact mul_right_cancel₀ a (congrArg (fun y : S3 => y.val 0) e)

instance shellAction : MulAction H Shell where
  smul h p := ⟨(twist h p.val.1,p.val.2),p.prop.trans (rhs_twist _ _ _).symm⟩
  one_smul _ := Subtype.ext (Prod.ext (twist_one _) rfl)
  mul_smul _ _ _ := Subtype.ext (Prod.ext (twist_mul _ _ _) rfl)

instance shellContinuous : ContinuousConstSMul H Shell where
  continuous_const_smul h :=
    Continuous.subtype_mk (((twist_cont h).comp continuous_subtypeVal.fst).prodMk
      continuous_subtypeVal.snd) _

instance shellFree : IsCancelSMul H Shell where
  right_cancel' h k p e := twist_free h k p.val.1 (congrArg (fun x : Shell => x.val.1) e)

end FreePlug
