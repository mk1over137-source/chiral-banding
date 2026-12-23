-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.ShellDetect

@[expose] public section

/-! The detector is the unit inclusion on its own sphere. -/
noncomputable section
namespace FreePlug.Detect
open LensTower
open scoped ComplexConjugate unitInterval

def read (r : H) : C(Shell,A2.P) :=
  ⟨fun p => ⟨!₂[first p,detector r p],by
    intro e
    exact detector_ne r p (congrArg (fun w : V => w 0) e) (congrArg (fun w : V => w 1) e)⟩,by
    apply Continuous.subtype_mk
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous first
      unfold first c u v
      fun_prop
    · change Continuous (detector r)
      unfold detector chosen weight c z v
      fun_prop⟩

def unitIn : C(S3,A2.P) :=
  ⟨fun x => ⟨x.val, norm_ne_zero_iff.mp
    ((mem_sphere_zero_iff_norm.mp x.prop).trans_ne one_ne_zero)⟩,by fun_prop⟩

theorem first_inner (i : Fin 3) (x : S3) : first (inner i x) = x.val 0 := by
  simp [first,c,u,inner]

theorem chosen_inner (r : H) (i : Fin 3) (x : S3) : chosen r (inner i x) = root r := by
  simp [chosen,A2.cbrt,weight,c,inner]

theorem own (i : Fin 3) : (read (label i)).comp (inner i) = unitIn := by
  apply ContinuousMap.ext
  intro x
  refine Subtype.ext (A2.veq (first_inner i x) ?_)
  change detector (label i) (inner i x) = x.val 1
  rw [detector,chosen_inner]
  let a := root (label i)
  change x.val 1 * (a ^ 2 + a * a + a ^ 2) * a / 3 + (a - a) = x.val 1
  linear_combination (x.val 1) * root_cube (label i)

def line (a : ℂ) (ha : a ≠ 0) : C(ℂ,A2.P) :=
  ⟨fun t => ⟨!₂[t,a],fun e => ha (congrArg (fun w : V => w 1) e)⟩,by
    apply Continuous.subtype_mk
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop⟩

def coord : C(S3,ℂ) := ⟨fun x => x.val 0,by fun_prop⟩

theorem other {i j : Fin 3} (h : j ≠ i) :
    (read (label i)).comp (inner j) = (line (root (label j) - root (label i))
      (sub_ne_zero.mpr (root_inj.ne (label.injective.ne h)))).comp coord := by
  have hn := sub_ne_zero.mpr (root_inj.ne (label.injective.ne h))
  have e := A2.Q_factor (label i) (root (label j))
  rw [root_cube,sub_self] at e
  have eq := (mul_eq_zero.mp e).resolve_left hn
  apply ContinuousMap.ext
  intro x
  refine Subtype.ext (A2.veq (first_inner j x) ?_)
  change detector (label i) (inner j x) = root (label j) - root (label i)
  rw [detector,chosen_inner,show z (inner j x) = root (label j) from rfl]
  unfold A2.Q at eq
  rw [eq,mul_zero,zero_mul,zero_div,zero_add]

end FreePlug.Detect
