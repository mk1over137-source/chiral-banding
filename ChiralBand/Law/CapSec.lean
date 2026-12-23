-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PlugCover
public import ChiralBand.Law.Neck

@[expose] public section

/-! The section of weight one on the cap.

`plug ω` is a function on the free plug `Upper`. On the shell and on the inner
cylinders it is `low ω` in the coordinates given by the point of the sphere and
the level, up to a phase on each cylinder. On the plane it is half of
`conj v₀ v₁ + ω conj v₁ v₂ + ω² conj v₂ v₀`. -/

noncomputable section

namespace Chiral.Generic

open Topology LensTower FreePlug DoubleCyl CapForm GlueCover
open scoped unitInterval ComplexConjugate

/-- The point of the plane in `ℂ × ℂ` over a point of the sphere at squared radius `r`. -/
def at_ (r : ℝ) (x : S3) : Pl := ((√r : ℂ) * x.val 0, (√r : ℂ) * x.val 1)

theorem at_cont : Continuous fun p : ℝ × S3 ↦ at_ p.1 p.2 := by
  unfold at_
  fun_prop

theorem low_cont (ω : ℂ) : Continuous (low ω) := by
  unfold low
  fun_prop

theorem low_turn {ω a : ℂ} (h : a ^ 3 = 1) (p : Pl) : low ω (a * p.1, a ^ 2 * p.2) = a * low ω p := by
  have n : conj a = a ^ 2 := by
    have n : ‖a‖ = 1 := by
      have := congrArg norm h
      rw [norm_pow, norm_one] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide)).1 this
    have h0 : a ≠ 0 := by rintro rfl; norm_num at h
    apply mul_left_cancel₀ h0
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, n]
    push_cast
    linear_combination -h
  simp only [low, map_mul, map_pow, n]
  linear_combination (ω ^ 2 * a * conj p.2 + ω / 2 * a * (conj p.1 * p.2)) * h

theorem low_twist (ω : ℂ) (h : H) (r : ℝ) (x : S3) :
    low ω (at_ r (twist h x)) = root h * low ω (at_ r x) := by
  rw [← low_turn (root_cube h)]
  simp only [at_, twist_left, twist_right]
  exact congrArg (low ω) (Prod.ext (by ring) (by ring))

/-- The phase on the inner cylinder with number `i`. -/
def phasing (ω : ℂ) (i : Fin 3) (t : ℝ) : ℂ := 1 + (Real.smoothTransition t : ℂ) * (ω ^ (i : ℕ) - 1)

theorem phasing_zero (ω : ℂ) (i : Fin 3) {t : ℝ} (h : t ≤ 0) : phasing ω i t = 1 := by
  simp [phasing, Real.smoothTransition.zero_of_nonpos h]

theorem phasing_one (ω : ℂ) (i : Fin 3) {t : ℝ} (h : 1 ≤ t) : phasing ω i t = ω ^ (i : ℕ) := by
  simp [phasing, Real.smoothTransition.one_of_one_le h]

theorem phasing_cont (ω : ℂ) (i : Fin 3) : Continuous (phasing ω i) := by
  unfold phasing
  have := Real.smoothTransition.continuous
  fun_prop

/-- The section on the shell. -/
def shellSec (ω : ℂ) : C(Shell, ℂ) :=
  ⟨fun p ↦ low ω (at_ ((2 - (p.val.2.1 : ℝ)) / 8) p.val.1), by
    refine (low_cont ω).comp (at_cont.comp (Continuous.prodMk ?_ ?_)) <;> fun_prop⟩

/-- The section on the inner cylinders. -/
def midSec (ω : ℂ) : C(Seams × I, ℂ) :=
  ⟨fun p ↦ phasing ω p.1.1 p.2 * low ω (at_ ((1 + 3 * (p.2 : ℝ)) / 4) p.1.2), by
    have c1 : Continuous fun p : Seams × I ↦ phasing ω p.1.1 p.2 := by
      have : Continuous fun q : Fin 3 × ℝ ↦ phasing ω q.1 q.2 :=
        continuous_prod_of_discrete_left.2 fun i ↦ phasing_cont ω i
      exact this.comp ((show Continuous fun p : Seams × I ↦ p.1.1 from
        continuous_fst.comp continuous_fst).prodMk
          (continuous_subtypeVal.comp continuous_snd))
    have c2 : Continuous fun p : Seams × I ↦ p.1.2 := continuous_snd.comp continuous_fst
    exact c1.mul ((low_cont ω).comp (at_cont.comp (Continuous.prodMk (by fun_prop) c2)))⟩

/-- The section on frames. -/
def frameSec (ω : ℂ) (v : F) : ℂ :=
  (conj (v 0) * v 1 + ω * (conj (v 1) * v 2) + ω ^ 2 * (conj (v 2) * v 0)) / 2

theorem frameSec_phase (ω : ℂ) (g : Circle) (v : Frame) :
    frameSec ω (phase g v).val = frameSec ω v.val := by
  have e : conj (g : ℂ) * g = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, g.norm_coe]
    simp
  simp only [frameSec, phase, map_mul]
  linear_combination (conj (v.val 0) * v.val 1 + ω * (conj (v.val 1) * v.val 2) +
    ω ^ 2 * (conj (v.val 2) * v.val 0)) / 2 * e

/-- The section on the plane. -/
def planeSec (ω : ℂ) : C(Plane, ℂ) where
  toFun := Quotient.lift (fun v : Frame ↦ frameSec ω v.val) (by
    intro v w e
    obtain ⟨g, rfl⟩ := (qeq v w).1 (Quotient.sound e)
    exact frameSec_phase ω g w)
  continuous_toFun := by
    refine quotient.continuous_iff.2 ?_
    change Continuous fun v : Frame ↦ frameSec ω v.val
    have c (i : Fin 3) : Continuous fun v : Frame ↦ v.val i :=
      (continuous_apply i).comp continuous_subtypeVal
    have d (i : Fin 3) : Continuous fun v : Frame ↦ conj (v.val i) :=
      Complex.continuous_conj.comp (c i)
    exact ((((d 0).mul (c 1)).add (continuous_const.mul ((d 1).mul (c 2)))).add
      (continuous_const.mul ((d 2).mul (c 0)))).div_const 2

theorem planeSec_face {ω : ℂ} (h : ω ^ 3 = 1) (i : Fin 3) (x : S3) :
    planeSec ω (FreePlug.face i x) = ω ^ (i : ℕ) * low ω (at_ 1 x) := by
  change frameSec ω (faceVec i x) = _
  have o : ω ^ 4 = ω := by linear_combination ω * h
  have c2 : conj (2 : ℂ) = 2 := Complex.conj_ofNat 2
  fin_cases i <;> simp [frameSec, low, at_, c2]
  · ring
  · linear_combination (-conj (x.val 1)) * h
  · linear_combination (-(ω * conj (x.val 1)) - conj (x.val 0) * x.val 1 / 2) * h

/-- The section of weight one on the free plug. -/
def plug {ω : ℂ} (h : ω ^ 3 = 1) : C(Upper, ℂ) :=
  desc (seams inner) (seams FreePlug.face) (shellSec ω) (planeSec ω) (midSec ω)
    (fun x ↦ by
      change phasing ω x.1 ((0 : I) : ℝ) * low ω (at_ _ x.2) = low ω (at_ _ x.2)
      rw [phasing_zero ω x.1 (by simp), one_mul]
      congr 2
      change (1 + 3 * (0 : ℝ)) / 4 = (2 - (0 : ℝ)) / 8
      norm_num)
    (fun x ↦ by
      change phasing ω x.1 ((1 : I) : ℝ) * low ω (at_ _ x.2) = planeSec ω (FreePlug.face x.1 x.2)
      rw [phasing_one ω x.1 (by simp), planeSec_face h]
      norm_num)

variable {ω : ℂ} (h : ω ^ 3 = 1)

theorem plug_left (p : Shell) : plug h (left _ _ p) = low ω (at_ ((2 - (p.val.2.1 : ℝ)) / 8) p.val.1) :=
  rfl

theorem plug_right (v : Frame) : plug h (right _ _ (q v)) = frameSec ω v.val := rfl

theorem plug_mid (i : Fin 3) (x : S3) (t : I) : plug h (mid (seams inner) (seams FreePlug.face) ((i, x), t)) =
    phasing ω i t * low ω (at_ ((1 + 3 * (t : ℝ)) / 4) x) :=
  desc_mid _ _ _ _ _ _ _ _

theorem frameSec_diag (g : H) (v : Frame) : frameSec ω (diag g v).val = root g * frameSec ω v.val := by
  have c := root_cube g
  simp only [frameSec, diag, map_mul, map_pow, root_conj]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, one_mul, pow_one]
  linear_combination (ω * (conj (v.val 1) * v.val 2) * root g / 2 +
    ω ^ 2 * (conj (v.val 2) * v.val 0) * root g / 2) * c

theorem plug_smul (g : H) (y : Upper) : plug h (g • y) = root g * plug h y := by
  apply DoubleCyl.cases (P := fun y ↦ plug h (g • y) = root g * plug h y) _ _ y (fun p ↦ ?_)
    (fun v ↦ ?_) (fun s t ↦ ?_)
  · exact low_twist ω g _ p.val.1
  · obtain ⟨v, rfl⟩ := quotient.surjective v
    exact frameSec_diag g v
  · have e : g • center (seams inner) (seams FreePlug.face) s t =
        mid (seams inner) (seams FreePlug.face) (g • s, t.val) :=
      (mid_center (seams inner) (seams FreePlug.face) (g • s) t).symm
    rw [e, ← mid_center]
    obtain ⟨i, x⟩ := s
    have k := plug_mid h i (twist g x) t
    refine k.trans ?_
    rw [plug_mid, low_twist]
    ring

end Chiral.Generic
