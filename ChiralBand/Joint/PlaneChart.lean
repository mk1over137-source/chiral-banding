-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PlaneBag

@[expose] public section

noncomputable section
namespace PlanePatch
open FreePlug Topology Metric LensTower
open scoped ComplexConjugate unitInterval

variable (i b : Bool)
theorem pos (w : ↥(Bag b)) : 0 < 5 - ‖w.val.1‖ ^ 2 - ‖w.val.2‖ ^ 2 := by
  linarith [w.prop.2.2.1,sq_nonneg ‖w.val.2‖]

theorem lead_norm (w : ↥(Bag b)) :
    ‖lift i w.val (lead i)‖ ^ 2 = 5 - ‖w.val.1‖ ^ 2 - ‖w.val.2‖ ^ 2 := by
  rw [lift_lead,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (pos b w).le]

theorem lift_mem (w : ↥(Bag b)) : lift i w.val ∈ FrameSet := by
  have d := lead_norm i b w
  have a : ‖lift i w.val (lead i)‖ ≤ 2 := by nlinarith [w.prop.1]
  have c : ‖lift i w.val (lead (!i))‖ ≤ 2 := by
    rw [lift_rest]
    nlinarith [w.prop.2.2.1,sq_nonneg ‖w.val.1‖]
  have e : ‖lift i w.val 0‖ ≤ 2 := by rw [lift_zero]; exact w.prop.2.1
  have s : ‖lift i w.val 0‖ ^ 2 + ‖lift i w.val (lead i)‖ ^ 2 +
      ‖lift i w.val (lead (!i))‖ ^ 2 = 5 := by rw [d,lift_zero,lift_rest]; ring
  apply (frame_iff _).mpr
  rw [Fin.sum_univ_three]
  constructor
  · intro j
    cases i <;> fin_cases j <;> first | exact a | exact e | exact c
  · cases i
    · exact s
    · exact (add_right_comm _ _ _).trans s

def point (w : ↥(Bag b)) : Frame := ⟨lift i w.val,lift_mem i b w⟩

theorem point_mem (w : ↥(Bag b)) : q (point i b w) ∈ region i b := by
    constructor
    · rw [mag_sq]; change ‖lift i w.val (lead (!i))‖^2 < 2 * ‖lift i w.val (lead i)‖^2
      rw [lift_rest,lead_norm]; linarith [w.prop.2.2.1]
    · intro h; rw [mag_sq,Bool.not_not]
      change ‖lift i w.val (lead i)‖^2 < 2 * ‖lift i w.val (lead (!i))‖^2
      rw [lift_rest,lead_norm]; linarith [w.prop.2.2.2 h]

def forward : C(↥(Bag b),↥(region i b)) :=
  ⟨fun w => ⟨q (point i b w),point_mem i b w⟩,
    (FreePlug.quotient.continuous.comp
      (((lift_cont i).comp continuous_subtypeVal).subtype_mk _)).subtype_mk _⟩

theorem positive (x : ↥(region i b)) : 0 < mag (lead i) x.val := by
  obtain ⟨v,hv⟩ := FreePlug.quotient.surjective x.val
  have s := x.prop.1
  rw [← hv,mag_sq] at s
  rw [← hv]
  change 0 < ‖v.val (lead i)‖
  by_contra! h
  nlinarith [sq_nonneg ‖v.val (lead (!i))‖,norm_nonneg (v.val (lead i))]

def readOff (x : ↥(region i b)) : Pair :=
  (entry (lead i) 0 x.val / mag (lead i) x.val,
    entry (lead i) (lead (!i)) x.val / mag (lead i) x.val)

theorem read_cont : Continuous (readOff i b) := by
  have h (x : ↥(region i b)) : (mag (lead i) x.val : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (positive i b x).ne'
  have c := Complex.continuous_ofReal.comp ((mag_cont (lead i)).comp
    (continuous_subtypeVal (p := fun z => z ∈ region i b)))
  exact (((entry_cont _ _).comp continuous_subtypeVal).div c h).prodMk
    (((entry_cont _ _).comp continuous_subtypeVal).div c h)

theorem read_forward (w : ↥(Bag b)) : readOff i b (forward i b w) = w.val := by
  let u := lift i w.val
  change (conj (u (lead i)) * u 0 / ↑‖u (lead i)‖,
    conj (u (lead i)) * u (lead (!i)) / ↑‖u (lead i)‖) = _
  have h := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (pos b w)).ne'
  simp only [u,lift_zero,lift_rest,lift_lead,Complex.conj_ofReal,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_div_cancel_left₀ _ h]

end PlanePatch
