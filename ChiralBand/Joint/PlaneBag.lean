-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PlugPlane

@[expose] public section

/-! Two projective charts. In each chart the selected coordinate is made
real and positive. The other two coordinates then range over a shell. -/
noncomputable section
namespace PlanePatch
open FreePlug Topology Metric LensTower
open scoped ComplexConjugate unitInterval

abbrev Pair := ℂ × ℂ

def Bag (b : Bool) := {w : Pair | 1 ≤ ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 ∧ ‖w.1‖ ≤ 2 ∧
  2 * ‖w.1‖ ^ 2 + 3 * ‖w.2‖ ^ 2 < 10 ∧ (b = true → 5 < ‖w.1‖ ^ 2 + 3 * ‖w.2‖ ^ 2)}

def lead (i : Bool) : Fin 3 := if i then 2 else 1

theorem length (v : Frame) (i : Bool) :
    ‖v.val 0‖ ^ 2 + ‖v.val (lead i)‖ ^ 2 + ‖v.val (lead (!i))‖ ^ 2 = 5 := by
  have h := ((frame_iff _).mp v.prop).2
  rw [Fin.sum_univ_three] at h
  cases i <;> simp [lead] <;> linarith

def mag (j : Fin 3) : Plane → ℝ :=
  Quotient.lift (fun z : Frame => ‖z.val j‖) (by
    intro x y e
    obtain ⟨a,rfl⟩ := (qeq x y).mp (Quotient.sound e)
    simp [phase,a.norm_coe])

theorem mag_cont (j : Fin 3) : Continuous (mag j) :=
  FreePlug.quotient.continuous_iff.mpr
    (((continuous_apply j).comp continuous_subtypeVal).norm)

def entry (j k : Fin 3) : Plane → ℂ :=
  Quotient.lift (fun z : Frame => conj (z.val j) * z.val k) (by
    intro x y e
    obtain ⟨a,rfl⟩ := (qeq x y).mp (Quotient.sound e)
    change conj ((a : ℂ) * y.val j) * (a * y.val k) = _
    rw [map_mul,mul_mul_mul_comm,mul_comm _ (a : ℂ),Complex.mul_conj,Complex.normSq_eq_norm_sq,a.norm_coe]
    simp)

theorem entry_cont (j k : Fin 3) : Continuous (entry j k) :=
  FreePlug.quotient.continuous_iff.mpr
    ((((continuous_apply j).comp continuous_subtypeVal).star).mul
      ((continuous_apply k).comp continuous_subtypeVal))

def patch (i : Bool) := {z : Plane | mag (lead (!i)) z ^ 2 < 2 * mag (lead i) z ^ 2}

theorem patch_open (i : Bool) : IsOpen (patch i) :=
  isOpen_lt ((mag_cont _).pow 2) (continuous_const.mul ((mag_cont _).pow 2))

theorem mag_sq (i : Bool) (v : Frame) :
    q v ∈ patch i ↔ ‖v.val (lead (!i))‖ ^ 2 < 2 * ‖v.val (lead i)‖ ^ 2 := Iff.rfl

theorem patch_cover : patch false ∪ patch true = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨v,rfl⟩ := FreePlug.quotient.surjective x
  rw [Set.mem_union,mag_sq,mag_sq]
  have s := length v false
  have h := ((frame_iff _).mp v.prop).1 0
  norm_num [lead] at s ⊢
  by_contra! t
  nlinarith [norm_nonneg (v.val 0)]

def region (i b : Bool) := {x : Plane | x ∈ patch i ∧ (b = true → x ∈ patch (!i))}

def lift (i : Bool) (w : Pair) : F :=
  fun j => if j = 0 then w.1 else if j = lead i then
    ↑(Real.sqrt (5 - ‖w.1‖ ^ 2 - ‖w.2‖ ^ 2)) else w.2

@[simp] theorem lift_zero (i : Bool) (w : Pair) : lift i w 0 = w.1 := by simp [lift]
@[simp] theorem lift_lead (i : Bool) (w : Pair) :
    lift i w (lead i) = ↑(Real.sqrt (5 - ‖w.1‖ ^ 2 - ‖w.2‖ ^ 2)) := by
  cases i <;> simp [lift,lead]
@[simp] theorem lift_rest (i : Bool) (w : Pair) : lift i w (lead (!i)) = w.2 := by
  cases i <;> simp [lift,lead]

theorem lift_cont (i : Bool) : Continuous (lift i) := by
  apply continuous_pi
  intro j
  unfold lift
  split_ifs <;> fun_prop

end PlanePatch
