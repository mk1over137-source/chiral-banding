-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.ProjLines

@[expose] public section

/-! Projection away from the third coordinate axis retracts the punctured
plane onto the projective line where the coordinates sum to zero (`retract`). -/
noncomputable section
namespace Chiral.Pinch.Proj
open FreePlug FreePlug.Surfaces PlanePatch Topology
open CategoryTheory HomologicalComplex CapHomology

def flat (v : Frame) : F := ![v.val 0,v.val 1,-(v.val 0+v.val 1)]
def mass (v : Frame) := ∑ i, ‖flat v i‖^2

theorem mass_pos (v : Frame) : 0 < mass v := by
  obtain ⟨h,k⟩ := (frame_iff _).mp v.prop
  rw [Fin.sum_univ_three] at k
  rw [mass,Fin.sum_univ_three]
  change 0 < ‖v.val 0‖^2 + ‖v.val 1‖^2 + ‖flat v 2‖^2
  nlinarith [h 2,norm_nonneg (v.val 2),sq_nonneg ‖flat v 2‖]

def spread (v : Frame) := Real.sqrt (5 / mass v)

def flattened (v : Frame) : Frame :=
  lineRep ((spread v : ℂ) • flat v) (by
    simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
    simp [flat,Fin.sum_univ_three]) (by
      have e : spread v ^ 2 = 5 / mass v :=
        Real.sq_sqrt (div_pos (by norm_num) (mass_pos v)).le
      simp only [Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,← Finset.mul_sum,
        Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ spread v from Real.sqrt_nonneg _),e]
      exact div_mul_cancel₀ _ (mass_pos v).ne')

theorem flat_cont : Continuous flat := by
  apply continuous_pi
  intro i
  have h (k : Fin 3) : Continuous (fun x : Frame => x.val k) :=
    (continuous_apply k).comp continuous_subtypeVal
  fin_cases i
  · exact h 0
  · exact h 1
  · exact ((h 0).add (h 1)).neg

theorem flattened_cont : Continuous flattened := by
  have h : Continuous mass := by
    unfold mass
    apply continuous_finsetSum
    intro i _
    exact (((continuous_apply i).comp flat_cont).norm).pow _
  have hs : Continuous spread :=
    Real.continuous_sqrt.comp (continuous_const.div h fun v => (mass_pos v).ne')
  exact ((Complex.continuous_ofReal.comp hs).smul flat_cont).subtype_mk _

theorem flat_phase (a : Circle) (v : Frame) :
    flat (phase a v) = (a : ℂ) • flat v := by
  funext i
  fin_cases i <;> simp [flat,phase,mul_add]

theorem flattened_phase (a : Circle) (v : Frame) :
    flattened (phase a v) = phase a (flattened v) := by
  have h : spread (phase a v) = spread v := by
    simp [spread,mass,flat_phase,a.norm_coe]
  apply Subtype.ext
  change (spread (phase a v) : ℂ) • flat (phase a v) =
      (a : ℂ) • ((spread v : ℂ) • flat v)
  rw [h,flat_phase,smul_comm]

theorem flattened_mem (v : Frame) : q (flattened v) ∈ line := by
  rw [mem_line]
  change ∑ i, ((spread v : ℂ) • flat v) i = 0
  simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
  simp [flat,Fin.sum_univ_three]

def retract : C(Plane,↥line) := by
  let f : Plane → ↥line := Quotient.lift (fun v => ⟨q (flattened v),flattened_mem v⟩) (by
    intro x y e
    obtain ⟨a,rfl⟩ := (qeq x y).mp (Quotient.sound e)
    exact Subtype.ext ((qeq _ _).mpr ⟨a,(flattened_phase a y).symm⟩))
  exact ⟨f,FreePlug.quotient.continuous_iff.mpr
    ((FreePlug.quotient.continuous.comp flattened_cont).subtype_mk _)⟩

theorem retract_first (x : ↥line) : retract (first x) = x := by
  obtain ⟨v,hv⟩ := FreePlug.quotient.surjective x.val
  have h := (mem_line v).mp (hv.symm ▸ x.prop)
  rw [Fin.sum_univ_three] at h
  have he : flat v = v.val := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact (eq_neg_of_add_eq_zero_right h).symm
  have hk : mass v = 5 := by
    rw [mass,he]
    exact ((frame_iff _).mp v.prop).2
  have hf : flattened v = v := by
    apply Subtype.ext
    change (spread v : ℂ) • flat v = v.val
    norm_num [spread,hk,he]
  apply Subtype.ext
  change (retract x.val).val = x.val
  rw [← hv]
  exact congrArg q hf

end Chiral.Pinch.Proj
