-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PillowArcs

@[expose] public section

/-! Increasing coordinate changes sending the two branch values to 0 and 1. -/
noncomputable section
namespace Pillow
open CapHomology (S1)
open CapHomology.RealHandle Topology
open scoped unitInterval ComplexConjugate

namespace Stretch
open Set

def clamp (u t : ℝ) := max (-u) (min t u)

theorem clamp_mono (u : ℝ) : Monotone (clamp u) :=
  fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl)

theorem rest_mono (u : ℝ) : Monotone (fun t => t - clamp u t) := by
  intro x y h
  unfold clamp
  simp only [max_def,min_def]
  split_ifs <;> linarith

def trans (a u t : ℝ) :=
  (clamp u t + u) / (2*u) + (t - clamp u t) * (a/(1-u))

theorem trans_mono {a u : ℝ} (ha : 0 < a) (hu : 0 < u) (hu' : u < 1) :
    StrictMono (trans a u) := by
  intro x y h
  have h₁ := clamp_mono u h.le
  have h₂ : x - clamp u x ≤ y - clamp u y := rest_mono u h.le
  have h₃ : 0 < a/(1-u) := div_pos ha (by linarith)
  have h₄ : 0 < 2*u := by positivity
  unfold trans
  rcases h₁.eq_or_lt with h' | h'
  · rw [h']
    exact add_lt_add_right (mul_lt_mul_of_pos_right (by linarith) h₃) _
  · exact add_lt_add_of_lt_of_le (div_lt_div_of_pos_right (by linarith) h₄)
      (mul_le_mul_of_nonneg_right h₂ h₃.le)

theorem trans_first {a u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    trans a u (-1) = -a := by
  rw [trans,clamp,min_eq_left (by linarith),max_eq_left (by linarith)]
  field_simp [show 1-u ≠ 0 by linarith]
  ring

theorem trans_last {a u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    trans a u 1 = 1+a := by
  rw [trans,clamp,min_eq_right hu'.le,max_eq_right (by linarith)]
  field_simp [show 1-u ≠ 0 by linarith]
  ring

theorem trans_lo {a u : ℝ} (hu : 0 < u) : trans a u (-u) = 0 := by
  rw [trans,clamp,min_eq_left (by linarith),max_self]
  ring

theorem trans_hi {a u : ℝ} (hu : 0 < u) : trans a u u = 1 := by
  rw [trans,clamp,min_self,max_eq_right (by linarith)]
  field_simp
  ring

theorem trans_cont (a u : ℝ) : Continuous (trans a u) := by
  unfold trans clamp
  fun_prop

theorem onto {f : ℝ → ℝ} (hc : Continuous f) {a b : ℝ}
    (h : f (-1) = a) (h' : f 1 = b) (v : ℝ) (hv : v ∈ Icc a b) :
    ∃ t : J, f t.val = v := by
  rw [← h,← h'] at hv
  obtain ⟨t,ht,e⟩ := intermediate_value_Icc (show (-1:ℝ) ≤ 1 by norm_num) hc.continuousOn hv
  exact ⟨⟨t,ht⟩,e⟩

theorem inside {f : ℝ → ℝ} (hm : StrictMono f) {a b : ℝ}
    (h : f (-1) = a) (h' : f 1 = b) (t : J) :
    f t.val ∈ Ioo a b ↔ |t.val| ≠ 1 := by
  rw [← h,← h',mem_Ioo,hm.lt_iff_lt,hm.lt_iff_lt]
  have he := abs_le.mpr t.property
  exact (abs_lt.symm).trans ⟨fun hx => hx.ne,fun hn => lt_of_le_of_ne he hn⟩

theorem within {f : ℝ → ℝ} (hm : StrictMono f) {a b : ℝ}
    (h : f (-1) = a) (h' : f 1 = b) (t : J) :
    f t.val ∈ Icc a b := by
  rw [← h,← h']
  exact ⟨hm.monotone t.property.1,hm.monotone t.property.2⟩

end Stretch
end Pillow
