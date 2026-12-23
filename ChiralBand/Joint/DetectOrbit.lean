-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.ExactExterior

@[expose] public section

/-!
# Global orbit coordinate on the marked knot

On the sphere the action with weights (9,2) preserves the standard
knot. The monomial z₀ conj(z₁)⁴ divided by its constant amplitude
recovers the original phase because 9 − 4·2 = 1. The monomial is
continuous on the whole sphere, including both coordinate axes.
-/
noncomputable section
namespace Chiral.Orbit
open SphereBand LensTower LensBranch Set Topology
open scoped ComplexConjugate unitInterval

def turn (t : ℝ) (x : S3) : S3 :=
  ⟨!₂[phase t ^ 9 * x.val 0, phase t ^ 2 * x.val 1], by
    apply circle_mem
    simp only [norm_mul,norm_pow,norm_phase,one_pow,one_mul]
    rw [← TorusChart.normV,mem_sphere_zero_iff_norm.mp x.property,one_pow]⟩

theorem turn_cont : Continuous (fun v : ℝ × S3 => turn v.1 v.2) := by
  apply Continuous.subtype_mk
  change Continuous (fun v : ℝ × S3 =>
    (!₂[phase v.1 ^ 9 * v.2.val 0, phase v.1 ^ 2 * v.2.val 1] : V))
  unfold phase
  fun_prop

theorem phase_add (t u : ℝ) : phase (t+u) = phase t * phase u := by
  rw [phase,Complex.ofReal_add,add_mul,Complex.exp_add]
  rfl

theorem phase_ne (t : ℝ) : phase t ≠ 0 := Complex.exp_ne_zero _

theorem turn_zero (x : S3) : turn 0 x = x := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [turn,phase]

theorem turn_cancel (t : ℝ) (x : S3) : turn (-t) (turn t x) = x := by
  have h : phase (-t) = (phase t)⁻¹ := by simp [phase,Complex.exp_neg]
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [turn,h,phase_ne t]

def amp : ℂ := ↑(Real.sqrt (1/2 : ℝ))
theorem amp_ne : amp ≠ 0 := by unfold amp; exact Complex.ofReal_ne_zero.mpr (by positivity)

theorem coord0 (t : ℝ) : (standard t).val 0 = amp * phase t^9 := by
  rw [standard_zero,phase_pow]
  norm_num [amp]

theorem coord1 (t : ℝ) : (standard t).val 1 = amp * phase t^2 := by
  rw [standard_one,phase_pow]
  norm_num [amp]

theorem turn_standard (t u : ℝ) : turn t (standard u) = standard (t+u) := by
  apply Subtype.ext
  ext i
  fin_cases i
  · change phase t ^ 9 * (standard u).val 0 = (standard (t+u)).val 0
    rw [coord0,coord0,phase_add]
    ring
  · change phase t ^ 2 * (standard u).val 1 = (standard (t+u)).val 1
    rw [coord1,coord1,phase_add]
    ring

theorem turn_range (t : ℝ) (x : S3) :
    turn t x ∈ range standard ↔ x ∈ range standard := by
  constructor
  · rintro ⟨u,h⟩
    exact ⟨-t+u,by rw [← turn_standard,h,turn_cancel]⟩
  · rintro ⟨u,rfl⟩
    exact ⟨t+u,(turn_standard t u).symm⟩

def key (x : S3) : ℂ := (x.val 0) * (conj (x.val 1))^4 / amp^5

theorem key_cont : Continuous key := by unfold key; fun_prop

theorem key_standard (t : ℝ) : key (standard t) = phase t := by
  have hc : conj (phase t) = (phase t)⁻¹ := by
    simp [phase,← Complex.exp_conj,Complex.exp_neg]
  have ha : conj amp = amp := by simp [amp]
  have h := amp_ne
  have hn := phase_ne t
  rw [key,coord0,coord1,map_mul,map_pow,hc,ha]
  field_simp

theorem separates : InjOn key (range standard) := by
  rintro _ ⟨t,rfl⟩ _ ⟨u,rfl⟩ he
  rw [key_standard,key_standard] at he
  apply Subtype.ext
  ext i
  fin_cases i
  · exact (coord0 t).trans (by rw [he]; exact (coord0 u).symm)
  · exact (coord1 t).trans (by rw [he]; exact (coord1 u).symm)

theorem key_norm (x : S3) (hx : x ∈ range standard) : ‖key x‖ = 1 := by
  obtain ⟨t,rfl⟩ := hx
  rw [key_standard,norm_phase]

theorem key_turn (t : ℝ) (x : S3) (hx : x ∈ range standard) :
    key (turn t x) = phase t * key x := by
  obtain ⟨u,rfl⟩ := hx
  rw [turn_standard,key_standard,key_standard,phase_add]

end Chiral.Orbit
