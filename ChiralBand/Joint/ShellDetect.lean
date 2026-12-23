-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.FreePlugShellHomology

@[expose] public section

/-! A separate detector for every inner sphere. Shearing the first
coordinate makes the cubic on its zero set a strictly positive real.
The quadratic factor then selects exactly one of the three sheets. -/
noncomputable section
namespace FreePlug.Detect
open LensTower
open scoped ComplexConjugate unitInterval

abbrev c (p : Shell) := cutoff p.val.2.1
abbrev u (p : Shell) := p.val.1.val 0
abbrev v (p : Shell) := p.val.1.val 1
abbrev z (p : Shell) := p.val.2.2

def first (p : Shell) := u p - (c p : ℂ) * conj (v p)
def weight (p : Shell) := 1 - c p + c p ^ 2 * ‖v p‖ ^ 2
def chosen (r : H) (p : Shell) := root r * A2.cbrt (weight p)

def detector (r : H) (p : Shell) :=
  v p * (z p ^ 2 + chosen r p * z p + chosen r p ^ 2) * root r / 3 + (z p - chosen r p)

theorem weight_eq (p : Shell) (e : first p = 0) : z p ^ 3 = (weight p : ℂ) := by
  have h : z p ^ 3 = 1 - (c p : ℂ) + c p * (u p * v p) := p.prop
  rw [sub_eq_zero.mp e] at h
  rw [h,weight,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_one,
    Complex.ofReal_mul,Complex.ofReal_pow,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  ring

theorem second_ne (p : Shell) (e : first p = 0) : v p ≠ 0 := by
  intro h
  have k : u p = 0 := by simpa only [first,h,map_zero,mul_zero,sub_zero] using e
  have eq : ‖u p‖ ^ 2 + ‖v p‖ ^ 2 = 1 := (Puncture.sphere_iff _).mp p.val.1.prop
  simp [k,h] at eq

theorem weight_pos (p : Shell) (e : first p = 0) : 0 < weight p := by
  have h : c p ≤ 1 := (cutoff_bounds _).2
  rcases h.eq_or_lt with h|h
  · have := second_ne p e
    rw [weight,h]
    simp [this]
  exact add_pos_of_pos_of_nonneg (sub_pos.mpr h) (by positivity)

theorem detector_ne (r : H) (p : Shell) (e : first p = 0) : detector r p ≠ 0 := by
  have h := weight_pos p e
  have rt : root r ≠ 0 := Units.ne_zero r.val.val
  have b : chosen r p ≠ 0 := mul_ne_zero rt (A2.cbrt_ne h)
  unfold detector
  by_cases a : z p = chosen r p
  · rw [a,sub_self,add_zero,show chosen r p ^ 2 + chosen r p * chosen r p +
        chosen r p ^ 2 = 3 * chosen r p ^ 2 by ring]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (second_ne p e)
      (mul_ne_zero (by norm_num) (pow_ne_zero _ b))) rt) (by norm_num)
  have hx : chosen r p ^ 3 = z p ^ 3 := by
    rw [chosen,mul_pow,root_cube,one_mul,A2.cbrt_pow h.le,weight_eq p e]
  have eq : (z p - chosen r p) *
      (z p ^ 2 + chosen r p * z p + chosen r p ^ 2) = 0 := by linear_combination -hx
  rw [(mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr a),mul_zero,zero_mul,zero_div,zero_add]
  exact sub_ne_zero.mpr a

end FreePlug.Detect
