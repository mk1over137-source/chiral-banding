-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.DetectOrbit

@[expose] public section

/-! Cut the knot at q and interpolate arguments in the resulting open interval. -/
noncomputable section
namespace Chiral.Orbit
open LensTower LensBranch Set Topology Real
open scoped unitInterval

def shifted (q x : S3) := -(key x / key q)
def angle (q x : S3) := Complex.arg (shifted q x)
def domain (q : S3) := shifted q ⁻¹' Complex.slitPlane

theorem shifted_cont (q : S3) : Continuous (shifted q) := key_cont.div_const _ |>.neg

theorem domain_open (q : S3) : IsOpen (domain q) :=
  Complex.isOpen_slitPlane.preimage (shifted_cont q)

theorem angle_cont (q : S3) : ContinuousOn (angle q) (domain q) := by
  intro x hx
  exact ((Complex.continuousAt_arg hx).comp (shifted_cont q).continuousAt).continuousWithinAt

theorem shifted_self {q : S3} (hq : q ∈ range standard) : shifted q q = -1 := by
  have hn : key q ≠ 0 := norm_ne_zero_iff.mp ((key_norm q hq).trans_ne one_ne_zero)
  rw [shifted,div_self hn]

theorem shifted_norm {q x : S3} (hq : q ∈ range standard) (hx : x ∈ range standard) :
    ‖shifted q x‖ = 1 := by
  rw [shifted,norm_neg,norm_div,key_norm q hq,key_norm x hx,div_one]

theorem angle_inj {q : S3} (hq : q ∈ range standard) :
    InjOn (angle q) (range standard) := by
  intro x hx y hy h
  have hh := Complex.ext_norm_arg ((shifted_norm hq hx).trans (shifted_norm hq hy).symm) h
  have hn : key q ≠ 0 := norm_ne_zero_iff.mp ((key_norm q hq).trans_ne one_ne_zero)
  exact separates hx hy ((div_left_inj₀ hn).mp (neg_injective hh))

theorem at_cut {q : S3} (hq : q ∈ range standard) : angle q q = π := by
  rw [angle,shifted_self hq,Complex.arg_neg_one]

theorem in_domain {q x : S3} (hq : q ∈ range standard) (hx : x ∈ range standard)
    (h : x ≠ q) : x ∈ domain q := by
  apply Complex.mem_slitPlane_iff_arg.mpr
  refine ⟨?_, norm_ne_zero_iff.mp ((shifted_norm hq hx).trans_ne one_ne_zero)⟩
  intro hh
  exact h (angle_inj hq hx hq (hh.trans (at_cut hq).symm))

theorem angle_lt {q x : S3} (hx : x ∈ domain q) : angle q x < π :=
  lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.slitPlane_arg_ne_pi hx)

def delta (p q : S3) (t : I) (x : S3) := t.val * (angle q p - angle q x)
def move (p q : S3) (t : I) (x : S3) := turn (delta p q t x) x

theorem angle_move {p q x : S3} (hp : p ∈ domain q) (hq : q ∈ range standard)
    (hx : x ∈ range standard) (hd : x ∈ domain q) (t : I) :
    angle q (move p q t x) = delta p q t x + angle q x := by
  have hk : phase (angle q x) = shifted q x := by
    simpa [phase,angle,shifted_norm hq hx] using Complex.norm_mul_exp_arg_mul_I (shifted q x)
  have hh : shifted q (move p q t x) = phase (delta p q t x + angle q x) := by
    rw [phase_add,hk,move,shifted,shifted,key_turn _ x hx]
    ring
  change Complex.arg (shifted q (move p q t x)) = _
  rw [hh]
  have hp' : -π < angle q p := Complex.neg_pi_lt_arg _
  have hx' : -π < angle q x := Complex.neg_pi_lt_arg _
  have u : 0 ≤ 1-t.val := sub_nonneg.mpr t.property.2
  have l : 0 ≤ t.val := t.property.1
  have h₁ : -π < delta p q t x + angle q x := by
    unfold delta
    rcases l.eq_or_lt with h|h
    · rw [← h,zero_mul,zero_add]
      exact hx'
    nlinarith [mul_lt_mul_of_pos_left hp' h,mul_le_mul_of_nonneg_left hx'.le u]
  have h₂ : delta p q t x + angle q x ≤ π := by
    unfold delta
    nlinarith [mul_le_mul_of_nonneg_left (angle_lt hp).le l,
      mul_le_mul_of_nonneg_left (angle_lt hd).le u]
  simpa only [Circle.coe_exp,phase] using Circle.arg_exp h₁ h₂

theorem reach {p q x : S3} (hp : p ∈ range standard) (hq : q ∈ range standard)
    (hn : p ≠ q) (hx : x ∈ range standard) (hd : x ∈ domain q) :
    move p q 1 x = p := by
  apply angle_inj hq ((turn_range _ _).mpr hx) hp
  change angle q (move p q 1 x) = angle q p
  rw [angle_move (in_domain hq hp hn) hq hx hd]
  simp [delta]

theorem avoid {p q x : S3} (hp : p ∈ range standard) (hq : q ∈ range standard)
    (hn : p ≠ q) (hx : x ∈ range standard) (hd : x ∈ domain q) (hx' : x ≠ p)
    {t : I} (ht : t < 1) : move p q t x ≠ p ∧ move p q t x ≠ q := by
  have hd' := in_domain hq hp hn
  have hh := angle_move hd' hq hx hd t
  have h : t.val < 1 := ht
  unfold delta at hh
  constructor
  · intro hmp
    rw [hmp] at hh
    apply hx' (angle_inj hq hx hp ?_)
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (1-t.val) * (angle q x-angle q p) = 0 by
      linarith)).resolve_left (sub_pos.mpr h).ne'
  · intro hmq
    rw [hmq,at_cut hq] at hh
    nlinarith [mul_lt_mul_of_pos_left (angle_lt hd) (sub_pos.mpr h),
      mul_le_mul_of_nonneg_left (angle_lt hd').le t.property.1]

end Chiral.Orbit
