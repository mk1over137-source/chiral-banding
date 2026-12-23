-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.ShellDetect

@[expose] public section

/-! Two polynomial descriptions of the same projective point. A rank-one
matrix controls both the branch locus and the collapsing cubic roots. -/
noncomputable section
namespace FreePlug.Van
open LensTower
open scoped ComplexConjugate unitInterval
open Detect

def scale (p : Shell) := A2.cbrt (1 - c p)
def diff (p : Shell) := z p - scale p
def quad (p : Shell) := z p ^ 2 + scale p * z p + scale p ^ 2
def second (p : Shell) := (c p : ℂ) * v p

theorem cubic (p : Shell) : scale p ^ 3 = 1 - (c p : ℂ) := by
  rw [scale,A2.cbrt_pow (sub_nonneg.mpr (cutoff_bounds _).2),Complex.ofReal_sub,
    Complex.ofReal_one]

theorem compatible (p : Shell) : u p * second p = quad p * diff p := by
  have e : z p ^ 3 = 1 - (c p : ℂ) + c p * (u p * v p) := p.prop
  unfold second quad diff
  linear_combination cubic p - e

theorem cover (p : Shell) :
    (u p,diff p) ≠ (0 : ℂ × ℂ) ∨ (quad p,second p) ≠ (0 : ℂ × ℂ) := by
  by_cases h : (u p,diff p) = (0 : ℂ × ℂ)
  · right
    have hu : u p = 0 := congrArg Prod.fst h
    have hz : z p = scale p := sub_eq_zero.mp (congrArg Prod.snd h)
    intro e
    have hq : quad p = 0 := congrArg Prod.fst e
    have hv : (c p : ℂ) * v p = 0 := congrArg Prod.snd e
    have k : 3 * scale p ^ 2 = 0 := by
      unfold quad at hq
      rw [hz] at hq
      linear_combination hq
    have l : scale p = 0 := by simpa using k
    have hc : (c p : ℂ) = 1 := by
      have j := cubic p
      rw [l,zero_pow (by decide)] at j
      exact (sub_eq_zero.mp j.symm).symm
    rw [hc,one_mul] at hv
    have unit : ‖u p‖ ^ 2 + ‖v p‖ ^ 2 = 1 := (Puncture.sphere_iff _).mp p.val.1.prop
    simp [hu,hv] at unit
  exact .inl h

@[fun_prop] theorem diff_cont : Continuous diff := by unfold diff z scale c; fun_prop
@[fun_prop] theorem quad_cont : Continuous quad := by unfold quad z scale c; fun_prop
@[fun_prop] theorem second_cont : Continuous second := by unfold second c v; fun_prop

end FreePlug.Van
