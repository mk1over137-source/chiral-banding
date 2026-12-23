-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.BinaryChart

@[expose] public section

/-! Multiply two nonzero binary linear forms. The three homogeneous coefficients
are nonzero as a tuple, and the resulting point of the Hopf cone is unchanged
when either input is rescaled by a nonzero scalar. -/
noncomputable section
namespace Chiral.Pinch.Hopf.Binary
open FreePlug LensTower Topology

def coeff (u v : V) : V := !₂[u 0*v 0,u 0*v 1 + u 1*v 0]

def last (u v : V) : ℂ := u 1*v 1

variable {u v : V}

theorem coeff_ne (hu : u ≠ 0) (hv : v ≠ 0) : coeff u v ≠ 0 ∨ last u v ≠ 0 := by
  by_contra! e
  have a : u 0*v 0 = 0 := congrArg (fun z : V => z 0) e.1
  have b : u 0*v 1 + u 1*v 0 = 0 := congrArg (fun z : V => z 1) e.1
  rcases mul_eq_zero.mp a with p | p
  · have c : u 1 ≠ 0 := fun q => hu (A2.veq p q)
    have d := (mul_eq_zero.mp e.2).resolve_left c
    rw [p,zero_mul,zero_add] at b
    exact hv (A2.veq ((mul_eq_zero.mp b).resolve_left c) d)
  have c : v 1 ≠ 0 := fun q => hv (A2.veq p q)
  have d := (mul_eq_zero.mp e.2).resolve_right c
  rw [p,mul_zero,add_zero] at b
  exact hu (A2.veq ((mul_eq_zero.mp b).resolve_right c) d)

def form (u v : V) (hu : u ≠ 0) (hv : v ≠ 0) : Cone hopf :=
  coord (coeff u v) (last u v) (coeff_ne hu hv)

theorem form_comm (hu : u ≠ 0) (hv : v ≠ 0) : form u v hu hv = form v u hv hu := by
  have a : coeff u v = coeff v u := by
    apply A2.veq
    · exact mul_comm _ _
    change u 0*v 1 + u 1*v 0 = v 0*u 1 + v 1*u 0
    ring
  have b : last u v = last v u := mul_comm _ _
  unfold form
  congr 1

theorem coeff_smul (c d : ℂ) (u v : V) :
    coeff (c • u) (d • v) = (c*d) • coeff u v := by
  apply A2.veq
  · change (c * u 0) * (d * v 0) = (c*d) * (u 0*v 0)
    ring
  change (c * u 0) * (d * v 1) + (c * u 1) * (d * v 0) =
    (c*d) * (u 0*v 1 + u 1*v 0)
  ring

theorem form_smul (c d : ℂ) (hu : u ≠ 0) (hv : v ≠ 0)
    (ha : c • u ≠ 0) (hb : d • v ≠ 0) :
    form (c • u) (d • v) ha hb = form u v hu hv := by
  have a := coeff_smul c d u v
  have b : last (c • u) (d • v) = (c*d) * last u v := by
    change (c * u 1) * (d * v 1) = (c*d) * (u 1*v 1)
    ring
  have h : (c*d) • coeff u v ≠ 0 ∨ (c*d) * last u v ≠ 0 := by
    rw [← a,← b]
    exact coeff_ne ha hb
  refine Eq.trans ?_ (coord_smul (c*d) (coeff_ne hu hv) h)
  unfold form
  congr 1

def lin (x y : S3) := form x.val y.val (Detect.unitIn x).prop (Detect.unitIn y).prop

def mul : C(S3 × S3,Cone hopf) :=
  ⟨fun z => lin z.1 z.2,by
    apply coord_cont (a := fun z : S3 × S3 => coeff z.1.val z.2.val)
      (b := fun z => last z.1.val z.2.val)
      (h := fun z => coeff_ne (Detect.unitIn z.1).prop (Detect.unitIn z.2).prop)
    · apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
      apply continuous_pi
      intro i
      fin_cases i <;> simp <;> fun_prop
    · unfold last
      fun_prop⟩

end Chiral.Pinch.Hopf.Binary
