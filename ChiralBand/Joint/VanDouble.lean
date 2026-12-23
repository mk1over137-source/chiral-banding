-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.ShellMono

@[expose] public section

/-! The normalized square and conjugation on the outer three-sphere. -/
noncomputable section
namespace FreePlug.Van
open LensTower
open scoped ComplexConjugate unitInterval

theorem pair_ne (x : S3) : ((co x 0)^2,conj (co x 1)) ≠ (0 : ℂ × ℂ) := by
  intro e
  have k : co x 0 = 0 := by simpa using (congrArg Prod.fst e : (co x 0)^2 = 0)
  have l : co x 1 = 0 := by simpa using (congrArg Prod.snd e : conj (co x 1) = 0)
  have h := sextic_co x
  simp [sextic,k,l] at h

def rawDouble : C(S3,A2.P) :=
  ⟨fun x => ⟨!₂[(co x 0)^2,conj (co x 1)],fun e => pair_ne x
    (Prod.ext (congrArg (fun v : V => v 0) e) (congrArg (fun v : V => v 1) e))⟩,by
    apply Continuous.subtype_mk
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun x : S3 => co x 0 ^ 2)
      fun_prop
    · change Continuous (fun x : S3 => conj (co x 1))
      fun_prop⟩

def doubleMap : C(S3,S3) := Detect.back.comp rawDouble

end FreePlug.Van
