-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PrincipalBoundary

@[expose] public section

/-! The boundary permutations and the compatible plug permutations are
injective homomorphisms, even though their definition uses a choice of lifts. -/
noncomputable section
namespace Chiral.Cap.Principal
open Topology LensTower LensTower.Cyclic FreePlug GlueCover DoubleCyl
variable (R : SmoothData) {b : R.surgery.trace.W}
  (χ : FundamentalGroup R.surgery.trace.W b →* Deck) (hs : Function.Surjective χ)

theorem lensUnique (i : Fin 2) (c d : LensTower.C)
    (h : ∀ z : L3, ends R χ hs i (c • z) = ends R χ hs i (d • z)) : c = d := by
  let z := Classical.arbitrary L3
  have hc : lens (c • z) = lens z := lensCover.map_smul c
  have hd : lens (d • z) = lens z := lensCover.map_smul d
  exact IsCancelSMul.right_cancel c d z
    (((edge R χ hs i).fiber (lens z) (ends R χ hs i (d • z))
      ((congrArg (bottom R.surgery.trace i) hd.symm).trans ((edge R χ hs i).comm _))).unique
       ⟨hc,h z⟩ ⟨hd,rfl⟩)

def seamHom (i : Fin 2) : Deck →* LensTower.C where
  toFun k := (lensChoice R χ hs i k).choose
  map_one' := by
    apply lensUnique R χ hs i
    intro z
    rw [(lensChoice R χ hs i 1).choose_spec,one_smul,shift_one]
  map_mul' k m := by
    apply lensUnique R χ hs i
    intro z
    rw [mul_smul,(lensChoice R χ hs i (k*m)).choose_spec,
      (lensChoice R χ hs i k).choose_spec,(lensChoice R χ hs i m).choose_spec,shift_mul]

theorem end_shift (i : Fin 2) (k : Deck) (z : L3) :
    ends R χ hs i (seamHom R χ hs i k • z) = shift R χ k (ends R χ hs i z) :=
  (lensChoice R χ hs i k).choose_spec z

theorem seam_inj (i : Fin 2) : Function.Injective (seamHom R χ hs i) := by
  intro k m h
  let z := Classical.arbitrary L3
  apply shift_cancel R χ (ends R χ hs i z)
  rw [← end_shift,← end_shift,h]

def plugHom (i : Fin 2) : Deck →* H where
  toFun k := (plugChoice (seamHom R χ hs i k)).choose
  map_one' := by
    let z := Classical.arbitrary L3
    apply IsCancelSMul.right_cancel _ _ (rim z)
    rw [← (plugChoice _).choose_spec,map_one,one_smul,one_smul]
  map_mul' k m := by
    let z := Classical.arbitrary L3
    apply IsCancelSMul.right_cancel _ _ (rim z)
    rw [mul_smul,← (plugChoice _).choose_spec,← (plugChoice _).choose_spec,
      ← (plugChoice _).choose_spec,map_mul,mul_smul]

theorem rim_shift (i : Fin 2) (k : Deck) (z : L3) :
    rim (seamHom R χ hs i k • z) = plugHom R χ hs i k • rim z :=
  (plugChoice _).choose_spec z

theorem plug_inj (i : Fin 2) : Function.Injective (plugHom R χ hs i) := by
  intro k m h
  let z := Classical.arbitrary L3
  apply seam_inj R χ hs i
  apply IsCancelSMul.right_cancel _ _ z
  apply rim_inj
  rw [rim_shift,rim_shift,h]

end Chiral.Cap.Principal
