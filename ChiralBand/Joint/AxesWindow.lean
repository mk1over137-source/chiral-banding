-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.AxesRank

@[expose] public section

noncomputable section
namespace Chiral.Axes
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology
open FreePlug FreePlug.A2 Pinch

open Proj
abbrev O := ↥(Proj.left false ∩ Proj.left true)
abbrev P := ↥Proj.line
variable (X : Type) [TopologicalSpace X]
def win (b : Bool) : Set (X × P) := Prod.snd ⁻¹' Proj.left b

omit [TopologicalSpace X] in
theorem cover : win X false ∪ win X true = Set.univ := by
  rw [win,win,← Set.preimage_union,windows,Set.preimage_univ]

def chartX (b : Bool) : ↥(win X b) ≃ₜ X × ↥(Proj.left b) where
  toFun x := (x.val.1,⟨x.val.2,x.prop⟩)
  invFun x := ⟨(x.1,x.2.val),x.2.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def interX : ↥(win X false ∩ win X true) ≃ₜ X × O where
  toFun x := (x.val.1,⟨x.val.2,x.prop⟩)
  invFun x := ⟨(x.1,x.2.val),x.2.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def shrink (b : Bool) : ContinuousMap.HomotopyEquiv ↥(win X b) X :=
  ((chartX X b).trans ((Homeomorph.refl X).prodCongr (affine b).symm)).toHomotopyEquiv.trans
    (((ContinuousMap.HomotopyEquiv.refl X).prodCongr (ContractibleSpace.hequiv_unit ℂ).some).trans
      (Homeomorph.prodUnique X Unit).toHomotopyEquiv)

theorem dimO : Module.finrank ℚ ((chains (TopCat.of O)).homology 1) = 1 := by
  rw [← pair_rank (left_open false) (left_open true) windows
    (left_vanishing false) (left_vanishing true)]
  exact line_rank

def mark : O := overlap ⟨1,one_ne_zero⟩

end Chiral.Axes
