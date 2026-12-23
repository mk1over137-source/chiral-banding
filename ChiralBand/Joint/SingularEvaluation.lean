-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import Mathlib

@[expose] public section

/-!
# Evaluation of simplicial two-cocycles on actual chains

A pairing with the alternating third differential vanishes by testing
on the coproduct summands. The result applies in particular to the
simplicial set of singular simplices of a topological space.
-/
noncomputable section
namespace SingularTest
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Simplicial

abbrev F := ModuleCat.of (ZMod 3) (ZMod 3)
variable (X : SSet.{0})

def tri (a : X _⦋2⦌) : (X.chainComplex F).X 2 :=
  (X.ιChainComplex (R := F) a).hom (1 : ZMod 3)

def pairing (f : (X _⦋2⦌) → ZMod 3) : (X.chainComplex F).X 2 ⟶ F :=
  Sigma.desc (fun a : X _⦋2⦌ => f a • 𝟙 F)

theorem generator (f : (X _⦋2⦌) → ZMod 3) (a : X _⦋2⦌) :
    X.ιChainComplex a ≫ pairing X f = f a • 𝟙 F :=
  Sigma.ι_comp_desc (f := fun _ : X _⦋2⦌ => F) _ a

theorem pairing_tri (f : (X _⦋2⦌) → ZMod 3) (a : X _⦋2⦌) :
    (pairing X f).hom (tri X a) = f a := by
  have h := congrArg (fun u : F ⟶ F => u.hom (1 : ZMod 3)) (generator X f a)
  change (pairing X f).hom (tri X a) = f a * 1 at h
  exact h.trans (mul_one _)

theorem kills (f : (X _⦋2⦌) → ZMod 3) (hf : ∀ σ : X _⦋3⦌,
    f (X.δ 0 σ) - f (X.δ 1 σ) + f (X.δ 2 σ) - f (X.δ 3 σ) = 0) :
    (X.chainComplex F).d 3 2 ≫ pairing X f = 0 := by
  apply SSet.chainComplex_hom_ext (X := X) (R := F)
  intro σ
  erw [← Category.assoc,SSet.ιChainComplex_d,Preadditive.sum_comp,Limits.comp_zero]
  simp only [Preadditive.zsmul_comp,generator]
  norm_num [Fin.sum_univ_succ]
  have h := congrArg (fun a : ZMod 3 => a • 𝟙 F) (hf σ)
  simp only [neg_smul,add_smul,zero_smul,sub_eq_add_neg,add_assoc] at h
  exact h

theorem evaluate (f : (X _⦋2⦌) → ZMod 3) (hf : ∀ σ : X _⦋3⦌,
    f (X.δ 0 σ) - f (X.δ 1 σ) + f (X.δ 2 σ) - f (X.δ 3 σ) = 0)
    (a b : X _⦋2⦌) (h : tri X a - tri X b ∈ LinearMap.range ((X.chainComplex F).d 3 2).hom) :
    f a = f b := by
  obtain ⟨c,hc⟩ := h
  have h0 := congrArg (fun u : (X.chainComplex F).X 3 ⟶ F => u.hom c) (kills X f hf)
  change (pairing X f).hom (((X.chainComplex F).d 3 2).hom c) = 0 at h0
  rw [hc,map_sub,pairing_tri,pairing_tri] at h0
  exact sub_eq_zero.mp h0

end SingularTest
