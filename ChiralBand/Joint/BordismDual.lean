-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.BordismCochain

@[expose] public section

/-! Rational two-cocycles modulo coboundaries detect precisely the functionals
on absolute second homology. These facts concern the singular chain complex
itself and use no manifold hypotheses. -/
noncomputable section
namespace Chiral.Relative
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology

theorem rationalInjective : Injective Q where
  factors := by
    intro X Y g f hf
    have hi : LinearMap.ker f.hom = ⊥ :=
      LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective f).mp hf)
    refine ⟨ModuleCat.ofHom f.hom.leftInverse ≫ g,?_⟩
    rw [← Category.assoc]
    have eq : f ≫ ModuleCat.ofHom f.hom.leftInverse = 𝟙 _ :=
      ModuleCat.hom_ext (LinearMap.leftInverse_comp_of_inj hi)
    rw [eq,Category.id_comp]

variable {Y : Type} [TopologicalSpace Y] {a b : (chains (TopCat.of Y)).X 2 ⟶ Q}
    {φ : Module.Dual ℚ (H2 Y)}

theorem Rep.coboundary (ha : Rep a φ) (hb : Rep b φ) :
    ∃ v : (chains (TopCat.of Y)).X 1 ⟶ Q, (chains (TopCat.of Y)).d 2 1 ≫ v = a - b := by
  let K := chains (TopCat.of Y)
  have h : K.iCycles 2 ≫ (a-b) = 0 := by
    rw [Preadditive.comp_sub,ha.equation,hb.equation,sub_self]
  have ex : (ShortComplex.mk _ _ (K.iCycles_d 2 1)).Exact :=
    ShortComplex.exact_of_f_is_kernel _ (K.cyclesIsKernel 2 1 (ChainComplex.next_nat_succ 1))
  have := rationalInjective
  exact ⟨_,ex.comp_descToInjective (a-b) h⟩

theorem Rep.iff_coboundary (ha : Rep a φ) :
    Rep b φ ↔ ∃ v : (chains (TopCat.of Y)).X 1 ⟶ Q,
      (chains (TopCat.of Y)).d 2 1 ≫ v = a - b := by
  refine ⟨ha.coboundary,?_⟩
  rintro ⟨v,hv⟩
  have he : (chains (TopCat.of Y)).iCycles 2 ≫ a = (chains (TopCat.of Y)).iCycles 2 ≫ b := by
    rw [← sub_eq_zero,← Preadditive.comp_sub,← hv,← Category.assoc,iCycles_d,Limits.zero_comp]
  exact fun z => (ConcreteCategory.congr_hom he.symm z).trans (ha z)

end Chiral.Relative
