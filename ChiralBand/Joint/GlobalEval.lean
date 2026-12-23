-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.NaturalH4

@[expose] public section

/-! A linear evaluator for passing finite chain identities to fourth
homology. Its values are used only on cycles and boundaries.
Adapted from the degree-two construction in BordismCapLinear. -/
noncomputable section
namespace Chiral.Attach
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology Relative
variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]

def extend4 (B : Type) [TopologicalSpace B] : (chains (TopCat.of B)).X 4 ⟶ H4 B :=
  ModuleCat.ofHom ((chains (TopCat.of B)).iCycles 4).hom.leftInverse ≫
    (chains (TopCat.of B)).homologyπ 4

theorem extend4_spec :
    (chains (TopCat.of B)).iCycles 4 ≫ extend4 B = (chains (TopCat.of B)).homologyπ 4 := by
  let j := (chains (TopCat.of B)).iCycles 4
  have hj : LinearMap.ker j.hom = ⊥ :=
    LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective j).mp inferInstance)
  have eq : j ≫ ModuleCat.ofHom j.hom.leftInverse = 𝟙 _ :=
    ModuleCat.hom_ext (LinearMap.leftInverse_comp_of_inj hj)
  erw [extend4,← Category.assoc,eq,Category.id_comp]

theorem extend4_cycle (x : Q ⟶ (chains (TopCat.of B)).X 4)
    (hx : x ≫ (chains (TopCat.of B)).d 4 3 = 0) :
    x ≫ extend4 B = (chains (TopCat.of B)).liftCycles x 3 (ChainComplex.next_nat_succ 3)
    hx ≫ (chains (TopCat.of B)).homologyπ 4 := by
  rw [← extend4_spec,← Category.assoc,liftCycles_i]

theorem eval_push (f : C(A,B)) (t : Q ⟶ (chains (TopCat.of A)).X 4)
    (ht : t ≫ (chains (TopCat.of A)).d 4 3 = 0) :
    extend4 B ((inc f).f 4 (t (1 : ℚ))) = push4 f (class4 t ht) := by
  rw [push4_class4]
  exact ConcreteCategory.congr_hom (extend4_cycle _ (push_cycle t ht f)) (1 : ℚ)

end Chiral.Attach
