-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.BordismCapDefs
public import ChiralBand.Joint.BordismDual

@[expose] public section

/-! Evaluation of cycles in degree two and linearity of the singular
Alexander–Whitney operation. -/
noncomputable section
namespace Chiral

namespace AW
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Simplicial
open CapHomology CapHomology.Mesh.Universal

variable {Y : TopCat.{0}}

theorem cap4_add (a b : (chains Y).X 2 ⟶ Q) : cap4 (a+b) = cap4 a + cap4 b := by
  apply gen_ext
  intro z
  rw [gen_cap4,Preadditive.comp_add,gen_cap4,gen_cap4,Preadditive.add_comp,
    Preadditive.comp_add]

theorem cap4_smul (r : ℚ) (a : (chains Y).X 2 ⟶ Q) : cap4 (r • a) = r • cap4 a := by
  apply gen_ext
  intro z
  rw [gen_cap4,Linear.comp_smul,gen_cap4,Linear.smul_comp,Linear.comp_smul]

end AW

namespace Relative
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology

variable {B : Type} [TopologicalSpace B]

/-- A fixed extension of the cycle-class map. Its values on cycles are canonical. -/
def classExt (B : Type) [TopologicalSpace B] : (chains (TopCat.of B)).X 2 ⟶ H2 B :=
  ModuleCat.ofHom ((chains (TopCat.of B)).iCycles 2).hom.leftInverse ≫
    (chains (TopCat.of B)).homologyπ 2

theorem classExt_spec :
    (chains (TopCat.of B)).iCycles 2 ≫ classExt B = (chains (TopCat.of B)).homologyπ 2 := by
  let j := (chains (TopCat.of B)).iCycles 2
  have hj : LinearMap.ker j.hom = ⊥ :=
    LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective j).mp inferInstance)
  have eq : j ≫ ModuleCat.ofHom j.hom.leftInverse = 𝟙 _ :=
    ModuleCat.hom_ext (LinearMap.leftInverse_comp_of_inj hj)
  erw [classExt,← Category.assoc,eq,Category.id_comp]

theorem classExt_cycle (x : Q ⟶ (chains (TopCat.of B)).X 2)
    (hx : x ≫ (chains (TopCat.of B)).d 2 1 = 0) :
    x ≫ classExt B = (chains (TopCat.of B)).liftCycles x 1 (ChainComplex.next_nat_succ 1)
    hx ≫ (chains (TopCat.of B)).homologyπ 2 := by
  rw [← classExt_spec,← Category.assoc,liftCycles_i]

theorem classExt_kills : (chains (TopCat.of B)).d 3 2 ≫ classExt B = 0 := by
  rw [← toCycles_i,Category.assoc,classExt_spec,toCycles_comp_homologyπ]

theorem classExt_eq (x y : Q ⟶ (chains (TopCat.of B)).X 2)
    (w : Q ⟶ (chains (TopCat.of B)).X 3)
    (hw : w ≫ (chains (TopCat.of B)).d 3 2 = x - y) :
    x ≫ classExt B = y ≫ classExt B := by
  rw [← sub_eq_zero,← Preadditive.sub_comp,← hw,Category.assoc,classExt_kills,Limits.comp_zero]

theorem Rep.add {a b : (chains (TopCat.of B)).X 2 ⟶ Q} {φ ψ : Module.Dual ℚ (H2 B)}
    (ha : Rep a φ) (hb : Rep b ψ) : Rep (a+b) (φ+ψ) := by
  intro z
  exact congrArg₂ (· + ·) (ha z) (hb z)

theorem Rep.smul (r : ℚ) {a : (chains (TopCat.of B)).X 2 ⟶ Q}
    {φ : Module.Dual ℚ (H2 B)} (ha : Rep a φ) : Rep (r • a) (r • φ) := by
  intro z
  exact congrArg (fun v : ℚ => r • v) (ha z)

end Relative
end Chiral
