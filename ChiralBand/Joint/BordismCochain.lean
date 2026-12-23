-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.BordismRelative

@[expose] public section

/-!
# Degree-two cochain representatives

Each rational functional on absolute second homology admits a cocycle representative.
Restriction of a representative gives a representative of the dual homology map.
We use a linear retraction of the inclusion of cycles only to choose representatives.
-/
noncomputable section
namespace Chiral.Relative
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology

variable {B Y : Type} [TopologicalSpace B] [TopologicalSpace Y]

def Rep (a : (chains (TopCat.of Y)).X 2 ⟶ Q) (φ : Module.Dual ℚ (H2 Y)) : Prop :=
  ∀ z : (chains (TopCat.of Y)).cycles 2, a ((chains (TopCat.of Y)).iCycles 2 z) =
    φ ((chains (TopCat.of Y)).homologyπ 2 z)

variable {a : (chains (TopCat.of Y)).X 2 ⟶ Q} {φ : Module.Dual ℚ (H2 Y)}

theorem Rep.equation (h : Rep a φ) :
    (chains (TopCat.of Y)).iCycles 2 ≫ a =
    (chains (TopCat.of Y)).homologyπ 2 ≫ ModuleCat.ofHom φ := by
  apply ModuleCat.hom_ext
  exact LinearMap.ext h

theorem Rep.closed (h : Rep a φ) : (chains (TopCat.of Y)).d 3 2 ≫ a = 0 := by
  erw [← toCycles_i,Category.assoc,h.equation,← Category.assoc,toCycles_comp_homologyπ,
    Limits.zero_comp]

theorem Rep.pull (h : Rep a φ) (i : C(B,Y)) :
    Rep ((inc i).f 2 ≫ a) ((homologyMap (inc i) 2).hom.dualMap φ) := by
  intro z
  have he : (chains (TopCat.of B)).iCycles 2 ≫ (inc i).f 2 ≫ a =
      (chains (TopCat.of B)).homologyπ 2 ≫ homologyMap (inc i) 2 ≫ ModuleCat.ofHom φ := by
    erw [← Category.assoc,← cyclesMap_i,Category.assoc,h.equation,← Category.assoc,
      ← homologyπ_naturality,Category.assoc]
  exact ConcreteCategory.congr_hom he z

def cochain (φ : Module.Dual ℚ (H2 Y)) : (chains (TopCat.of Y)).X 2 ⟶ Q :=
  ModuleCat.ofHom ((chains (TopCat.of Y)).iCycles 2).hom.leftInverse ≫
    (chains (TopCat.of Y)).homologyπ 2 ≫ ModuleCat.ofHom φ

theorem cochain_rep (φ : Module.Dual ℚ (H2 Y)) : Rep (cochain φ) φ := by
  let j := (chains (TopCat.of Y)).iCycles 2
  have hj : LinearMap.ker j.hom = ⊥ :=
    LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective j).mp inferInstance)
  intro z
  change φ ((chains (TopCat.of Y)).homologyπ 2 (j.hom.leftInverse (j.hom z))) = _
  rw [LinearMap.leftInverse_apply_of_inj hj]

theorem exists_rep (φ : Module.Dual ℚ (H2 Y)) : ∃ a, Rep a φ :=
  ⟨_,cochain_rep φ⟩

end Chiral.Relative
