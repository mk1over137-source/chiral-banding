-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.BordismCapLinear
public import ChiralBand.Joint.BordismCapExact

@[expose] public section

/-! The linear map from cohomology in degree two to homology in degree two
given by cap product with a specified four-cycle. -/
noncomputable section
namespace Chiral.Relative
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology AW

variable {B : Type} [TopologicalSpace B] (t : Q ⟶ (chains (TopCat.of B)).X 4)
    (ht : t ≫ (chains (TopCat.of B)).d 4 3 = 0)

include ht in
theorem cap_representatives {a b : (chains (TopCat.of B)).X 2 ⟶ Q}
    {φ : Module.Dual ℚ (H2 B)} (ha : Rep a φ) (hb : Rep b φ) :
    (t ≫ cap4 a) ≫ classExt B = (t ≫ cap4 b) ≫ classExt B := by
  obtain ⟨v,hv⟩ := ha.coboundary hb
  obtain ⟨w,hw⟩ := cap4_exact t ht v
  apply classExt_eq _ _ w
  rw [← hw,hv,cap4_sub,Preadditive.comp_sub]

def capMap (ht : t ≫ (chains (TopCat.of B)).d 4 3 = 0) :
    Module.Dual ℚ (H2 B) →ₗ[ℚ] H2 B where
  toFun φ := ((t ≫ cap4 (cochain φ)) ≫ classExt B).hom (1 : ℚ)
  map_add' φ ψ := by
    rw [cap_representatives t ht (cochain_rep (φ+ψ))
      ((cochain_rep φ).add (cochain_rep ψ)),cap4_add,Preadditive.comp_add,
      Preadditive.add_comp]
    rfl
  map_smul' r φ := by
    rw [cap_representatives t ht (cochain_rep (r • φ)) ((cochain_rep φ).smul r),
      cap4_smul,Linear.comp_smul,Linear.smul_comp]
    rfl

theorem capMap_rep {a : (chains (TopCat.of B)).X 2 ⟶ Q} {φ : Module.Dual ℚ (H2 B)}
    (ha : Rep a φ) (hz : (t ≫ cap4 a) ≫ (chains (TopCat.of B)).d 2 1 = 0) :
    capMap t ht φ = ((chains (TopCat.of B)).liftCycles (t ≫ cap4 a) 1
      (ChainComplex.next_nat_succ 1) hz ≫ (chains (TopCat.of B)).homologyπ 2) (1 : ℚ) := by
  change ((t ≫ cap4 (cochain φ)) ≫ classExt B).hom (1 : ℚ) = _
  rw [cap_representatives t ht (cochain_rep φ) ha,classExt_cycle _ hz]

end Chiral.Relative
