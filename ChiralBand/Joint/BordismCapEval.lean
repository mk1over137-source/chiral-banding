-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.BordismCapMap
public import ChiralBand.Joint.BordismCap

@[expose] public section

/-! Cochain tests for the absolute cap map. -/
noncomputable section
namespace Chiral.Relative
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology AW

variable {B : Type} [TopologicalSpace B] (t : Q ⟶ (chains (TopCat.of B)).X 4)
    (ht : t ≫ (chains (TopCat.of B)).d 4 3 = 0)

theorem capMap_eval {a b : (chains (TopCat.of B)).X 2 ⟶ Q}
    {φ ψ : Module.Dual ℚ (H2 B)} (ha : Rep a φ) (hb : Rep b ψ) :
    ψ (capMap t ht φ) = ((t ≫ cap4 a) ≫ b) (1 : ℚ) := by
  have hz := cap4_closed t ht a ha.closed
  let z := (chains (TopCat.of B)).liftCycles (t ≫ cap4 a) 1 (ChainComplex.next_nat_succ 1) hz
  have he : z ≫ (chains (TopCat.of B)).iCycles 2 = t ≫ cap4 a := by
    unfold z
    rw [liftCycles_i]
  rw [capMap_rep t ht ha hz]
  exact (hb (z (1 : ℚ))).symm.trans (congrArg b.hom (ConcreteCategory.congr_hom he (1 : ℚ)))

theorem capMap_congr (s : Q ⟶ (chains (TopCat.of B)).X 4)
    (hs : s ≫ (chains (TopCat.of B)).d 4 3 = 0)
    (w : Q ⟶ (chains (TopCat.of B)).X 5)
    (hw : w ≫ (chains (TopCat.of B)).d 5 4 = t - s) : capMap t ht = capMap s hs := by
  apply LinearMap.ext
  intro φ
  have h := cochain_rep φ
  have he : (t ≫ cap4 (cochain φ)) ≫ classExt B = (s ≫ cap4 (cochain φ)) ≫ classExt B := by
    apply classExt_eq _ _ (w ≫ cap5 (cochain φ))
    rw [Category.assoc,cap_boundary _ h.closed,← Category.assoc,hw,Preadditive.sub_comp]
  exact ConcreteCategory.congr_hom he (1 : ℚ)

end Chiral.Relative
