-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.BordismCapClass
public import ChiralBand.Joint.BordismSequence

@[expose] public section

/-! The rational degree-two pairing is linear in the four-cycle (`capMap_add_cycle`,
`capMap_smul_cycle`). Its naturality under continuous maps is in NaturalH4.lean. -/
noncomputable section
namespace Chiral.Relative
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology AW

variable {B Y : Type} [TopologicalSpace B] [TopologicalSpace Y]
    (t : Q ⟶ (chains (TopCat.of B)).X 4) (ht : t ≫ (chains (TopCat.of B)).d 4 3 = 0)
    (s : Q ⟶ (chains (TopCat.of B)).X 4) (hs : s ≫ (chains (TopCat.of B)).d 4 3 = 0)

include ht hs in
theorem add_cycle : (t + s) ≫ (chains (TopCat.of B)).d 4 3 = 0 := by
  rw [Preadditive.add_comp,ht,hs,add_zero]

include ht in
theorem smul_cycle (r : ℚ) : (r • t) ≫ (chains (TopCat.of B)).d 4 3 = 0 := by
  rw [Linear.smul_comp,ht,smul_zero]

theorem capMap_add_cycle :
    capMap (t+s) (add_cycle t ht s hs) = capMap t ht + capMap s hs := by
  apply LinearMap.ext
  intro φ
  change (((t+s) ≫ cap4 (cochain φ)) ≫ classExt B).hom (1 : ℚ) = _
  rw [Preadditive.add_comp,Preadditive.add_comp]
  rfl

theorem capMap_smul_cycle (r : ℚ) :
    capMap (r • t) (smul_cycle t ht r) = r • capMap t ht := by
  apply LinearMap.ext
  intro φ
  change (((r • t) ≫ cap4 (cochain φ)) ≫ classExt B).hom (1 : ℚ) = _
  rw [Linear.smul_comp,Linear.smul_comp]
  rfl

end Chiral.Relative
