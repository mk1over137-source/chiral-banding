-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.BordismCapPrimitive

@[expose] public section

/-! On a four-cycle, evaluating the cap product with a coboundary gives
a boundary. The primitive is given by the one-cochain cap product. -/

noncomputable section
namespace Chiral.AW
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Simplicial
open CapHomology CapHomology.Mesh.Universal

variable {Y : TopCat.{0}}

theorem primitive_homotopy (b : (chains Y).X 1 ⟶ Q) :
    cap4 ((chains Y).d 2 1 ≫ b) =
      (chains Y).d 4 3 ≫ primitive3 b + primitive4 b ≫ (chains Y).d 3 2 := by
  apply gen_ext
  intro z
  rw [gen_cap4,Category.assoc,← Category.assoc,gen_d2,Preadditive.comp_add,
    ← Category.assoc (gen z),gen_d4,← Category.assoc (gen z),gen_primitive4,
    Category.assoc,Category.assoc,gen_d3]
  simp only [Preadditive.add_comp,Preadditive.sub_comp,Preadditive.comp_add,
    Preadditive.comp_sub,primitive3_face]
  let term (i : Fin 3) (j : Fin 4) :=
    gen ((simplices Y).δ i (front4 z)) ≫ b ≫ gen ((simplices Y).δ j (tail4 z))
  change term 0 0 - term 1 0 + term 2 0 =
    (term 0 0 - term 1 0 + term 2 1 - term 2 2 + term 2 3) +
    (term 2 0 - term 2 1 + term 2 2 - term 2 3)
  abel

theorem cap4_exact (z : Q ⟶ (chains Y).X 4) (hz : z ≫ (chains Y).d 4 3 = 0)
    (b : (chains Y).X 1 ⟶ Q) :
    ∃ w : Q ⟶ (chains Y).X 3, z ≫ cap4 ((chains Y).d 2 1 ≫ b) =
      w ≫ (chains Y).d 3 2 := by
  refine ⟨z ≫ primitive4 b,?_⟩
  rw [primitive_homotopy,Preadditive.comp_add,← Category.assoc,hz,Limits.zero_comp,
    zero_add,Category.assoc]

end Chiral.AW
