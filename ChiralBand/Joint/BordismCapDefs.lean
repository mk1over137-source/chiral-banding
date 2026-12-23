-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.BordismCapFaces

@[expose] public section

/-! Rational singular cap products of degree-two cochains on four-
and five-chains. Each summand evaluates on the front triangle and retains
the back face with that scalar. -/

noncomputable section
namespace Chiral.AW
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Simplicial
open CapHomology CapHomology.Mesh.Universal

variable {B Y : TopCat.{0}}

def cap4 (a : (chains Y).X 2 ⟶ Q) : (chains Y).X 4 ⟶ (chains Y).X 2 :=
  Sigma.desc (fun z : simplices Y _⦋4⦌ => gen (front4 z) ≫ a ≫ gen (back4 z))

def cap5 (a : (chains Y).X 2 ⟶ Q) : (chains Y).X 5 ⟶ (chains Y).X 3 :=
  Sigma.desc (fun z : simplices Y _⦋5⦌ => gen (front5 z) ≫ a ≫ gen (back5 z))

theorem gen_cap4 (a : (chains Y).X 2 ⟶ Q) (z : simplices Y _⦋4⦌) :
    gen z ≫ cap4 a = gen (front4 z) ≫ a ≫ gen (back4 z) :=
  Sigma.ι_comp_desc (f := fun _ : simplices Y _⦋4⦌ => Q) _ z

theorem gen_cap5 (a : (chains Y).X 2 ⟶ Q) (z : simplices Y _⦋5⦌) :
    gen z ≫ cap5 a = gen (front5 z) ≫ a ≫ gen (back5 z) :=
  Sigma.ι_comp_desc (f := fun _ : simplices Y _⦋5⦌ => Q) _ z

theorem cap4_natural (i : B ⟶ Y) (a : (chains Y).X 2 ⟶ Q) :
    (singular.map i).f 4 ≫ cap4 a =
      cap4 ((singular.map i).f 2 ≫ a) ≫ (singular.map i).f 2 := by
  apply gen_ext
  intro z
  rw [← Category.assoc,gen_map,← Category.assoc (gen z),gen_cap4,gen_cap4,Category.assoc,
    Category.assoc,Category.assoc,gen_map,← Category.assoc (gen (front4 z)),gen_map]
  simp only [post,front4,back4,SSet.δ_naturality_apply]

end Chiral.AW
