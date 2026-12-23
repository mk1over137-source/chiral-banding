-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.ShuffleFaces

@[expose] public section

/-! Extend the shuffle in each variable and use the boundary formula
to turn a pair of two-cycles into an actual four-cycle. -/
noncomputable section
namespace Chiral.Shuffle
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Simplicial
open CapHomology CapHomology.Mesh.Universal AW Relative LocalForm
variable {X : Type} [TopologicalSpace X]

variable {n : ℕ} {B : CapHomology.V}

def extendRow (f : S X n → (Q ⟶ B)) : (K X).X n ⟶ B :=
  Sigma.desc f

theorem gen_row (f : S X n → (Q ⟶ B)) (x : S X n) :
    gen x ≫ extendRow f = f x :=
  Sigma.ι_comp_desc (f := fun _ : S X n => Q) f x

theorem row_boundary (x : S X 2) :
    extendRow (square x) ≫ (K (X × X)).d 4 3 =
      (extendRow (left (face 0 x)) - extendRow (left (face 1 x)) +
        extendRow (left (face 2 x))) + (K X).d 2 1 ≫ extendRow (right x) := by
  apply gen_ext
  intro y
  rw [← Category.assoc,gen_row,square_d,Preadditive.comp_add,Preadditive.comp_add,
    Preadditive.comp_sub,← Category.assoc,gen_d2,Preadditive.add_comp,Preadditive.sub_comp]
  simp only [gen_row,face]

def column (w : Q ⟶ (K X).X 2) : (K X).X 2 ⟶ (K (X × X)).X 4 :=
  extendRow (fun x => w ≫ extendRow (square x))

theorem column_boundary (w : Q ⟶ (K X).X 2) (hw : w ≫ (K X).d 2 1 = 0) :
    column w ≫ (K (X × X)).d 4 3 =
      (K X).d 2 1 ≫ extendRow (fun e => w ≫ extendRow (left e)) := by
  apply gen_ext
  intro x
  rw [column,← Category.assoc,gen_row,Category.assoc,row_boundary,
    Preadditive.comp_add,← Category.assoc w ((K X).d 2 1),hw,Limits.zero_comp,add_zero,
    ← Category.assoc (gen x),gen_d2,Preadditive.add_comp,Preadditive.sub_comp]
  simp only [gen_row,Preadditive.comp_add,Preadditive.comp_sub,face]

theorem cycle (z w : Q ⟶ (K X).X 2) (hz : z ≫ (K X).d 2 1 = 0)
    (hw : w ≫ (K X).d 2 1 = 0) :
    (z ≫ column w) ≫ (K (X × X)).d 4 3 = 0 := by
  rw [Category.assoc,column_boundary w hw,← Category.assoc,hz,Limits.zero_comp]

end Chiral.Shuffle
