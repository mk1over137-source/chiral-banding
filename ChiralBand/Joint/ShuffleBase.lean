-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.GlobalSquare

@[expose] public section

/-! Singular simplices of a product and their ordered restrictions. -/
noncomputable section
namespace Chiral.Shuffle
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Simplicial
open CapHomology CapHomology.Mesh.Universal AW Relative LocalForm
variable {X : Type} [TopologicalSpace X]

abbrev S (X : Type) [TopologicalSpace X] (n : ℕ) := simplices (TopCat.of X) _⦋n⦌
abbrev K (X : Type) [TopologicalSpace X] := chains (TopCat.of X)

variable {m n k : ℕ}

def join (x y : S X n) : S (X × X) n :=
  ((TopCat.of (X × X)).toSSetObjEquiv _).symm
    (((TopCat.of X).toSSetObjEquiv _ x).prodMk ((TopCat.of X).toSSetObjEquiv _ y))

theorem join_fst (x y : S X n) :
    post (TopCat.ofHom (ContinuousMap.fst : C(X × X,X))) (join x y) = x := rfl

theorem join_snd (x y : S X n) :
    post (TopCat.ofHom (ContinuousMap.snd : C(X × X,X))) (join x y) = y := rfl

def face (i : Fin (n + 2)) (x : S X (n+1)) : S X n := (simplices (TopCat.of X)).δ i x

def pre (f : ⦋m⦌ ⟶ ⦋n⦌) (x : S X n) : S X m :=
  (simplices (TopCat.of X)).map f.op x

theorem pre_pre (f : ⦋m⦌ ⟶ ⦋n⦌) (g : ⦋k⦌ ⟶ ⦋m⦌) (x : S X n) :
    pre g (pre f x) = pre (g ≫ f) x := by
  unfold pre
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp,← op_comp]

theorem pre_id (x : S X n) : pre (𝟙 ⦋n⦌) x = x := by
  simp [pre]

theorem pre_face (f : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (n+2)) (x : S X (n+1)) :
    pre f (face i x) = pre (f ≫ SimplexCategory.δ i) x :=
  pre_pre (SimplexCategory.δ i) f x

theorem face_pre (f : ⦋m+1⦌ ⟶ ⦋n⦌) (i : Fin (m+2)) (x : S X n) :
    face i (pre f x) = pre (SimplexCategory.δ i ≫ f) x :=
  pre_pre f (SimplexCategory.δ i) x

end Chiral.Shuffle
