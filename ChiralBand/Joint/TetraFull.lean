-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.TetraChain
public import ChiralBand.Joint.ModMeshHomotopy

@[expose] public section

/-! Extend the subdivision homotopy by filling the degree-three
defect on the universal simplex. -/
noncomputable section
namespace ModHom.Mesh.Tetra
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Simplicial

open Universal

def defect : Defect 3 where
  pos := by decide
  op X := cubes X - 𝟙 _ - (chains X).d 3 2 ≫ subdiv.face.fill X
  natural {X Y} f := by
    rw [Preadditive.sub_comp, Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.comp_sub,
      Category.id_comp, Category.comp_id, natural, Category.assoc, subdiv.face.fill_nat,
      ← Category.assoc, ← HomologicalComplex.Hom.comm, Category.assoc]
  cycle X := by
    change (cubes X - 𝟙 _ - (chains X).d 3 2 ≫ subdiv.face.fill X) ≫ (chains X).d 3 2 = 0
    rw [Preadditive.sub_comp, Preadditive.sub_comp, Category.id_comp, boundary,
      Category.assoc, subdiv.face_eq, Preadditive.comp_sub, Preadditive.comp_sub, Category.comp_id,
      ← Category.assoc (chains X |>.d 3 2), d_comp_d, Limits.zero_comp, sub_zero, sub_self]

def raise (X : TopCat.{0}) (i j : ℕ) (h : (ComplexShape.down ℕ).Rel j i) :
    (chains X).X i ⟶ (chains X).X j := by
  change i + 1 = j at h
  subst j
  match i with
  | 0 => exact 0
  | 1 => exact subdiv.edge.fill X
  | 2 => exact subdiv.face.fill X
  | 3 => exact defect.fill X
  | _ + 4 => exact 0

lemma raise_nat {Y Z : TopCat.{0}} (f : Y ⟶ Z) (i j : ℕ) (h : (ComplexShape.down ℕ).Rel j i) :
    raise Y i j h ≫ (singular.map f).f j = (singular.map f).f i ≫ raise Z i j h := by
  change i + 1 = j at h
  subst j
  match i with
  | 0 => simp [raise,_root_.id]
  | 1 => exact subdiv.edge.fill_nat f
  | 2 => exact subdiv.face.fill_nat f
  | 3 => exact defect.fill_nat f
  | _ + 4 => simp [raise,_root_.id]

def full (X : TopCat.{0}) : chains X ⟶ chains X :=
  𝟙 _ + Homotopy.nullHomotopicMap' (raise X)

def homotopy (X : TopCat.{0}) : Homotopy (full X) (𝟙 _) :=
  ((Homotopy.refl (𝟙 (chains X))).add (Homotopy.nullHomotopy' (raise X))).trans
    (Homotopy.ofEq (add_zero _))

lemma full_three (X : TopCat.{0}) : (full X).f 3 = cubes X := by
  rw [full, add_f_apply, id_f, Homotopy.nullHomotopicMap'_f
    (k₂ := 4) (k₀ := 2) rfl rfl]
  change 𝟙 _ + ((chains X).d 3 2 ≫ subdiv.face.fill X + defect.fill X ≫ (chains X).d 4 3) = cubes X
  have h : defect.fill X ≫ (chains X).d 4 3 =
      cubes X - 𝟙 _ - (chains X).d 3 2 ≫ subdiv.face.fill X := defect.fill_boundary X
  rw [h]
  abel

def step (X : Type) [MetricSpace X] : Step X 3 where
  f := full (TopCat.of X)
  homotopy := homotopy _
  c := 3/4
  nonneg := by norm_num
  lt := by norm_num
  step z := by rw [full_three]; exact mesh X z

end ModHom.Mesh.Tetra
