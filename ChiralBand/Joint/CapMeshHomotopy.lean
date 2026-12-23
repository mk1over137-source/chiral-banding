-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.CapMeshNatural

@[expose] public section

/-!
# A homotopy from two adjacent degrees of subdivision

We fill the discrepancy on edges first. Subtracting its contribution to
the faces of a triangle gives a second natural discrepancy which is again
a cycle. Filling on the universal triangle is enough. Extending the resulting
degree-raising maps by zero, we take the chain map 1 + dH + Hd. This defines
the higher degrees automatically and retains the specified first two degrees.
-/
noncomputable section
namespace CapHomology.Mesh.Operators
open CategoryTheory CategoryTheory.Limits HomologicalComplex Universal

variable (s : Operators)

def edge : Defect 1 where
  pos := one_ne_zero
  op X := s.one X - 𝟙 _
  natural {X Y} f := by
    rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id, s.nat₁]
  cycle X := by
    change (s.one X - 𝟙 _) ≫ (chains X).d 1 0 = 0
    rw [Preadditive.sub_comp, Category.id_comp, s.d₁, sub_self]

theorem edge_eq (X : TopCat.{0}) :
    s.edge.fill X ≫ (chains X).d 2 1 = s.one X - 𝟙 _ :=
  s.edge.fill_boundary X

theorem edge_nat {X Y : TopCat.{0}} (f : X ⟶ Y) :
    s.edge.fill X ≫ (singular.map f).f 2 = (singular.map f).f 1 ≫ s.edge.fill Y :=
  s.edge.fill_nat f

def face : Defect 2 where
  pos := by decide
  op X := s.two X - 𝟙 _ - (chains X).d 2 1 ≫ s.edge.fill X
  natural {X Y} f := by
    rw [Preadditive.sub_comp, Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.comp_sub,
      Category.id_comp, Category.comp_id, s.nat₂, Category.assoc, s.edge_nat,
      ← Category.assoc, ← HomologicalComplex.Hom.comm, Category.assoc]
  cycle X := by
    change (s.two X - 𝟙 _ - (chains X).d 2 1 ≫ s.edge.fill X) ≫ (chains X).d 2 1 = 0
    rw [Preadditive.sub_comp, Preadditive.sub_comp, Category.id_comp, s.d₂,
      Category.assoc, s.edge_eq, Preadditive.comp_sub, Category.comp_id, sub_self]

theorem face_eq (X : TopCat.{0}) :
    s.face.fill X ≫ (chains X).d 3 2 =
      s.two X - 𝟙 _ - (chains X).d 2 1 ≫ s.edge.fill X :=
  s.face.fill_boundary X

def raise (X : TopCat.{0}) (i j : ℕ) (h : (ComplexShape.down ℕ).Rel j i) :
    (chains X).X i ⟶ (chains X).X j := by
  change i + 1 = j at h
  subst j
  match i with
  | 0 => exact 0
  | 1 => exact s.edge.fill X
  | 2 => exact s.face.fill X
  | _ + 3 => exact 0

def full (X : TopCat.{0}) : chains X ⟶ chains X :=
  𝟙 _ + Homotopy.nullHomotopicMap' (s.raise X)

def homotopy (X : TopCat.{0}) : Homotopy (s.full X) (𝟙 _) :=
  ((Homotopy.refl (𝟙 (chains X))).add (Homotopy.nullHomotopy' (s.raise X))).trans
    (Homotopy.ofEq (add_zero _))

theorem full_one (X : TopCat.{0}) : (s.full X).f 1 = s.one X := by
  rw [full, add_f_apply, id_f, Homotopy.nullHomotopicMap'_f
    (k₂ := 2) (k₀ := 0) rfl rfl]
  change 𝟙 _ + ((chains X).d 1 0 ≫ 0 + s.edge.fill X ≫ (chains X).d 2 1) = s.one X
  rw [Limits.comp_zero, zero_add, s.edge_eq]
  abel

theorem full_two (X : TopCat.{0}) : (s.full X).f 2 = s.two X := by
  rw [full, add_f_apply, id_f, Homotopy.nullHomotopicMap'_f
    (k₂ := 3) (k₀ := 1) rfl rfl]
  change 𝟙 _ + ((chains X).d 2 1 ≫ s.edge.fill X + s.face.fill X ≫ (chains X).d 3 2) = s.two X
  rw [s.face_eq]
  abel

def step₁ (X : Type) [MetricSpace X] : Step X 1 where
  f := s.full (TopCat.of X)
  homotopy := s.homotopy _
  c := 1/2
  nonneg := by norm_num
  lt := by norm_num
  step z := by rw [s.full_one]; exact s.fine₁ X z

def step₂ (X : Type) [MetricSpace X] : Step X 2 where
  f := s.full (TopCat.of X)
  homotopy := s.homotopy _
  c := 1/2
  nonneg := by norm_num
  lt := by norm_num
  step z := by rw [s.full_two]; exact s.fine₂ X z

include s in
theorem smallSpheres : SmallSpheres := by
  let a : S1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let b : S2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let c : LensTower.S3 := ⟨EuclideanSpace.single 0 1, by simp⟩
  exact Mesh.smallSpheres a b c (s.step₁ _) (s.step₁ _) (s.step₂ _) (s.step₁ _) (s.step₂ _)

end CapHomology.Mesh.Operators
