module

public import ChiralBand.Joint.CapMeshStep

@[expose] public section

-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045

/-!
Subdivision in degrees one and two on the actual singular chain modules.
Every parameter map acts by precomposition on simplex generators.
-/
noncomputable section
namespace CapHomology.Mesh
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Simplicial
open Cuts

namespace Boundary
variable {m n k : ℕ} {X Y : TopCat.{0}}

def pre (p : C(Delta m, Delta n)) (z : TopCat.toSSet.obj X _⦋n⦌) :
    TopCat.toSSet.obj X _⦋m⦌ :=
  (X.toSSetObjEquiv _).symm ((X.toSSetObjEquiv _ z).comp p)

def pull (X : TopCat.{0}) (p : C(Delta m, Delta n)) :
    (chains X).X n ⟶ (chains X).X m :=
  Sigma.desc (fun z : TopCat.toSSet.obj X _⦋n⦌ => (TopCat.toSSet.obj X).ιChainComplex (pre p z))

theorem ι_pull (p : C(Delta m, Delta n)) (z : TopCat.toSSet.obj X _⦋n⦌) :
    (TopCat.toSSet.obj X).ιChainComplex z ≫ pull X p =
      (TopCat.toSSet.obj X).ιChainComplex (pre p z) :=
  Sigma.ι_comp_desc (f := fun _ : TopCat.toSSet.obj X _⦋n⦌ => Q) _ z

theorem pull_comp (X : TopCat.{0}) (p : C(Delta m, Delta n)) (q : C(Delta k, Delta m)) :
    pull X p ≫ pull X q = pull X (p.comp q) := by
  apply SSet.chainComplex_hom_ext (X := TopCat.toSSet.obj X) (R := Q)
  intro z
  erw [← Category.assoc,ι_pull,ι_pull,ι_pull]
  rfl

theorem pull_natural (p : C(Delta m, Delta n)) (f : X ⟶ Y) :
    pull X p ≫ (singular.map f).f m = (singular.map f).f n ≫ pull Y p := by
  apply SSet.chainComplex_hom_ext (X := TopCat.toSSet.obj X) (R := Q)
  intro z
  erw [← Category.assoc, ι_pull, ← Category.assoc]
  erw [SSet.ι_chainComplexMap_f,SSet.ι_chainComplexMap_f,ι_pull]
  rfl

theorem pull_mem {T : Type} [MetricSpace T] (p : C(Delta n, Delta n))
    (hp : ∀ u v, dist (p u) (p v) ≤ (1/2:ℝ) * dist u v) (z : S T _⦋n⦌) :
    (S T).ιChainComplex z ≫ pull (TopCat.of T) p ∈ pieces z (1/2) := by
  rw [ι_pull]
  exact Submodule.subset_span ⟨pre p z,p,rfl,fun _ => rfl,hp⟩

def face {n : ℕ} (i : Fin (n + 2)) : C(Delta n, Delta (n+1)) :=
  ⟨Convexity.StdSimplex.map i.succAbove, Convexity.StdSimplex.continuous_map ℝ _⟩

theorem d_eq (X : TopCat.{0}) (n : ℕ) :
    (chains X).d (n + 1) n = ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • pull X (face i) := by
  apply SSet.chainComplex_hom_ext (X := TopCat.toSSet.obj X) (R := Q)
  intro z
  erw [SSet.ιChainComplex_d, Preadditive.comp_sum]
  apply Finset.sum_congr rfl
  intro i _
  erw [Preadditive.comp_zsmul,ι_pull]
  rfl

theorem d_one (X : TopCat.{0}) :
    (chains X).d 1 0 = pull X (face (n := 0) 0) - pull X (face (n := 0) 1) := by
  rw [d_eq X 0]
  simp [Fin.sum_univ_two,sub_eq_add_neg]

theorem d_two (X : TopCat.{0}) :
    (chains X).d 2 1 = pull X (face (n := 1) 0) - pull X (face (n := 1) 1) +
      pull X (face (n := 1) 2) := by
  rw [d_eq X 1]
  simp [Fin.sum_univ_succ,sub_eq_add_neg,add_assoc]

/-- Coherent affine faces, before subdivision enters the chain complex.
The central triangle has the opposite orientation. -/
structure Shapes where
  e : Fin 2 → C(Delta 1,Delta 1)
  t : Fin 4 → C(Delta 2,Delta 2)
  ce (i) (u v : Delta 1) : dist (e i u) (e i v) ≤ (1/2:ℝ) * dist u v
  ct (i) (u v : Delta 2) : dist (t i u) (t i v) ≤ (1/2:ℝ) * dist u v
  e01 : (e 0).comp (face 1) = face 1
  e10 : (e 1).comp (face 0) = face 0
  join : (e 0).comp (face 0) = (e 1).comp (face 1)
  t00 : (t 0).comp (face 0) = (t 3).comp (face 2)
  t01 : (t 0).comp (face 1) = (face 1).comp (e 0)
  t02 : (t 0).comp (face 2) = (face 2).comp (e 0)
  t10 : (t 1).comp (face 0) = (face 0).comp (e 0)
  t11 : (t 1).comp (face 1) = (t 3).comp (face 1)
  t12 : (t 1).comp (face 2) = (face 2).comp (e 1)
  t20 : (t 2).comp (face 0) = (face 0).comp (e 1)
  t21 : (t 2).comp (face 1) = (face 1).comp (e 1)
  t22 : (t 2).comp (face 2) = (t 3).comp (face 0)

namespace Shapes
variable (s : Shapes)

def edges (X : TopCat.{0}) : (chains X).X 1 ⟶ (chains X).X 1 :=
  pull X (s.e 0) + pull X (s.e 1)

def triangles (X : TopCat.{0}) : (chains X).X 2 ⟶ (chains X).X 2 :=
  pull X (s.t 0) + pull X (s.t 1) + pull X (s.t 2) - pull X (s.t 3)

theorem edge_boundary (X : TopCat.{0}) :
    s.edges X ≫ (chains X).d 1 0 = (chains X).d 1 0 := by
  rw [d_one]
  simp only [edges,Preadditive.add_comp,Preadditive.comp_sub,pull_comp,s.e01,s.e10,s.join]
  abel

theorem triangle_boundary (X : TopCat.{0}) :
    s.triangles X ≫ (chains X).d 2 1 = (chains X).d 2 1 ≫ s.edges X := by
  rw [d_two]
  simp only [edges,triangles,Preadditive.add_comp,Preadditive.comp_add,
    Preadditive.sub_comp,Preadditive.comp_sub,pull_comp,
    s.t00,s.t01,s.t02,s.t10,s.t11,s.t12,s.t20,s.t21,s.t22]
  abel

theorem edge_natural (f : X ⟶ Y) :
    s.edges X ≫ (singular.map f).f 1 = (singular.map f).f 1 ≫ s.edges Y := by
  unfold edges
  erw [Preadditive.add_comp,Preadditive.comp_add,pull_natural,pull_natural]

theorem triangle_natural (f : X ⟶ Y) :
    s.triangles X ≫ (singular.map f).f 2 = (singular.map f).f 2 ≫ s.triangles Y := by
  unfold triangles
  erw [Preadditive.sub_comp,Preadditive.comp_sub,Preadditive.add_comp,Preadditive.add_comp,
    Preadditive.comp_add,Preadditive.comp_add,pull_natural,pull_natural,pull_natural,pull_natural]

def operators : Operators where
  one := s.edges
  two := s.triangles
  d₁ := s.edge_boundary
  d₂ := s.triangle_boundary
  nat₁ := s.edge_natural
  nat₂ := s.triangle_natural
  fine₁ T _ z := by
    unfold edges
    erw [Preadditive.comp_add]
    exact Submodule.add_mem _ (pull_mem _ (s.ce 0) z) (pull_mem _ (s.ce 1) z)
  fine₂ T _ z := by
    unfold triangles
    erw [Preadditive.comp_sub,Preadditive.comp_add,Preadditive.comp_add]
    exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (pull_mem _ (s.ct 0) z) (pull_mem _ (s.ct 1) z)) (pull_mem _ (s.ct 2) z))
      (pull_mem _ (s.ct 3) z)

end Shapes

end Boundary
end CapHomology.Mesh
