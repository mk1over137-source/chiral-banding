module

public import ChiralBand.Joint.CapMeshSpheres

@[expose] public section

-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045

noncomputable section
namespace CapHomology
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Simplicial
open Cuts

namespace Components
variable {X : Type} [TopologicalSpace X] {k n : ℕ}

/-- A singular simplex of a product with a discrete finite set lies
entirely in one component. This assignment is compatible with all faces. -/
def label (x : S (Fin k × X) _⦋n⦌) : Fin k :=
  (value x (Convexity.StdSimplex.single 0)).1

theorem label_eq (x : S (Fin k × X) _⦋n⦌) (u : Mesh.Delta n) :
    label x = (value x u).1 :=
  (continuous_fst.comp (value x).continuous
    ).isConst_of_preconnectedSpace _ _

theorem label_face (x : S (Fin k × X) _⦋n+1⦌) (i : Fin (n+2)) :
    label ((S (Fin k × X)).δ i x) = label x :=
  (label_eq x (Convexity.StdSimplex.map i.succAbove (Convexity.StdSimplex.single 0))).symm

abbrev space (k : ℕ) (X : Type) [TopologicalSpace X] := TopCat.of (Fin k × X)

def incl (X : Type) [TopologicalSpace X] (i : Fin k) : TopCat.of X ⟶ space k X :=
  TopCat.ofHom ⟨fun a => (i,a),continuous_const.prodMk continuous_id⟩

def proj (k : ℕ) (X : Type) [TopologicalSpace X] : space k X ⟶ TopCat.of X :=
  TopCat.ofHom ⟨Prod.snd,continuous_snd⟩

def cutF (X : Type) [TopologicalSpace X] (i : Fin k) (n : ℕ) :
    (chains (space k X)).X n ⟶ (chains (space k X)).X n :=
  Sigma.desc (fun x : S (Fin k × X) _⦋n⦌ =>
    if label x = i then (S (Fin k × X)).ιChainComplex x else 0)

theorem ι_cutF (i : Fin k) (x : S (Fin k × X) _⦋n⦌) :
    (S (Fin k × X)).ιChainComplex x ≫ cutF X i n =
      if label x = i then (S (Fin k × X)).ιChainComplex x else 0 :=
  Sigma.ι_comp_desc (f := fun _ : S (Fin k × X) _⦋n⦌ => Q) _ x

theorem cut_comm (X : Type) [TopologicalSpace X] (i : Fin k) (n : ℕ) :
    cutF X i (n+1) ≫ (chains (space k X)).d (n+1) n =
    (chains (space k X)).d (n+1) n ≫ cutF X i n := by
  apply SSet.chainComplex_hom_ext (X := S (Fin k × X)) (R := Q)
  intro x
  erw [← Category.assoc,ι_cutF,← Category.assoc,SSet.ιChainComplex_d,Preadditive.sum_comp]
  by_cases h : label x = i
  · rw [ite_eq_left h]
    erw [SSet.ιChainComplex_d]
    apply Finset.sum_congr rfl
    intro j _
    erw [Preadditive.zsmul_comp,ι_cutF,label_face,ite_eq_left h]
    rfl
  · erw [ite_eq_right h,Limits.zero_comp]
    symm
    apply Finset.sum_eq_zero
    intro j _
    erw [Preadditive.zsmul_comp,ι_cutF,label_face,ite_eq_right h]
    exact zsmul_zero _

def cut (X : Type) [TopologicalSpace X] (i : Fin k) :
    chains (space k X) ⟶ chains (space k X) where
  f := cutF X i
  comm' m n h := by
    rw [ComplexShape.down_Rel] at h
    subst m
    exact cut_comm X i n

def take (X : Type) [TopologicalSpace X] (i : Fin k) :
    chains (space k X) ⟶ chains (TopCat.of X) := cut X i ≫ singular.map (proj k X)

theorem proj_incl (x : S (Fin k × X) _⦋n⦌) :
    (TopCat.toSSet.map (incl X (label x))).app _
      ((TopCat.toSSet.map (proj k X)).app _ x) = x := by
  apply ((space k X).toSSetObjEquiv _).injective
  apply ContinuousMap.ext
  intro z
  exact Prod.ext (label_eq x z) rfl

theorem ι_take (i : Fin k) (x : S (Fin k × X) _⦋n⦌) :
    (S (Fin k × X)).ιChainComplex x ≫ (take X i ≫ singular.map (incl X i)).f n =
    if label x = i then (S (Fin k × X)).ιChainComplex x else 0 := by
  unfold take
  erw [comp_f,comp_f,← Category.assoc,← Category.assoc,ι_cutF]
  by_cases h : label x = i
  · subst i
    rw [ite_eq_left rfl]
    erw [SSet.ι_chainComplexMap_f,SSet.ι_chainComplexMap_f,proj_incl]
  · erw [ite_eq_right h,Limits.zero_comp,Limits.zero_comp]
    rfl

theorem reassemble (k : ℕ) (X : Type) [TopologicalSpace X] :
    ∑ i : Fin k, take X i ≫ singular.map (incl X i) = 𝟙 (chains (space k X)) := by
  apply HomologicalComplex.Hom.ext
  funext m
  let ev := HomologicalComplex.eval V (.down ℕ) m
  change ev.map (∑ i : Fin k, take X i ≫ singular.map (incl X i)) = ev.map (𝟙 _)
  rw [ev.map_sum,ev.map_id]
  apply SSet.chainComplex_hom_ext (X := S (Fin k × X)) (R := Q)
  intro x
  erw [Preadditive.comp_sum, Category.comp_id]
  change ∑ i : Fin k, (S (Fin k × X)).ιChainComplex x ≫
    (take X i ≫ singular.map (incl X i)).f m = _
  simp only [ι_take]
  have he : ∑ i : Fin k, (if label x = i then (S (Fin k × X)).ιChainComplex (R := Q) x else 0) =
      (S (Fin k × X)).ιChainComplex x := by simp
  exact he

theorem homology_reassemble (k : ℕ) (X : Type) [TopologicalSpace X] (n : ℕ) :
    ∑ i : Fin k, homologyMap (take X i) n ≫ homologyMap (singular.map (incl X i)) n =
      𝟙 ((chains (space k X)).homology n) := by
  let H := homologyFunctor V (.down ℕ) n
  have h := congrArg H.map (reassemble k X)
  rw [H.map_sum,H.map_id] at h
  simp only [← homologyMap_comp]
  exact h

/-- A finite family of maps from A to B whose compositions sum to the
identity on A give an injection into the corresponding product of copies of B. -/
theorem rank_of_splitting {A B : V} (k : ℕ) (p : Fin k → (A ⟶ B))
    (q : Fin k → (B ⟶ A)) (hr : ∑ i : Fin k, p i ≫ q i = 𝟙 A)
    (hb : AtMost B 1) : AtMost A k := by
  have := hb.finite
  let f : A →ₗ[ℚ] (Fin k → B) := LinearMap.pi (fun i => (p i).hom)
  have inj : Function.Injective f := by
    intro a b h
    have h₁ := ConcreteCategory.congr_hom hr a
    have h₂ := ConcreteCategory.congr_hom hr b
    change (∑ i, p i ≫ q i).hom a = a at h₁
    change (∑ i, p i ≫ q i).hom b = b at h₂
    rw [ModuleCat.hom_sum, LinearMap.sum_apply] at h₁ h₂
    refine h₁.symm.trans (Eq.trans ?_ h₂)
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (q i).hom (congrFun h i)
  refine ⟨Module.Finite.of_injective f inj,
    (LinearMap.finrank_le_finrank_of_injective inj).trans ?_⟩
  rw [Module.finrank_pi_fintype]
  simpa using (Finset.sum_le_sum (s := Finset.univ)
    (f := fun _ : Fin k => Module.finrank ℚ B) (g := fun _ => 1)
    (fun _ _ => hb.rank))

theorem bound (k n : ℕ) (X : Type) [TopologicalSpace X]
    (h : AtMost ((chains (TopCat.of X)).homology n) 1) :
    AtMost ((chains (space k X)).homology n) k :=
  rank_of_splitting k (fun i => homologyMap (take X i) n)
    (fun i => homologyMap (singular.map (incl X i)) n) (homology_reassemble k X n) h

end Components

/-- The first Betti number of k separate circles is at most k. -/
theorem componentBound (k : ℕ) :
    AtMost ((chains (TopCat.of (Fin k × S1))).homology 1) k := by
  obtain ⟨a,_,_,ha,_⟩ := Mesh.smallSpheres_proved
  exact Components.bound k 1 S1 (circleBound a ha)

end CapHomology
