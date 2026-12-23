-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import Mathlib

@[expose] public section

noncomputable section
namespace ModHom

open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Simplicial

abbrev V := ModuleCat.{0} (ZMod 3)
abbrev Chain := ChainComplex V ℕ
abbrev Q := ModuleCat.of (ZMod 3) (ZMod 3)

/-- Singular chains with mod-three coefficients. -/
abbrev singular : TopCat.{0} ⥤ Chain := (singularChainComplexFunctor V).obj Q

abbrev chains (X : TopCat.{0}) : Chain := singular.obj X
theorem simplex_post {E X : TopCat.{0}} (p : E ⟶ X) {n : ℕ}
    (s : TopCat.toSSet.obj E _⦋n⦌) (a : Convexity.StdSimplex ℝ (Fin (n+1))) :
    X.toSSetObjEquiv _ ((TopCat.toSSet.map p).app _ s) a = p (E.toSSetObjEquiv _ s a) :=
  rfl
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem homology_comp (f : C(X,Y)) (g : C(Y,X))
    (h : (g.comp f).Homotopic (ContinuousMap.id X)) (n : ℕ) :
    homologyMap (singular.map (TopCat.ofHom f)) n ≫
      homologyMap (singular.map (TopCat.ofHom g)) n = 𝟙 _ := by
  rw [← homologyMap_comp, ← Functor.map_comp]
  obtain ⟨H⟩ := h
  have HH : TopCat.Homotopy (TopCat.ofHom f ≫ TopCat.ofHom g) (𝟙 (TopCat.of X)) := H
  exact (TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor HH Q n).trans
    (by change homologyMap (singular.map (𝟙 (TopCat.of X))) n = _
        rw [singular.map_id, homologyMap_id])

/-- Passage from a topological homotopy equivalence to homology with mod-three coefficients. -/
def homologyIso (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) :
    (chains (TopCat.of X)).homology n ≅ (chains (TopCat.of Y)).homology n where
  hom := homologyMap (singular.map (TopCat.ofHom e.toFun)) n
  inv := homologyMap (singular.map (TopCat.ofHom e.invFun)) n
  hom_inv_id := homology_comp _ _ e.left_inv n
  inv_hom_id := homology_comp _ _ e.right_inv n

theorem contractibleHomology (A : Type) [TopologicalSpace A] [ContractibleSpace A]
    (n : ℕ) (hn : n ≠ 0) : IsZero ((chains (TopCat.of A)).homology n) :=
  (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace V n Q (TopCat.of Unit) hn).of_iso
    (homologyIso (ContractibleSpace.hequiv_unit A).some n)

end ModHom
