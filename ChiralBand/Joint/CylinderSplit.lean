-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.TestsGlue

@[expose] public section

/-! Singular second homology splits canonically over two components.
The inverse is addition of the maps induced by the two inclusions. -/
noncomputable section
namespace DoubleCyl
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Simplicial
open Chiral CapHomology CapHomology.Cuts CapHomology.Components

variable (A : Type) [TopologicalSpace A]

theorem incl_cut (i j : Fin 2) :
    singular.map (incl A j) ≫ cut A i =
      if j = i then singular.map (incl A j) else 0 := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply SSet.chainComplex_hom_ext (X := S A) (R := Q)
  intro x
  erw [comp_f,← Category.assoc,SSet.ι_chainComplexMap_f,ι_cutF]
  have he : label ((TopCat.toSSet.map (incl A j)).app _ x) = j := rfl
  rw [he]
  by_cases h : j = i
  · rw [ite_eq_left h,ite_eq_left h]
    erw [SSet.ι_chainComplexMap_f]
  · rw [ite_eq_right h,ite_eq_right h]
    erw [zero_f,comp_zero]
    rfl

theorem incl_take (i j : Fin 2) :
    singular.map (incl A j) ≫ Components.take A i =
      if j = i then 𝟙 _ else 0 := by
  rw [Components.take,← Category.assoc,incl_cut]
  by_cases h : j = i
  · rw [ite_eq_left h,ite_eq_left h,← singular.map_comp]
    have he : incl A j ≫ proj 2 A = 𝟙 _ := rfl
    rw [he,singular.map_id]
  · rw [ite_eq_right h,ite_eq_right h,Limits.zero_comp]

def addPart (i : Fin 2) : H2 A →ₗ[ℚ] H2 (Fin 2 × A) :=
  (homologyMap (singular.map (incl A i)) 2).hom

def getPart (i : Fin 2) : H2 (Fin 2 × A) →ₗ[ℚ] H2 A :=
  (homologyMap (Components.take A i) 2).hom

theorem get_add (i j : Fin 2) (x : H2 A) :
    getPart A i (addPart A j x) = if j = i then x else 0 := by
  change (homologyMap (singular.map (incl A j)) 2 ≫
    homologyMap (Components.take A i) 2).hom x = _
  rw [← homologyMap_comp, incl_take]
  by_cases h : j = i
  · rw [ite_eq_left h,ite_eq_left h,homologyMap_id]; rfl
  · rw [ite_eq_right h,ite_eq_right h,homologyMap_zero]; rfl

theorem add_get (x : H2 (Fin 2 × A)) :
    addPart A 0 (getPart A 0 x) + addPart A 1 (getPart A 1 x) = x := by
  have h := ConcreteCategory.congr_hom (homology_reassemble 2 A 2) x
  rw [Fin.sum_univ_two] at h
  exact h

def splitTwo : H2 (Fin 2 × A) ≃ₗ[ℚ] (H2 A × H2 A) where
  toFun x := (getPart A 0 x,getPart A 1 x)
  invFun y := addPart A 0 y.1 + addPart A 1 y.2
  left_inv x := add_get A x
  right_inv y := by simp [map_add,get_add]
  map_add' x y := by simp [map_add]
  map_smul' r x := by simp [map_smul]

end DoubleCyl
