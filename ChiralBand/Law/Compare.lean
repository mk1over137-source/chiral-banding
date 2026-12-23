-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Law.OpenDuality
public import ChiralBand.Joint.LinkSignature

@[expose] public section

/-! The cap product with a degree two cochain on simplices is the cap product of
singular cohomology (`cap_eq`), so the quadratic form `Links.formOf` of a rational
four-class is the intersection form (`form_eq`). The equality of the signatures is
proved in `Index.lean`. -/

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology Module HomologicalComplex Simplicial

namespace Chiral.Carrier

open Chiral.AW Chiral.Relative CapHomology CapHomology.Mesh.Universal

section Chain

variable (X : TopCat.{0})

/-- The library's cap product of chains with a two-cochain. -/
def chop (a : (chains X).X 2 ⟶ Q) : (chains X).X 4 ⟶ (chains X).X 2 :=
  TauCeti.ChainComplex.capChain ℚ (X.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv)
    ((TopCat.toSSet.obj X).chainComplexPairing (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom) 2 2 4 rfl a

theorem front_eq (z : (TopCat.toSSet.obj X) _⦋4⦌) :
    (TopCat.toSSet.obj X).map (SimplexCategory.subinterval 0 2 (by omega)).op z = front4 z := by
  unfold front4
  simp only [SimplicialObject.δ, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
  congr 4
  ext x
  fin_cases x <;> rfl

theorem back_eq (z : (TopCat.toSSet.obj X) _⦋4⦌) :
    (TopCat.toSSet.obj X).map (SimplexCategory.subinterval 2 2 (by omega)).op z = back4 z := by
  unfold back4
  simp only [SimplicialObject.δ, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
  congr 4

theorem chop_eq (a : (chains X).X 2 ⟶ Q) : chop X a = cap4 a := by
  apply gen_ext
  intro z
  rw [gen_cap4]
  refine (TopCat.ιChainComplex_capChain_alexanderWhitneyDiagonal (k := ℚ) X
    (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom 2 2 4 rfl a z).trans ?_
  rw [front_eq, back_eq]
  have h (f : Q ⟶ Q) : (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv ≫ (f ▷ 𝟙_ (ModuleCat.{0} ℚ)) ≫
      (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom = f := by
    rw [unitors_equal, unitors_inv_equal]
    exact (congrArg _ (rightUnitor_naturality f)).trans (Iso.inv_hom_id_assoc _ _)
  exact (congrArg (· ≫ gen (back4 z)) (h (gen (front4 z) ≫ a))).trans (Category.assoc _ _ _)

/-- On classes the library's cap product is `capH4`. -/
theorem cap_eq (B : Type) [TopologicalSpace B] (u : H4 B) (α : Coh ℚ (TopCat.of B) 2) :
    (TopCat.of B).singularCapLinearMap ℚ (p := 2) (q := 2) (n := 4) rfl u α =
      capH4 B u ((TopCat.of B).singularKronecker ℚ 2 α).hom := by
  obtain ⟨t, ht, rfl⟩ := exists_class4 u
  obtain ⟨c, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ 2 α
  rw [capH4_class4]
  let K := chains (TopCat.of B)
  let a : K.X 2 ⟶ Q := ((TopCat.of B).singularCochainComplex (𝟙_ (ModuleCat.{0} ℚ)) ℚ
    (𝟙_ (ModuleCat.{0} ℚ))).iCycles 2 c
  have r : Rep a ((TopCat.of B).singularKronecker ℚ 2 (((TopCat.of B).singularCochainComplex
      (𝟙_ (ModuleCat.{0} ℚ)) ℚ (𝟙_ (ModuleCat.{0} ℚ))).homologyπ 2 c)).hom := fun z ↦ by
    have := (TopCat.of B).singularKronecker_homologyπ (R := 𝟙_ (ModuleCat.{0} ℚ))
      (M := 𝟙_ (ModuleCat.{0} ℚ)) ℚ 2 c
    exact (ConcreteCategory.congr_hom this z).symm
  let l := K.liftCycles t 3 (ChainComplex.next_nat_succ 3) ht
  let P : K.cycles 4 ⟶ K.cycles 2 := TauCeti.ChainComplex.capCycles ℚ
    ((TopCat.of B).alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv)
    ((TopCat.toSSet.obj (TopCat.of B)).chainComplexPairing (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom)
    2 2 4 rfl c
  have k : (l ≫ P) ≫ K.iCycles 2 = t ≫ cap4 a := by
    rw [← chop_eq]
    exact (Category.assoc _ _ _).trans ((congrArg (l ≫ ·)
      (TauCeti.ChainComplex.capCycles_i _ _ 2 2 4 rfl c)).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ chop (TopCat.of B) a) (K.liftCycles_i _ _ _ _))))
  have hz : (t ≫ cap4 a) ≫ K.d 2 1 = 0 := by rw [← k, Category.assoc, iCycles_d, comp_zero]
  rw [capMap_rep t ht r hz]
  have e : K.liftCycles (t ≫ cap4 a) 1 (ChainComplex.next_nat_succ 1) hz = l ≫ P := by
    rw [← cancel_mono (K.iCycles 2), liftCycles_i, k]
  rw [e]
  refine ((TopCat.of B).singularCapLinearMap_apply (k := ℚ) (p := 2) (q := 2) (n := 4) rfl _ _).trans ?_
  have m := (TopCat.of B).singularCap_homologyπ ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
    (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom 2 2 4 rfl c
  exact ConcreteCategory.congr_hom ((Category.assoc _ _ _).trans ((congrArg (l ≫ ·) m).trans
    (Category.assoc _ _ _).symm)) (1 : ℚ)

/-- The quadratic form `Links.formOf` of a four-class in terms of the intersection form. -/
theorem form_eq (B : Type) [TopologicalSpace B] (u : H4 B) (α : Coh ℚ (TopCat.of B) 2) :
    Links.formOf u (((TopCat.of B).singularKronecker ℚ 2 α).hom) =
      (TopCat.of B).singularCupPairing ℚ (p := 2) (q := 2) (n := 4) rfl u α α := by
  refine Eq.trans ?_ (TopCat.singularCupPairing_eq_singularKronecker_singularCapLinearMap
    (X := TopCat.of B) (k := ℚ) (p := 2) (q := 2) (n := 4) rfl u α α).symm
  exact congrArg ((TopCat.of B).singularKronecker ℚ 2 α).hom (cap_eq B u α).symm

end Chain

end Chiral.Carrier
