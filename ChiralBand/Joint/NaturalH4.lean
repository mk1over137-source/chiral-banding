-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.NaturalCap

@[expose] public section

/-! The cap pairing on actual fourth homology.
Every class is represented by a rational four-cycle. Naturality and
linearity of the induced map then follow from the cycle calculations. -/
noncomputable section
namespace Chiral.Relative
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology

abbrev H4 (B : Type) [TopologicalSpace B] := (chains (TopCat.of B)).homology 4

variable {B Y : Type} [TopologicalSpace B] [TopologicalSpace Y]
    (t : Q ⟶ (chains (TopCat.of B)).X 4) (ht : t ≫ (chains (TopCat.of B)).d 4 3 = 0)
    (s : Q ⟶ (chains (TopCat.of B)).X 4) (hs : s ≫ (chains (TopCat.of B)).d 4 3 = 0)

abbrev class4 : H4 B := (fourClass t ht).hom (1 : ℚ)

theorem class4_add : class4 (t+s) (add_cycle t ht s hs) = class4 t ht + class4 s hs := by
  let K := chains (TopCat.of B)
  have h : K.liftCycles (t+s) 3 (ChainComplex.next_nat_succ 3) (add_cycle t ht s hs) =
      K.liftCycles t 3 (ChainComplex.next_nat_succ 3) ht +
      K.liftCycles s 3 (ChainComplex.next_nat_succ 3) hs := by
    rw [← cancel_mono (K.iCycles 4),Preadditive.add_comp,liftCycles_i,liftCycles_i,liftCycles_i]
  unfold class4 fourClass
  rw [h,Preadditive.add_comp]
  rfl

theorem class4_smul (r : ℚ) : class4 (r • t) (smul_cycle t ht r) = r • class4 t ht := by
  let K := chains (TopCat.of B)
  have h : K.liftCycles (r • t) 3 (ChainComplex.next_nat_succ 3) (smul_cycle t ht r) =
      r • K.liftCycles t 3 (ChainComplex.next_nat_succ 3) ht := by
    rw [← cancel_mono (K.iCycles 4),Linear.smul_comp,liftCycles_i,liftCycles_i]
  unfold class4 fourClass
  rw [h,Linear.smul_comp]
  rfl

abbrev push4 (f : C(B,Y)) : H4 B →ₗ[ℚ] H4 Y := (homologyMap (inc f) 4).hom

theorem push4_class4 (f : C(B,Y)) :
    push4 f (class4 t ht) = class4 (t ≫ (inc f).f 4) (push_cycle t ht f) := by
  have h : fourClass t ht ≫ homologyMap (inc f) 4 =
      fourClass (t ≫ (inc f).f 4) (push_cycle t ht f) := by
    rw [fourClass,Category.assoc,homologyπ_naturality,← Category.assoc,liftCycles_comp_cyclesMap]
    rfl
  exact ConcreteCategory.congr_hom h (1 : ℚ)

theorem exists_class4 (u : H4 B) :
    ∃ (t : Q ⟶ (chains (TopCat.of B)).X 4)
      (ht : t ≫ (chains (TopCat.of B)).d 4 3 = 0), class4 t ht = u := by
  let K := chains (TopCat.of B)
  let e : Q ⟶ K.homology 4 := ModuleCat.ofHom ((LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight u)
  let z := Projective.factorThru e (K.homologyπ 4)
  have hz : (z ≫ K.iCycles 4) ≫ K.d 4 3 = 0 := by
    rw [Category.assoc,iCycles_d,Limits.comp_zero]
  refine ⟨z ≫ K.iCycles 4,hz,?_⟩
  have he : K.liftCycles (z ≫ K.iCycles 4) 3 (ChainComplex.next_nat_succ 3) hz = z := by
    rw [← cancel_mono (K.iCycles 4),liftCycles_i]
  have eq : fourClass (z ≫ K.iCycles 4) hz = e := by
    rw [fourClass,he]
    exact Projective.factorThru_comp e _
  unfold class4
  rw [eq]
  exact one_smul ℚ u

def capOfClass (u : H4 B) : Module.Dual ℚ (H2 B) →ₗ[ℚ] H2 B :=
  capMap (exists_class4 u).choose (exists_class4 u).choose_spec.choose

theorem capOfClass_spec : capOfClass (class4 t ht) = capMap t ht := by
  unfold capOfClass
  apply capMap_homology
  exact ModuleCat.hom_ext (LinearMap.ext_ring (exists_class4 (class4 t ht)).choose_spec.choose_spec)

def capH4 (B : Type) [TopologicalSpace B] :
    H4 B →ₗ[ℚ] Module.Dual ℚ (H2 B) →ₗ[ℚ] H2 B where
  toFun := capOfClass
  map_add' x y := by
    obtain ⟨a,ha,rfl⟩ := exists_class4 x
    obtain ⟨b,hb,rfl⟩ := exists_class4 y
    rw [← class4_add,capOfClass_spec,capOfClass_spec,capOfClass_spec,capMap_add_cycle]
  map_smul' r x := by
    obtain ⟨a,ha,rfl⟩ := exists_class4 x
    rw [← class4_smul,capOfClass_spec,capOfClass_spec,capMap_smul_cycle]
    rfl

theorem capH4_class4 : capH4 B (class4 t ht) = capMap t ht := capOfClass_spec t ht

theorem capH4_natural (f : C(B,Y)) (u : H4 B) (φ : Module.Dual ℚ (H2 Y)) :
    capH4 Y (push4 f u) φ =
      FundamentalPair.push f (capH4 B u ((FundamentalPair.push f).dualMap φ)) := by
  obtain ⟨c,hc,rfl⟩ := exists_class4 u
  rw [push4_class4,capH4_class4,capH4_class4]
  exact capMap_natural c hc f φ

theorem capH4_push_eval (f : C(B,Y)) (u : H4 B) (φ ψ : Module.Dual ℚ (H2 Y)) :
    ψ (capH4 Y (push4 f u) φ) =
      (FundamentalPair.push f).dualMap ψ
        (capH4 B u ((FundamentalPair.push f).dualMap φ)) := by
  rw [capH4_natural]
  rfl

end Chiral.Relative
