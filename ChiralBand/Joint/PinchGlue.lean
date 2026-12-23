-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PlugTransferIso
public import ChiralBand.Joint.PinchCap
public import ChiralBand.Joint.PinchRep

@[expose] public section

/-! Mayer–Vietoris injectivity for the two piece inclusions in degree two
(`raw_inj`), when the chain comparison is injective in degree two and the overlap
has vanishing second homology. Surjectivity, when the overlap has vanishing first
homology, is in Joint/TestsGlue.lean. -/
noncomputable section
namespace Chiral.Pinch
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology
open Chiral.Calibration DoubleCyl

section
variable {A B C : Chain} (i : A ⟶ B) (j : A ⟶ C) [Mono i]

theorem joint_zero (hA : IsZero (A.homology 2))
    (b : B.homology 2) (c : C.homology 2)
    (h : homologyMap (pushout.inl i j) 2 b + homologyMap (pushout.inr i j) 2 c = 0) :
    b = 0 ∧ c = 0 := by
  have hm : Mono (homologyMap (biprod.desc (pushout.inl i j) (pushout.inr i j)) 2) :=
    ((glueExact i j).homology_exact₂ 2).mono_g (hA.eq_of_src _ _)
  let a := (biprod.inl : B ⟶ B ⊞ C)
  let d := (biprod.inr : C ⟶ B ⊞ C)
  have he : homologyMap a 2 b + homologyMap d 2 c = 0 := by
    apply (ModuleCat.mono_iff_injective _).mp hm
    rw [map_add,map_zero]
    change (homologyMap a 2 ≫ homologyMap _ 2) b + (homologyMap d 2 ≫ homologyMap _ 2) c = 0
    rw [← homologyMap_comp,← homologyMap_comp]
    simpa only [a,d,biprod.inl_desc,biprod.inr_desc] using h
  constructor
  · have e := congrArg (homologyMap (biprod.fst : B ⊞ C ⟶ B) 2).hom he
    rw [map_add,map_zero] at e
    change (homologyMap a 2 ≫ homologyMap biprod.fst 2) b +
      (homologyMap d 2 ≫ homologyMap biprod.fst 2) c = 0 at e
    rw [← homologyMap_comp,← homologyMap_comp] at e
    unfold a d at e
    rw [biprod.inl_fst,biprod.inr_fst,homologyMap_id,homologyMap_zero] at e
    change b + 0 = 0 at e
    rwa [add_zero] at e
  · have e := congrArg (homologyMap (biprod.snd : B ⊞ C ⟶ C) 2).hom he
    rw [map_add,map_zero] at e
    change (homologyMap a 2 ≫ homologyMap biprod.snd 2) b +
      (homologyMap d 2 ≫ homologyMap biprod.snd 2) c = 0 at e
    rw [← homologyMap_comp,← homologyMap_comp] at e
    unfold a d at e
    rw [biprod.inl_snd,biprod.inr_snd,homologyMap_id,homologyMap_zero] at e
    change 0 + c = 0 at e
    rwa [zero_add] at e

end

variable {X : Type} [TopologicalSpace X] (P T : Set X)

theorem raw_inj (h : Mono (homologyMap (OpenCover.comparison P T) 2))
    (hz : IsZero (H2 ↥(P ∩ T))) : Function.Injective (CapCover.raw P T) := by
  have mi : Mono (OpenCover.left P T) :=
    (TopCat.mono_iff_injective _).mpr fun _ _ he =>
      Subtype.ext (congrArg (fun z : ↥P => (z.val : X)) he)
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨b,c⟩ e
  have hz' : b = 0 ∧ c = 0 := by
    apply joint_zero (singular.map (OpenCover.left P T)) (singular.map (OpenCover.right P T)) hz
    apply (ModuleCat.mono_iff_injective _).mp h
    rw [map_add,map_zero]
    change (homologyMap (pushout.inl _ _) 2 ≫ homologyMap (OpenCover.comparison P T) 2) b +
      (homologyMap (pushout.inr _ _) 2 ≫ homologyMap (OpenCover.comparison P T) 2) c = 0
    rw [← homologyMap_comp,← homologyMap_comp,OpenCover.comparison,pushout.inl_desc,pushout.inr_desc]
    exact e
  exact Prod.ext hz'.1 hz'.2

end Chiral.Pinch
