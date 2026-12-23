-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.HopfSurjMV

@[expose] public section

/-! The signs of the lift are chosen so the shared boundary
is the boundary of the right-hand piece. -/
noncomputable section
namespace Chiral.HopfSurj
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology
open Pinch Relative Orient Join LocalLift
open FreePlug FreePlug.Detect

variable {A B C : Chain} (i : A ⟶ B) (j : A ⟶ C)
  (u : Q ⟶ B.X 4) (v : Q ⟶ C.X 4) (w : Q ⟶ A.X 3)

def pairLift : Q ⟶ (B ⊞ C).X 4 :=
  -(u ≫ (biprod.inl : B ⟶ B ⊞ C).f 4 + v ≫ (biprod.inr : C ⟶ B ⊞ C).f 4)

theorem pair_lift_bd (hu : u ≫ B.d 4 3 = -(w ≫ i.f 3))
    (hv : v ≫ C.d 4 3 = w ≫ j.f 3) :
    w ≫ (glueSequence i j).f.f 3 = pairLift u v ≫ (glueSequence i j).X₂.d 4 3 := by
  have e : biprod.lift i (-j) = i ≫ biprod.inl - j ≫ biprod.inr := by
    apply biprod.hom_ext
    · rw [biprod.lift_fst,Preadditive.sub_comp,Category.assoc,Category.assoc,
        biprod.inl_fst,biprod.inr_fst,Category.comp_id,Limits.comp_zero,sub_zero]
    · rw [biprod.lift_snd,Preadditive.sub_comp,Category.assoc,Category.assoc,
        biprod.inl_snd,biprod.inr_snd,Category.comp_id,Limits.comp_zero,zero_sub]
  change w ≫ (biprod.lift i (-j)).f 3 = pairLift u v ≫ (B ⊞ C).d 4 3
  rw [e]
  change w ≫ (i.f 3 ≫ (biprod.inl : B ⟶ B ⊞ C).f 3 -
    j.f 3 ≫ (biprod.inr : C ⟶ B ⊞ C).f 3) = _
  rw [Preadditive.comp_sub,pairLift,Preadditive.neg_comp,
    Preadditive.add_comp,Category.assoc,Category.assoc,HomologicalComplex.Hom.comm,
    HomologicalComplex.Hom.comm,← Category.assoc u,← Category.assoc v,hu,hv,
    Preadditive.neg_comp,Category.assoc,Category.assoc]
  abel

theorem pair_lift_sum {K : Chain} (b : B ⟶ K) (c : C ⟶ K) (h : i ≫ b = j ≫ c) :
    pairLift u v ≫ (glueSequence i j).g.f 4 ≫ (pushout.desc b c h).f 4 =
      -(u ≫ b.f 4 + v ≫ c.f 4) := by
  change pairLift u v ≫ (biprod.desc (pushout.inl i j) (pushout.inr i j)).f 4 ≫ _ = _
  rw [pairLift,Preadditive.neg_comp,Preadditive.add_comp,Category.assoc,Category.assoc,
    ← comp_f,← comp_f,← comp_f,← Category.assoc,← Category.assoc,
    biprod.inl_desc,biprod.inr_desc,pushout.inl_desc,pushout.inr_desc]

end Chiral.HopfSurj
