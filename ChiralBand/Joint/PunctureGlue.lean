-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.ModCover

@[expose] public section

/-! A comparison of two short exact pushout sequences on degree two. -/
noncomputable section
namespace Puncture
open CategoryTheory CategoryTheory.Limits HomologicalComplex ModHom

section Glue

variable {A B C D E F : Chain} {i : A ⟶ B} {j : A ⟶ C} {k : D ⟶ E} {l : D ⟶ F}
    (a : A ⟶ D) (b : B ⟶ E) (c : C ⟶ F) (hi : i ≫ b = a ≫ k) (hj : j ≫ c = a ≫ l)

def glueMap : pushout i j ⟶ pushout k l :=
  pushout.desc (b ≫ pushout.inl _ _) (c ≫ pushout.inr _ _) (by
    rw [← Category.assoc,hi,Category.assoc,pushout.condition,← Category.assoc,← hj,
      Category.assoc])

theorem glueMap_inl : pushout.inl i j ≫ glueMap a b c hi hj = b ≫ pushout.inl k l :=
  pushout.inl_desc _ _ _

theorem glueMap_inr : pushout.inr i j ≫ glueMap a b c hi hj = c ≫ pushout.inr k l :=
  pushout.inr_desc _ _ _

def glueMorphism : glueSequence i j ⟶ glueSequence k l := by
  refine ShortComplex.homMk a (biprod.map b c) (glueMap a b c hi hj) ?_ ?_
  · change a ≫ biprod.lift k (-l) = biprod.lift i (-j) ≫ biprod.map b c
    apply biprod.hom_ext
    · rw [Category.assoc,biprod.lift_fst,Category.assoc,biprod.map_fst,
        ← Category.assoc,biprod.lift_fst,hi]
    · rw [Category.assoc,biprod.lift_snd,Category.assoc,biprod.map_snd,
        ← Category.assoc,biprod.lift_snd,Preadditive.neg_comp,Preadditive.comp_neg,hj]
  · change biprod.map b c ≫ biprod.desc (pushout.inl k l) (pushout.inr k l) =
      biprod.desc (pushout.inl i j) (pushout.inr i j) ≫ glueMap a b c hi hj
    apply biprod.hom_ext'
    · rw [← Category.assoc,biprod.inl_map,Category.assoc,biprod.inl_desc,
        ← Category.assoc,biprod.inl_desc,glueMap_inl]
    · rw [← Category.assoc,biprod.inr_map,Category.assoc,biprod.inr_desc,
        ← Category.assoc,biprod.inr_desc,glueMap_inr]

theorem glueMap_mono [Mono i] [Mono k] (hB : IsZero (B.homology 2))
    (hC : IsZero (C.homology 2)) (ha : Mono (homologyMap a 1)) :
    Mono (homologyMap (glueMap a b c hi hj) 2) := by
  have s := glueExact i j
  have t := glueExact k l
  have sm := s.mono_δ 2 1 rfl (sumZero 2 hB hC)
  have he := HomologySequence.δ_naturality (glueMorphism a b c hi hj) s t 2 1 rfl
  change s.δ 2 1 rfl ≫ homologyMap a 1 =
    homologyMap (glueMap a b c hi hj) 2 ≫ t.δ 2 1 rfl at he
  refine @mono_of_mono _ _ _ _ _ (homologyMap (glueMap a b c hi hj) 2) (t.δ 2 1 rfl) ?_
  rw [← he]
  exact @mono_comp _ _ _ _ _ _ sm _ ha

theorem glueLeft_mono (i : A ⟶ B) (j : A ⟶ C) [Mono i] (hA : IsZero (A.homology 2)) :
    Mono (homologyMap (pushout.inl i j) 2) := by
  have s := glueExact i j
  have hm : Mono (homologyMap (glueSequence i j).g 2) :=
    (s.homology_exact₂ 2).mono_g (hA.eq_of_src _ _)
  have h : Mono (homologyMap (biprod.inl : B ⟶ B ⊞ C) 2) := by
    have : Mono (homologyMap (biprod.inl : B ⟶ B ⊞ C) 2 ≫ homologyMap biprod.fst 2) := by
      rw [← homologyMap_comp,biprod.inl_fst,homologyMap_id]
      infer_instance
    exact mono_of_mono _ (homologyMap biprod.fst 2)
  have eq : biprod.inl ≫ biprod.desc (pushout.inl i j) (pushout.inr i j) =
      pushout.inl i j := biprod.inl_desc _ _
  rw [← eq, homologyMap_comp]
  exact @mono_comp _ _ _ _ _ _ h _ hm

end Glue

theorem mono_descends {A B C : ModHom.V} (u : A ⟶ B) (v : B ⟶ C)
    (e : Epi u) (h : Mono (u ≫ v)) : Mono v := by
  apply (ModuleCat.mono_iff_injective _).mpr
  intro x y hxy
  obtain ⟨x,rfl⟩ := (ModuleCat.epi_iff_surjective u).mp e x
  obtain ⟨y,rfl⟩ := (ModuleCat.epi_iff_surjective u).mp e y
  exact congrArg u.hom (((ModuleCat.mono_iff_injective _).mp h) hxy)

end Puncture
