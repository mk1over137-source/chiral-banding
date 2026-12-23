-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PunctureGlue
public import ChiralBand.Joint.ModMeshOpen

@[expose] public section

/-! Two consequences of the comparison for singular chains subordinate to a cover.
In the first, the overlap has zero second homology. In the second, the two pieces
of the source have zero second homology and the map of overlaps is monic in degree one. -/
noncomputable section
namespace Puncture
open CategoryTheory CategoryTheory.Limits HomologicalComplex ModHom ModHom.OpenCover

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (U V : Set X) (S T : Set Y)

theorem mono_left : Mono (left U V) := by
  apply (TopCat.mono_iff_injective _).mpr
  intro x y h
  exact Subtype.ext (congrArg (fun z : ↥U => z.val) h)

theorem into_mono (mono : Mono (homologyMap (comparison U V) 2))
    (h : IsZero ((chains (TopCat.of ↥(U ∩ V))).homology 2)) :
    Mono (homologyMap (singular.map (into U)) 2) := by
  have := mono_left U V
  have hm := glueLeft_mono (singular.map (left U V)) (singular.map (right U V)) h
  have e : pushout.inl (singular.map (left U V)) (singular.map (right U V)) ≫
      comparison U V = singular.map (into U) := pushout.inl_desc _ _ _
  rw [← e,homologyMap_comp]
  exact @mono_comp _ _ _ _ _ _ hm _ mono

def restrict {U : Set X} {S : Set Y} (f : C(X,Y)) (hf : Set.MapsTo f U S) : C(↥U,↥S) :=
  ⟨fun x => ⟨f x.val,hf x.prop⟩,(f.continuous.comp continuous_subtypeVal).subtype_mk _⟩

variable (f : C(X,Y)) (hf : Set.MapsTo f U S) (hg : Set.MapsTo f V T)

theorem nat_left :
    singular.map (left U V) ≫ singular.map (TopCat.ofHom (restrict f hf)) =
    singular.map (TopCat.ofHom (restrict f (hf.inter_inter hg))) ≫ singular.map (left S T) := by
  rw [← singular.map_comp,← singular.map_comp]
  rfl

theorem nat_right :
    singular.map (right U V) ≫ singular.map (TopCat.ofHom (restrict f hg)) =
    singular.map (TopCat.ofHom (restrict f (hf.inter_inter hg))) ≫ singular.map (right S T) := by
  rw [← singular.map_comp,← singular.map_comp]
  rfl

def mapSmall : small U V ⟶ small S T :=
  glueMap _ _ _ (nat_left U V S T f hf hg) (nat_right U V S T f hf hg)

theorem nat_small :
    comparison U V ≫ singular.map (TopCat.ofHom f) = mapSmall U V S T f hf hg ≫ comparison S T := by
  apply pushout.hom_ext
  · rw [← Category.assoc,comparison,pushout.inl_desc,← Category.assoc,mapSmall,
      glueMap_inl,Category.assoc,comparison,pushout.inl_desc,← singular.map_comp,
      ← singular.map_comp]
    rfl
  · rw [← Category.assoc,comparison,pushout.inr_desc,← Category.assoc,mapSmall,
      glueMap_inr,Category.assoc,comparison,pushout.inr_desc,← singular.map_comp,
      ← singular.map_comp]
    rfl

theorem mv (hU : IsZero ((chains (TopCat.of ↥U)).homology 2))
    (hV : IsZero ((chains (TopCat.of ↥V)).homology 2))
    (epi : Epi (homologyMap (comparison U V) 2))
    (mono : Mono (homologyMap (comparison S T) 2))
    (hi : Mono (homologyMap (singular.map (TopCat.ofHom (restrict f (hf.inter_inter hg)))) 1)) :
    Mono (homologyMap (singular.map (TopCat.ofHom f)) 2) := by
  have := mono_left U V
  have := mono_left S T
  have h : Mono (homologyMap (mapSmall U V S T f hf hg) 2) :=
    glueMap_mono _ _ _ (nat_left U V S T f hf hg) (nat_right U V S T f hf hg) hU hV hi
  apply mono_descends _ _ epi
  rw [← homologyMap_comp,nat_small U V S T f hf hg,homologyMap_comp]
  exact @mono_comp _ _ _ _ _ _ h _ mono

end Puncture
