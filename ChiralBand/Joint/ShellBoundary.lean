-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PinchComparison
public import ChiralBand.Joint.GlobalSquare

@[expose] public section

/-! When the body has vanishing fourth homology, its capped fourth
classes inject into the third homology of the attaching space. -/
noncomputable section
namespace Chiral.Pinch
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology Relative
open DoubleCyl

variable {L A : Type} [TopologicalSpace L] [TopologicalSpace A] (g : C(L,A))

theorem overlap_inc :
    OpenCover.right (U (pt L) g) (DoubleCyl.V (pt L) g) ≫ TopCat.ofHom (rV (pt L) g) =
      TopCat.ofHom (rO (pt L) g) ≫ TopCat.ofHom g := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  obtain ⟨⟨l,t⟩,rfl⟩ := (band (pt L) g).symm.surjective x
  rfl

theorem boundary_mono (hz : IsZero (H4 A)) :
    ∃ d : H4 (Cone g) ⟶ (chains (TopCat.of L)).homology 3,
      Mono d ∧ d ≫ homologyMap (singular.map (TopCat.ofHom g)) 3 = 0 := by
  let s := U (pt L) g
  let t := DoubleCyl.V (pt L) g
  let i := singular.map (OpenCover.left s t)
  let j := singular.map (OpenCover.right s t)
  have : Mono (OpenCover.left s t) :=
    (TopCat.mono_iff_injective _).mpr fun _ _ h =>
      Subtype.ext (congrArg (fun x : ↥s => (x.val : Cone g)) h)
  let e := glueExact i j
  have z := sumZero 4 ((contractibleHomology Unit 4 (by decide)).of_iso (homologyIso (eU (pt L) g) 4))
    (hz.of_iso (homologyIso (eV (pt L) g) 4))
  let δ : (OpenCover.small s t).homology 4 ⟶ (chains (TopCat.of ↥(s ∩ t))).homology 3 :=
    e.δ 4 3 rfl
  have hδ : Mono δ := e.mono_δ 4 3 rfl z
  have := OpenCover.quasi_comparison s t (openU _ _) (openV _ _) (union _ _)
  let a := isoOfQuasiIsoAt (OpenCover.comparison s t) 4
  let b := homologyIso (overlap (pt L) g) 3
  have ej : δ ≫ homologyMap j 3 = 0 := by
    have k := congrArg (fun y => y ≫ homologyMap (-biprod.snd :
      (chains (TopCat.of ↥s) ⊞ chains (TopCat.of ↥t)) ⟶ _) 3) (e.δ_comp 4 3 rfl)
    change (δ ≫ homologyMap (biprod.lift i (-j)) 3) ≫ _ = _ at k
    erw [Category.assoc,← homologyMap_comp,Preadditive.comp_neg,biprod.lift_snd,
      neg_neg,Limits.zero_comp] at k
    exact k
  refine ⟨a.inv ≫ δ ≫ b.hom,by infer_instance,?_⟩
  have eq : b.hom ≫ homologyMap (singular.map (TopCat.ofHom g)) 3 =
      homologyMap j 3 ≫ homologyMap (singular.map (TopCat.ofHom (rV (pt L) g))) 3 := by
    change homologyMap (singular.map (TopCat.ofHom (rO (pt L) g))) 3 ≫ _ = _
    unfold j s t
    rw [← homologyMap_comp,← homologyMap_comp,← singular.map_comp,← singular.map_comp,
      overlap_inc]
  erw [Category.assoc,Category.assoc,eq,← Category.assoc (δ),ej,
    Limits.zero_comp,Limits.comp_zero]

end Chiral.Pinch
