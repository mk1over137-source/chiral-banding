-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.TestsPositive
public import ChiralBand.Joint.CapMeshCoverBounds
public import ChiralBand.Joint.CapMeshComponents

@[expose] public section

/-!
# Second homology of an open gluing

For the actual singular chain functor, the maps induced by the two
inclusions jointly surject on second homology as soon as the overlap
has vanishing first homology (`raw_onto`). The proof uses the chain
pushout and the open-cover subdivision comparison.
-/
noncomputable section
namespace Chiral.Calibration
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology

namespace CapCover

variable {D W L : Type} [TopologicalSpace D] [TopologicalSpace W] [TopologicalSpace L]

theorem copies (k n : ℕ) (h : IsZero ((chains (TopCat.of L)).homology n)) :
    IsZero ((chains (TopCat.of (Fin k × L))).homology n) := by
  rw [IsZero.iff_id_eq_zero,← Components.homology_reassemble k L n]
  apply Finset.sum_eq_zero
  intro i _
  rw [h.eq_of_tgt (homologyMap (Components.take L i) n) 0,Limits.zero_comp]

theorem pair_surjective {A B Y : Chain} (a : A ⟶ Y) (b : B ⟶ Y)
    (h : Epi (homologyMap (biprod.desc a b) 2)) :
    Function.Surjective ((homologyMap a 2).hom.coprod (homologyMap b 2).hom) := by
  rw [biprod.desc_eq,homologyMap_add,homologyMap_comp,homologyMap_comp] at h
  intro x
  obtain ⟨z,hz⟩ := (ModuleCat.epi_iff_surjective _).mp h x
  exact ⟨((homologyMap (biprod.fst : A ⊞ B ⟶ A) 2).hom z,
    (homologyMap (biprod.snd : A ⊞ B ⟶ B) 2).hom z),hz⟩

theorem gluing_epi {S A B Y : Chain} (i : S ⟶ A) (j : S ⟶ B) [Mono i]
    (q : pushout i j ⟶ Y) (ep : Epi (homologyMap q 2))
    (h : IsZero (S.homology 1)) :
    Epi (homologyMap (biprod.desc (pushout.inl i j ≫ q) (pushout.inr i j ≫ q)) 2) := by
  have hp : Epi (homologyMap (biprod.desc (pushout.inl i j) (pushout.inr i j)) 2) :=
    ((glueExact i j).homology_exact₃ 2 1 rfl).epi_f (h.eq_of_tgt _ _)
  have eq : biprod.desc (pushout.inl i j ≫ q) (pushout.inr i j ≫ q) =
      biprod.desc (pushout.inl i j) (pushout.inr i j) ≫ q := by
    simp only [biprod.desc_eq,Preadditive.add_comp,Category.assoc]
  rw [eq, homologyMap_comp]
  infer_instance

def raw (U V : Set D) : H2 ↥U × H2 ↥V →ₗ[ℚ] H2 D :=
  (homologyMap (singular.map (OpenCover.into U)) 2).hom.coprod
    (homologyMap (singular.map (OpenCover.into V)) 2).hom

theorem raw_onto (U V : Set D) (hU : IsOpen U) (hV : IsOpen V)
    (hc : U ∪ V = Set.univ)
    (h : IsZero ((chains (TopCat.of ↥(U ∩ V))).homology 1)) :
    Function.Surjective (raw U V) := by
  have mi : Mono (OpenCover.left U V) :=
    (TopCat.mono_iff_injective _).mpr fun _ _ he =>
      Subtype.ext (congrArg (fun z : ↥U => (z.val : D)) he)
  have ep := gluing_epi (singular.map (OpenCover.left U V))
    (singular.map (OpenCover.right U V)) (OpenCover.comparison U V)
    (OpenCover.epi U V hU hV hc) h
  unfold OpenCover.comparison at ep
  rw [pushout.inl_desc,pushout.inr_desc] at ep
  exact pair_surjective _ _ ep

end CapCover
end Chiral.Calibration
