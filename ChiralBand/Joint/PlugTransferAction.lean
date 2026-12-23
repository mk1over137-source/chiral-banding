-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.CylinderTransfer
public import ChiralBand.Joint.FreePlugShellAction
public import ChiralBand.Joint.PlaneAction

@[expose] public section

/-! The images of H₂ of the two pieces generate H₂ of the mapping cylinder
because the three seams have trivial H₁. A deck rotation fixes both images. -/
noncomputable section
namespace DoubleCyl
open Chiral Chiral.Calibration CapHomology
open CategoryTheory CategoryTheory.Limits HomologicalComplex

variable {L W A : Type} [TopologicalSpace L] [TopologicalSpace W] [TopologicalSpace A]
    (f : C(L,W)) (g : C(L,A))

def leftIn : C(W,D f g) := ⟨left f g,left_cont _ _⟩
def rightIn : C(A,D f g) := ⟨right f g,right_cont _ _⟩

theorem split_images (hs : IsZero ((chains (TopCat.of L)).homology 1)) (x : H2 (D f g)) :
    ∃ w : H2 W, ∃ a : H2 A, induced (leftIn f g) w + induced (rightIn f g) a = x := by
  obtain ⟨⟨b,c⟩,rfl⟩ := CapCover.raw_onto (U f g) (V f g) (openU f g) (openV f g)
    (union f g) (hs.of_iso (homologyIso (overlap f g) 1)) x
  obtain ⟨w,rfl⟩ := (homologyIso (eU f g) 2).toLinearEquiv.symm.surjective b
  obtain ⟨a,rfl⟩ := (homologyIso (eV f g) 2).toLinearEquiv.symm.surjective c
  refine ⟨w,a,?_⟩
  change _ = induced (inclusion (U f g)) (induced (sectionU f g) w) +
    induced (inclusion (V f g)) (induced (sectionV f g) a)
  rw [induced_comp,induced_comp]
  rfl

end DoubleCyl

namespace FreePlug
open Chiral CapHomology DoubleCyl GlueCover LensTower
open CategoryTheory HomologicalComplex

def upperTurn (h : H) : C(Upper,Upper) := ⟨(h • ·),continuous_const_smul _⟩

theorem upper_action_id (h : H) (x : H2 Upper) : induced (upperTurn h) x = x := by
  obtain ⟨s,p,rfl⟩ := split_images (seams inner) (seams face) seamH1 x
  have e : induced (deckMap h) s = s := ConcreteCategory.congr_hom (deckMap_homology h 2) s
  have d : induced (PlanePatch.actionMap h) p = p :=
    ConcreteCategory.congr_hom (PlanePatch.plane_action_homology h 2) p
  rw [map_add,induced_comp,induced_comp]
  change induced ((leftIn (seams inner) (seams face)).comp (deckMap h)) s +
    induced ((rightIn (seams inner) (seams face)).comp (PlanePatch.actionMap h)) p = _
  rw [← induced_comp,← induced_comp,e,d]

theorem upper_action_homology (h : H) :
    homologyMap (singular.map (TopCat.ofHom (upperTurn h))) 2 = 𝟙 _ :=
  ModuleCat.hom_ext (LinearMap.ext (upper_action_id h))

end FreePlug
