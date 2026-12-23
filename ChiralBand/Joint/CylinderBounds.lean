-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.CylinderInclusions
public import ChiralBand.Joint.PlugSeams

@[expose] public section

/-! A Mayer–Vietoris bound for the second Betti number of a double mapping cylinder whose seam
has vanishing first rational homology (`bound`). The seam of the free plug has this property
(`seamH1`). The resulting bound for the plug is in Joint/CylinderTransfer.lean. -/
noncomputable section
namespace DoubleCyl
open Chiral Chiral.Calibration CapHomology
open CategoryTheory CategoryTheory.Limits HomologicalComplex
variable {L W A : Type} [TopologicalSpace L] [TopologicalSpace W] [TopologicalSpace A]

theorem openBound {X : Type} [TopologicalSpace X] {m n : ℕ} {P Q : Set X}
    (ho : IsOpen P) (hp : IsOpen Q) (hc : P ∪ Q = Set.univ)
    (ht : IsZero ((chains (TopCat.of ↥(P ∩ Q))).homology 1))
    (hP : AtMost (H2 ↥P) m) (hQ : AtMost (H2 ↥Q) n) : AtMost (H2 X) (m+n) := by
  have := hP.finite
  have := hQ.finite
  have hs := CapCover.raw_onto P Q ho hp hc ht
  refine ⟨Module.Finite.of_surjective (CapCover.raw P Q) hs,
    (LinearMap.finrank_le_finrank_of_surjective hs).trans ?_⟩
  rw [Module.finrank_prod]
  exact Nat.add_le_add hP.rank hQ.rank

theorem bound (f : C(L,W)) (g : C(L,A)) {m n : ℕ}
    (ht : IsZero ((chains (TopCat.of L)).homology 1))
    (hW : AtMost (H2 W) m) (hA : AtMost (H2 A) n) :
    AtMost (H2 (D f g)) (m+n) :=
  openBound (openU f g) (openV f g) (union f g)
    (ht.of_iso (homologyIso (overlap f g) 1))
    (hW.transport (homologyIso (eU f g) 2)) (hA.transport (homologyIso (eV f g) 2))

theorem sphereH1 : IsZero ((chains (TopCat.of LensTower.S3)).homology 1) := by
  obtain ⟨_,_,c,_,_,_,hc,_⟩ := Mesh.smallSpheres_proved
  have : Fact (Module.finrank ℝ LensTower.V = 3 + 1) := ⟨LensTower.dimV⟩
  exact smallFirst 3 c (by decide) hc

theorem seamH1 : IsZero ((chains (TopCat.of FreePlug.Seams)).homology 1) :=
  CapCover.copies 3 1 sphereH1

end DoubleCyl
