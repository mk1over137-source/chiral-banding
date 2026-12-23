-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.RadialCover
public import ChiralBand.Joint.NaturalH4
public import ChiralBand.Joint.PinchRep
public import ChiralBand.Joint.PinchCap

@[expose] public section

/-! Orthogonality of the two pinch pullbacks on every rational 4-class.
No manifold or orientability hypothesis is used. -/
noncomputable section
namespace Chiral.Relative
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology

variable {B Y Z : Type} [TopologicalSpace B] [TopologicalSpace Y] [TopologicalSpace Z]

theorem orthogonal (f : C(B,Y)) (g : C(B,Z)) (p : Y) (q : Z) (U V : Set B)
    (hU : IsOpen U) (hV : IsOpen V) (cov : U ∪ V = Set.univ)
    (hf : ∀ x ∈ U, f x = p) (hg : ∀ x ∈ V, g x = q)
    (a : H4 B) (φ : Module.Dual ℚ (H2 Y)) (ψ : Module.Dual ℚ (H2 Z)) :
    (FundamentalPair.push g).dualMap ψ
      (capH4 B a ((FundamentalPair.push f).dualMap φ)) = 0 := by
  obtain ⟨t,ht,rfl⟩ := exists_class4 a
  obtain ⟨u,v,w,hw⟩ := Mesh.Radial.split U V 4 hU hV cov t ht
  let s := u ≫ Mesh.Radial.incl 4 U + v ≫ Mesh.Radial.incl 4 V
  let K := chains (TopCat.of B)
  have eq : w ≫ K.d 5 4 = s - t := hw.symm
  have hs : s ≫ K.d 4 3 = 0 := by
    rw [← sub_add_cancel s t,← eq,Preadditive.add_comp,
      Category.assoc,d_comp_d,Limits.comp_zero,ht,zero_add]
  rw [capH4_class4,← capMap_congr s hs t ht w eq]
  exact capMap_mixed s hs f g p q U V hf hg u v rfl φ ψ

end Chiral.Relative

namespace Chiral.Pinch
open CapHomology Relative DoubleCyl GlueCover
variable {L W A : Type} [TopologicalSpace L] [TopologicalSpace W] [TopologicalSpace A]
  (f : C(Fin 2 × L,W)) (g : C(L,A))

theorem separated {i j : Fin 2} (h : i ≠ j) (a : H4 (D f (two g)))
    (φ ψ : Module.Dual ℚ (H2 (Cone g))) :
    (FundamentalPair.push (pinch f g j)).dualMap ψ
      (capH4 _ a ((FundamentalPair.push (pinch f g i)).dualMap φ)) = 0 :=
  orthogonal (pinch f g i) (pinch f g j) (vertex g) (vertex g) (off f g i) (off f g j)
    (open_off f g i) (open_off f g j) (off_cover f g i j h)
    (fun _ h => pinch_off f g i h) (fun _ h => pinch_off f g j h) a φ ψ

end Chiral.Pinch
