-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PinchGlue
public import ChiralBand.Joint.PinchMono

@[expose] public section

/-! Coning off a rational homology sphere preserves H₂. In particular,
the cone projection is an H₂ isomorphism even at its exceptional fibre. -/
noncomputable section
namespace Chiral.Pinch
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology
open Chiral.Calibration DoubleCyl

variable {L W A : Type} [TopologicalSpace L] [TopologicalSpace W] [TopologicalSpace A]
  (f : C(L,W)) (g : C(L,A))

def joint : H2 W × H2 A →ₗ[ℚ] H2 (D f g) :=
  (induced (leftIn f g)).coprod (induced (rightIn f g))

theorem joint_bijective (h : EndVanishing (chains (TopCat.of L))) :
    Function.Bijective (joint f g) := by
  constructor
  · have hm := raw_inj (U f g) (V f g)
      (OpenCover.mono_all _ _ 2 (openU f g) (openV f g) (union f g))
      (h.h₂.of_iso (homologyIso (overlap f g) 2))
    let e := (homologyIso (eU f g) 2).toLinearEquiv.symm.prodCongr
      (homologyIso (eV f g) 2).toLinearEquiv.symm
    have he : joint f g = (CapCover.raw (U f g) (V f g)).comp e.toLinearMap := by
      apply LinearMap.ext
      rintro ⟨x,y⟩
      change _ = induced (inclusion (U f g)) (induced (sectionU f g) x) +
        induced (inclusion (V f g)) (induced (sectionV f g) y)
      rw [induced_comp,induced_comp]
      rfl
    rw [he]
    exact hm.comp e.injective
  · intro x
    obtain ⟨w,a,ha⟩ := split_images f g h.h₁ x
    exact ⟨(w,a),ha⟩

abbrev includeCap := rightIn (pt L) g

theorem includeCap_bijective (h : EndVanishing (chains (TopCat.of L))) :
    Function.Bijective (induced (includeCap g)) := by
  have hj := joint_bijective (pt L) g h
  have hz : induced (leftIn (pt L) g) = 0 := Relative.push_const_zero Unit (vertex g)
  have e (x : H2 Unit) (y : H2 A) :
      joint (pt L) g (x,y) = induced (includeCap g) y := by
    rw [joint,LinearMap.coprod_apply,hz,LinearMap.zero_apply,zero_add]
  constructor
  · intro a b hab
    have h' := hj.injective (show joint (pt L) g (0,a) = joint (pt L) g (0,b) by
      rw [e,e,hab])
    exact (Prod.mk.inj h').2
  · intro x
    obtain ⟨⟨s,y⟩,hy⟩ := hj.surjective x
    exact ⟨y,(e s y).symm.trans hy⟩

def includeCapIso (h : EndVanishing (chains (TopCat.of L))) :
    H2 A ≃ₗ[ℚ] H2 (Cone g) :=
  LinearEquiv.ofBijective _ (includeCap_bijective g h)

end Chiral.Pinch

namespace Chiral.Cap
open CapHomology FreePlug LensTower DoubleCyl Pinch Relative

def coneIso : H2 (Cone rim) ≃ₗ[ℚ] H2 (Cone lowRim) :=
  (includeCapIso rim Mesh.lens_three).symm.trans
    (upperLower.trans (includeCapIso lowRim Mesh.lens_nine))

theorem coneIso_apply (x : H2 (Cone rim)) :
    coneIso x = FundamentalPair.push coneProjection x := by
  obtain ⟨y,rfl⟩ := (includeCapIso rim Mesh.lens_three).surjective x
  unfold coneIso
  rw [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,LinearEquiv.trans_apply]
  change induced (includeCap lowRim) (induced FreePlug.π y) =
    induced coneProjection (induced (includeCap rim) y)
  rw [induced_comp,induced_comp]
  rfl

end Chiral.Cap
