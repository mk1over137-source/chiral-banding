-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.VanRuling
public import ChiralBand.Joint.VanDouble
public import ChiralBand.Joint.HopfPBack

@[expose] public section

/-! At the outer lens boundary, pulling back along the ordinary
three-sphere quotient gives the Hopf map of a squared and a conjugated
coordinate. The equality holds on both coordinate axes as well. -/
noncomputable section
namespace FreePlug.Van
open LensTower
open scoped ComplexConjugate unitInterval
open Detect Chiral.Pinch Chiral.Pinch.Hopf

theorem scale_outer (x : S3) : scale (rawOuter x) = 0 := by
  have h := cubic (rawOuter x)
  simpa [c,rawOuter] using h

theorem ruling_outer (x : S3) : ruling (outer (q3 x)) = hopf (doubleMap x) := by
  rw [outer_q3]
  change image (rawOuter x) = hopf (Detect.back (rawDouble x))
  rw [hopf_back]
  rcases cover (rawOuter x) with h | h
  · rw [image_first _ h,point_eq_iff,diff,scale_outer,sub_zero]
    change co x 0 ^ 3 * conj (co x 1) = co x 0 ^ 2 * (co x 0 * conj (co x 1))
    ring
  · rw [image_last _ h,point_eq_iff,quad,scale_outer,second,
      show c (rawOuter x) = 1 from cutoff_one,Complex.ofReal_one]
    change ((co x 0 * conj (co x 1)) ^ 2 + 0 * (co x 0 * conj (co x 1)) + 0 ^ 2) *
      conj (co x 1) = co x 0 ^ 2 * (1 * conj (co x 1) ^ 3)
    ring

end FreePlug.Van
