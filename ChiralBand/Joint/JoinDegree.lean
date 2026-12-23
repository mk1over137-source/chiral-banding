-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.JoinPinch

@[expose] public section

noncomputable section
namespace Chiral.Join
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology
open FreePlug LensTower Pinch Relative Orient DoubleCyl LocalLift Detect
open scoped unitInterval

open Hopf LocalForm

theorem scale {X : Type} [TopologicalSpace X] (n : ℕ)
    (z w : Cn X 3) (hz : bd z = 0) (hw : bd w = 0)
    (e : value z hz = n • value w hw) :
    seamClass z hz = n • seamClass w hw := by
  rw [← Nat.cast_smul_eq_nsmul ℚ] at e ⊢
  exact by_one e

variable (z : Cn S3 3) (hz : bd z = 0) (w : Cn S3 3) (hw : bd w = 0)
  (t : Cn ↥Proj.line 4) (ht : bd t = send hopf w) (φ : Dual (Cone hopf))

theorem two (u : Cn Upper 4) (hu : bd u = send rim (send Van.quotient3 z))
    (e : pushThree Power.mirror (value z hz) = value w hw) :
    sqr (push4 toShell (closedSector rim (send Van.quotient3 z)
      (pushed_closed _ _ hz) u hu)) (Van.shell φ) =
        2 * sqr (closedSector hopf w hw t ht) φ := by
  rw [Van.upper_compare z hz]
  have q : value (send Van.doubleMap z) (pushed_closed _ _ hz) = (2:ℕ) • value w hw := by
    rw [move _ _ hz,Power.double_degree,LinearMap.smul_apply,e]
  rw [hopf_nsmul _ _ _ _ w hw t ht 2 (scale 2 _ _ _ _ q)]
  simp [sqr,two_smul,two_mul]

theorem three (s : Cn Seams 3) (hs : bd s = 0) (b : Cn Plane 4)
    (hb : bd b = send (seams face) s) (e : value s hs = diag ((3:ℕ) • value w hw)) :
    sqr (closedSector (seams face) s hs b hb) (pull collapse φ) =
      3 * sqr (closedSector hopf w hw t ht) φ := by
  rw [pull_sqr,collapse_sector]
  have q : value (send bound s) (pushed_closed _ _ hs) = (3:ℕ) • value w hw := by
    rw [move _ _ hs,e,diag,sum_degree]
  rw [hopf_nsmul _ _ _ _ w hw t ht 3 (scale 3 _ _ _ _ q)]
  simp only [sqr,map_nsmul,LinearMap.smul_apply,nsmul_eq_mul,Nat.cast_ofNat]

end Chiral.Join
