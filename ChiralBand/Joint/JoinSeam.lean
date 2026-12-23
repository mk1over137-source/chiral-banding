-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.JoinClass

@[expose] public section

noncomputable section
namespace Chiral.Join
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology
open FreePlug LensTower Pinch Relative Orient DoubleCyl LocalLift Detect
open scoped unitInterval

def diag (x : H3 S3) := ∑ i, pushThree (Hopf.leg i) x

theorem through {Y : Type} [TopologicalSpace Y] (f : Fin 3 → C(S3,Y)) (x : H3 S3) :
    pushThree (seams f) (diag x) = ∑ i, pushThree (f i) x := by
  rw [diag,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [push_comp]
  rfl

variable (z : Cn S3 3) (hz : bd z = 0) (s : Cn Seams 3) (hs : bd s = 0)

theorem left (e : value s hs = diag ((3:ℕ) • pushThree Power.mirror (value z hz))) :
    ∃ a : Cn Shell 4, bd a = send outer (send Van.quotient3 z) - send (seams inner) s := by
  rw [send_comp]
  apply match_of _ _ (pushed_closed _ _ hz) (pushed_closed _ _ hs)
  rw [move _ _ hz,move _ _ hs,e,through,Power.actual]

theorem right (x : H3 S3) (e : value s hs = diag x) :
    ∃ b : Cn Plane 4, bd b = send (seams face) s := by
  rw [bounds_iff _ (pushed_closed _ _ hs)]
  apply by_one
  change value (send (seams face) s) _ = 0
  rw [move _ _ hs,e,through,Fin.sum_univ_three]
  exact FreePlug.Projective.sum_zero x

end Chiral.Join
