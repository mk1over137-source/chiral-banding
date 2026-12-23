-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.LocalLiftNatural
public import ChiralBand.Joint.ShellGlue

@[expose] public section

/-! Projecting a fourth class from the upper cone to the lower cone keeps its two rational
self-pairings (`projected_square`, `concordant_iff`). So a relative cycle in the upper cap
whose two self-pairings have the same sign gives a `LocalWitness` (`of_upper`). -/
noncomputable section
namespace Chiral.LocalLift
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CapHomology Pinch Relative Orient DoubleCyl
open scoped unitInterval

open Cap FreePlug ShellRep LocalForm LensTower

theorem projected_square (v : H4 (Cone rim)) (a : Dual (Cone rim)) :
    localSquare (push4 coneProjection v) a = sqr v a := by
  rw [localSquare,← pull_sqr]
  exact congrArg (sqr v) (pull_coneDescend a)

theorem concordant_iff (v : H4 (Cone rim)) (a : Dual ShellCone) (p : Dual PlaneCone) :
    concordant (push4 coneProjection v) a p ↔
      0 < sqr (push4 toShell v) a * sqr (push4 toPlane v) p := by
  rw [concordant,projected_square,projected_square,pull_sqr,pull_sqr]

theorem of_upper (z : Cn L3 3) (hz : bd z = 0) (t : Cn Upper 4) (ht : bd t = send rim z)
    (a : Dual ShellCone) (p : Dual PlaneCone)
    (k : 0 < sqr (push4 toShell (closedSector rim z hz t ht)) a *
      sqr (push4 toPlane (closedSector rim z hz t ht)) p) :
    LocalWitness := by
  refine ⟨send lens z,pushed_closed lens z hz,send FreePlug.π t,pushed_bounds capSquare z t ht,a,p,?_⟩
  rw [← sector_natural capSquare z hz t ht]
  exact (concordant_iff _ a p).mpr k
end Chiral.LocalLift
