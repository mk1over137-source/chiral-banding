-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.JoinDegree
public import ChiralBand.Joint.ShellGlue
public import ChiralBand.Joint.GlobalPair
public import ChiralBand.Joint.GlobalCriterion
public import ChiralBand.Joint.CapHomology
public import ChiralBand.Joint.SimplexTools
public import ChiralBand.Joint.CapTarget
public import ChiralBand.Joint.NaturalTransfer
public import ChiralBand.Joint.GlobalEval
public import ChiralBand.Joint.BordismCapExact
public import ChiralBand.Joint.BordismCap
public import ChiralBand.Joint.BordismDual
public import ChiralBand.Joint.BordismRelative
public import ChiralBand.Joint.BordismCapLinear
public import ChiralBand.Joint.BordismCapMap
public import ChiralBand.Joint.BordismSequence
public import ChiralBand.Joint.LowerChain
public import Mathlib

@[expose] public section

/-! If the Hopf cone has a class with nonzero square, then some local class has two nonzero
self-intersections of the same sign (`local_of_hopf`). No choice of an absolute orientation is needed. -/
noncomputable section
namespace Chiral.Join
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology
open FreePlug LensTower Pinch Relative Orient DoubleCyl LocalLift Detect
open scoped unitInterval

open Hopf LocalForm ShellRep

def HopfNonzero : Prop :=
  ∃ (w : Cn S3 3) (hw : bd w = 0) (t : Cn ↥Proj.line 4) (ht : bd t = send hopf w)
    (φ : Dual (Cone hopf)), sqr (closedSector hopf w hw t ht) φ ≠ 0

theorem local_of_hopf (h : HopfNonzero) : LocalWitness := by
  obtain ⟨w,hw,t,ht,φ,ne⟩ := h
  let z := send Power.mirror w
  have hz : bd z = 0 := pushed_closed _ _ hw
  have e : pushThree Power.mirror (value z hz) = value w hw := by
    unfold z
    rw [move _ _ hw,Power.mirror_twice]
  obtain ⟨s,hs,he⟩ := rep (diag ((3:ℕ) • value w hw))
  obtain ⟨a,ha⟩ := left z hz s hs (by rw [e,he])
  obtain ⟨b,hb⟩ := right s hs _ he
  let u := glue s a b
  have hu : bd u = send rim (send Van.quotient3 z) := glue_bounds _ s hs a ha b hb
  refine of_upper _ (pushed_closed Van.quotient3 z hz) u hu (Van.shell φ) (pull collapse φ) ?_
  rw [two z hz w hw t ht φ u hu e]
  unfold u
  rw [plane _ _ s hs a ha b hb,three w hw t ht φ s hs b hb he]
  nlinarith [sq_pos_of_ne_zero ne]

end Chiral.Join
