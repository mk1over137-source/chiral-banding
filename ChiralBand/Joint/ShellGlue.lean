-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.ShellTest
public import ChiralBand.Joint.BranchSigned

@[expose] public section

/-! The relative sign is the only sign needed. Reversing the global
class reverses both entries, for every character at once. -/
noncomputable section
namespace Chiral.ShellRep
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CapHomology hiding Deck
open Pinch FreePlug LensTower Relative DoubleCyl LocalForm Calibration
open Cap LensTower.Cyclic Orient

def concordant (v : H4 (Cone lowRim)) (a : Dual ShellCone) (p : Dual PlaneCone) : Prop :=
  0 < localSquare v (pull toShell a) * localSquare v (pull toPlane p)

theorem signed (R : SmoothData) (u : H4 (Cap.Base R)) (v : H4 (Cone lowRim))
    (e : ∀ i, push4 (basePinch R i) u = v) (a : Dual ShellCone) (p : Dual PlaneCone)
    (k : concordant v a p) :
    ∃ (w : H4 (Cap.Base R)) (d : Directions), (w = u ∨ w = -u) ∧
      ∀ (b : R.surgery.trace.W) (χ : FundamentalGroup R.surgery.trace.W b →* Deck)
        (hs : Function.Surjective χ), ∀ i, tests (piece R χ hs w i) d := by
  obtain ⟨h,ne⟩ := generator
  rcases mul_pos_iff.mp k with pos | neg
  · exact ⟨u,pair h a p,Or.inl rfl,fun _ χ hs => (one_cap R χ hs u v e ne a p).mpr pos⟩
  have en (i : Fin 2) : push4 (basePinch R i) (-u) = -v := by rw [map_neg,e]
  refine ⟨-u,pair h a p,Or.inr rfl,fun _ χ hs => (one_cap R χ hs (-u) (-v) en ne a p).mpr ?_⟩
  rw [local_neg,local_neg]
  exact ⟨neg_pos.mpr neg.1,neg_pos.mpr neg.2⟩

def LocalWitness : Prop :=
  ∃ (z : Cn L9 3) (hz : bd z = 0) (t : Cn Lower 4) (ht : bd t = send lowRim z)
    (a : Dual ShellCone) (p : Dual PlaneCone), concordant (closedSector lowRim z hz t ht) a p

theorem oriented (R : SmoothData)
    (w : LocalWitness) :
    ∃ (u : H4 (Cap.Base R)) (d : Directions),
      (∀ i, push4 (basePinch R i) u = push4 (basePinch R 0) u) ∧
      ∀ (b : R.surgery.trace.W) (χ : FundamentalGroup R.surgery.trace.W b →* Deck)
        (hs : Function.Surjective χ), ∀ i, tests (piece R χ hs u i) d := by
  obtain ⟨z,hz,t,ht,a,p,k⟩ := w
  obtain ⟨u,e,_⟩ := Branch.glued_caps R z hz t ht
  obtain ⟨u',d,sign,tests⟩ := signed R u _ e a p k
  refine ⟨u',d,fun i => ?_,tests⟩
  rcases sign with rfl | rfl
  · rw [e,e]
  · rw [map_neg,map_neg,e,e]

end Chiral.ShellRep
