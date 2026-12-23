-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.FaceLift
public import ChiralBand.Joint.ShellIrrep

@[expose] public section

/-! The sum of the three maps on H₃ induced by the face parametrizations is zero. -/
noncomputable section
namespace FreePlug.Projective
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology
open PlanePatch LensTower Chiral.Orient

theorem sum_zero (x : H3 S3) : edge 0 x + edge 1 x + edge 2 x = 0 := by
  have e₁ : action (edge 1 x) = edge 2 x := congrArg (fun f => f.hom x) (step 1)
  have e₂ : action (edge 2 x) = edge 0 x := congrArg (fun f => f.hom x) (step 2)
  by_cases h : edge 1 x = edge 2 x
  · have z := separate x x h
    rw [← e₂,← h,z]
    simp
  have := rank_bound.finite
  have hm : ∃ y, action.hom y ≠ y := ⟨edge 1 x,fun k => h (k.symm.trans e₁)⟩
  have t := (Chiral.ShellRep.cyclotomic action.hom rank_bound.rank period hm).2 (edge 1 x)
  change edge 1 x + action (edge 1 x) + action (action (edge 1 x)) = 0 at t
  rw [e₁,e₂] at t
  rw [add_assoc,add_comm]
  exact t

end FreePlug.Projective
