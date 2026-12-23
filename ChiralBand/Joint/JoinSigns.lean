-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.AxesProduct
public import ChiralBand.Joint.BinaryPull
public import ChiralBand.Joint.HopfSurj
public import ChiralBand.Joint.ShuffleNonzero

@[expose] public section

/-! A rational normalization of the Hopf square and the two local signs.
The normalization does not assert primitivity over the integers. -/
noncomputable section
namespace Chiral.Join
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology
open FreePlug LensTower Pinch Relative Orient DoubleCyl LocalLift Detect
open scoped unitInterval

open Hopf LocalForm ShellRep

theorem normalized :
    ∃ (w : Cn S3 3) (hw : bd w = 0) (t : Cn ↥Proj.line 4) (ht : bd t = send hopf w)
      (φ : Dual (Cone hopf)), sqr (closedSector hopf w hw t ht) φ = 1 := by
  obtain ⟨φ,hφ⟩ := Binary.exists_nonzero
  obtain ⟨c,hc⟩ := Shuffle.nonzero _ hφ
  let u := push4 Binary.F c
  have h : sqr u φ ≠ 0 := by
    unfold u
    rw [← pull_sqr,Binary.pull_F Axes.dimPP]
    exact hc
  obtain ⟨w,hw,t,ht,e⟩ := HopfSurj.exists_sector ((sqr u φ)⁻¹ • u)
  refine ⟨w,hw,t,ht,φ,?_⟩
  rw [e]
  simp only [sqr,map_smul,LinearMap.smul_apply,smul_eq_mul]
  exact inv_mul_cancel₀ h

theorem hopf_nonzero : HopfNonzero := by
  obtain ⟨w,hw,t,ht,φ,h⟩ := normalized
  exact ⟨w,hw,t,ht,φ,h.trans_ne one_ne_zero⟩

theorem signs : LocalWitness := local_of_hopf hopf_nonzero

end Chiral.Join
