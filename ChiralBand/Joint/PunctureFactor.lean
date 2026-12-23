-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PiHandleCircle

@[expose] public section

/-! The circle retracts used for the two open subsets of the punctured lens. -/
noncomputable section
namespace Puncture
open CapHomology PiHandle

theorem avoid : ContractibleSpace ↥({1}ᶜ : Set Circle) := by
  let a : SphereCuts.unit ℂ := (1 : Circle)
  let : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  exact (SphereCuts.chart 1 a).contractibleSpace

theorem factor (X : Type) [TopologicalSpace X] [ContractibleSpace X] :
    ∃ f : C(Circle × X,S1), ∃ g : C(S1,Circle × X),
    (ContinuousMap.id _).Homotopic (g.comp f) := by
  obtain ⟨x,hx⟩ := id_nullhomotopic X
  let f : C(Circle × X,S1) :=
    ⟨fun p => roundCircle.symm p.1,roundCircle.symm.continuous.comp continuous_fst⟩
  let g : C(S1,Circle × X) :=
    ⟨fun p => (roundCircle p,x),roundCircle.continuous.prodMk continuous_const⟩
  refine ⟨f,g,?_⟩
  have e : g.comp f = (ContinuousMap.id Circle).prodMap (ContinuousMap.const X x) :=
    ContinuousMap.ext (fun p => Prod.ext (roundCircle.apply_symm_apply p.1) rfl)
  rw [e]
  exact (ContinuousMap.Homotopic.refl (ContinuousMap.id Circle)).prodMap hx

theorem contract (X : Type) [TopologicalSpace X] [ContractibleSpace X] :
    ∃ f : C(X,S1), ∃ g : C(S1,X), (ContinuousMap.id _).Homotopic (g.comp f) := by
  obtain ⟨x,hx⟩ := id_nullhomotopic X
  exact ⟨ContinuousMap.const _ (roundCircle.symm 1),ContinuousMap.const _ x,hx⟩

end Puncture
