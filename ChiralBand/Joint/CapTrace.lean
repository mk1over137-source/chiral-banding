-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.TorusTarget
public import ChiralBand.Joint.FilledCompact
public import ChiralBand.Joint.GlueCoverBase

@[expose] public section

/-! The two markings use a single cyclic cover of the trace. -/
noncomputable section
namespace Chiral.Cap
open Topology CapHomology CapHomology.RealHandle LensTower LensTower.Cyclic GlueCover

def lens : C(L3,L9) := ⟨LensTower.project,quotientProject.continuous⟩

variable (T : TwoEnded) {b : T.W} (χ : FundamentalGroup T.W b →* Deck)

def drop : C(Total χ,T.W) := ⟨pr χ,continuous_pr χ⟩
def bottom (i : Fin 2) : C(L9,T.W) := (T.A (decide (i = 1))).incoming

theorem liftEnd (hs : Function.Surjective χ) (i : Fin 2) :
    ∃ a : C(L3,Total χ), Cartesian a (bottom T i) lens (drop T χ) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty L9)
  obtain ⟨e,he⟩ := Cyclic.lensRestriction χ (HandleChart.charts (T.A false)) hs
    (bottom T i) x ((T.A (decide (i = 1))).endOnto x)
  let a : C(L3,Total χ) := ⟨fun z => (e z).val.2,
    continuous_snd.comp (continuous_subtypeVal.comp e.continuous)⟩
  have fst (z : L3) : (e z).val.1 = lens z := congrFun he z
  refine ⟨a,fun z => ?_,fun v w eq => ?_⟩
  · exact (congrArg (bottom T i) (fst z)).symm.trans (e z).prop
  · let y : Pull (bottom T i) (pr χ) := ⟨(v,w),eq⟩
    refine ⟨e.symm y,⟨?_,?_⟩,?_⟩
    · rw [← fst,e.apply_symm_apply]
    · change (e (e.symm y)).val.2 = _
      rw [e.apply_symm_apply]
    · rintro z ⟨hz,ha⟩
      exact e.injective (by
        rw [e.apply_symm_apply]
        exact Subtype.ext (Prod.ext ((fst z).trans hz) ha))

theorem topCompact [CompactSpace T.W] : CompactSpace (Total χ) :=
  Filling.compactFiniteCover (HandleChart.cyclicCover (T.A false) χ)
    (fun y => Set.finite_coe_iff.mp (Nat.finite_of_card_ne_zero (by rw [Cyclic.degree]; decide)))

theorem topHaus [T2Space T.W] : T2Space (Total χ) := by
  let p := pr χ
  have hp : IsCoveringMap p := HandleChart.cyclicCover (T.A false) χ
  constructor
  intro a b' h
  by_cases he : p a = p b'
  · exact hp.isSeparatedMap a b' he h
  · obtain ⟨U,V,hu,hv,ha,hb,hd⟩ := t2_separation he
    exact ⟨p ⁻¹' U,p ⁻¹' V,hu.preimage hp.continuous,hv.preimage hp.continuous,
      ha,hb,hd.preimage _⟩

theorem traceCompact (R : SmoothData) : CompactSpace R.surgery.trace.W :=
  Ordinary.compact R.surgery.F.a

theorem traceHaus (R : SmoothData) : T2Space R.surgery.trace.W := R.surgery.haus

end Chiral.Cap
