-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PlugCover
public import ChiralBand.Joint.CapTrace

@[expose] public section

noncomputable section
namespace Chiral.Cap
open Topology LensTower FreePlug GlueCover

def lowRim : C(L9,Lower) := by
  let f : L9 → Lower := Quotient.lift (fun x => FreePlug.π (rim (q3 x))) (by
    intro x y h
    obtain ⟨g,rfl⟩ := (show ∃ g : G, g • y = x from h)
    exact FreePlug.orbit g (q3 y))
  exact ⟨f,covering9.toIsQuotientMap.continuous_iff.mpr
    (FreePlug.π.continuous.comp (rim.continuous.comp covering3.toIsQuotientMap.continuous))⟩

theorem capComm (x : L3) : lowRim (lens x) = FreePlug.π (rim x) := by
  obtain ⟨z,rfl⟩ := covering3.toIsQuotientMap.surjective x
  rfl

theorem capSquare : Cartesian rim lowRim lens FreePlug.π where
  comm := capComm
  fiber x y e := by
    let f : (lens ⁻¹' {x}) → (FreePlug.π ⁻¹' {lowRim x}) :=
      fun z => ⟨rim z.val,(capComm z.val).symm.trans (congrArg lowRim z.prop)⟩
    have hx : Nat.card (lens ⁻¹' {x}) = 3 := degree3 x
    have hy := FreePlug.degree (lowRim x)
    have := Nat.finite_of_card_ne_zero (show Nat.card (lens ⁻¹' {x}) ≠ 0 by rw [hx]; decide)
    have := Nat.finite_of_card_ne_zero
      (show Nat.card (FreePlug.π ⁻¹' {lowRim x}) ≠ 0 by rw [hy]; decide)
    have bij := (Nat.bijective_iff_injective_and_card f).mpr
      ⟨fun _ _ h => Subtype.ext (rim_inj (congrArg Subtype.val h)),hx.trans hy.symm⟩
    obtain ⟨a,h⟩ := bij.surjective ⟨y,e.symm⟩
    have ha : rim a.val = y := congrArg Subtype.val h
    exact ⟨a.val,⟨a.prop,ha⟩,fun _ hz => rim_inj (hz.2.trans ha.symm)⟩

end Chiral.Cap
