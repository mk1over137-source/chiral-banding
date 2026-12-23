-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.GlueCoverBase

@[expose] public section

/-! Restricting a proper map to a pullback over one piece of an open cover. -/
noncomputable section
namespace GlueCover
open Set Topology LensTower

variable {L W L' W' : Type} [TopologicalSpace L] [TopologicalSpace W]
    [TopologicalSpace L'] [TopologicalSpace W']
variable {q : C(L',L)} {p : C(W',W)} {s : Set L} {s' : Set L'}
    {f : C(↥s,W)} {f' : C(↥s',W')}

def cut (q : C(L',L)) (s : Set L) : C(↥(q ⁻¹' s),↥s) :=
  ⟨s.restrictPreimage q,(q.continuous.comp continuous_subtypeVal).subtype_mk _⟩

def along (e : q ⁻¹' s = s') (f' : C(↥s',W')) : C(↥(q ⁻¹' s),W') :=
  ⟨fun z => f' ⟨z.val,e ▸ z.prop⟩,f'.continuous.comp (continuous_subtypeVal.subtype_mk _)⟩

theorem cartOn (e : q ⁻¹' s = s')
    (comm : ∀ z : ↥s', ∀ hz : q z.val ∈ s, f ⟨q z.val,hz⟩ = p (f' z))
    (fiber : ∀ x (hx : x ∈ s) y, f ⟨x,hx⟩ = p y →
      ∃! z : ↥s', q z.val = x ∧ f' z = y) :
    Cartesian (along e f') f (cut q s) p := by
  subst s'
  constructor
  · exact fun z => comm z z.prop
  · rintro ⟨x,hx⟩ y hy
    obtain ⟨z,⟨ez,fy⟩,hz⟩ := fiber x hx y hy
    refine ⟨z,⟨Subtype.ext ez,fy⟩,?_⟩
    exact fun u hu => hz u ⟨congrArg Subtype.val hu.1,hu.2⟩

theorem coverOn [CompactSpace L'] [T2Space L] [T2Space W'] {a : C(↥(q ⁻¹' s),W')}
    (H : Cartesian a f (cut q s) p) (hs : IsOpen s) (hp : IsCoveringMap p) :
    IsCoveringMapOn q s :=
  IsCoveringMapOn.of_isCoveringMap_restrictPreimage s hs (hs.preimage q.continuous)
    (H.covering (q.continuous.isProperMap.restrictPreimage s) hp)

def cutEquiv (q : C(L',L)) (x : L) (hx : x ∈ s) :
    (q ⁻¹' {x}) ≃ (cut q s ⁻¹' {⟨x,hx⟩}) where
  toFun z := ⟨⟨z.val,show q z.val ∈ s from (show q z.val = x from z.prop).symm ▸ hx⟩,Subtype.ext z.prop⟩
  invFun z := ⟨z.val.val,congrArg Subtype.val
    (show cut q s z.val = ⟨x,hx⟩ from z.prop)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem degreeOn {a : C(↥(q ⁻¹' s),W')} (H : Cartesian a f (cut q s) p) (n : ℕ)
    (hp : ∀ y, Nat.card (p ⁻¹' {y}) = n) (x : L) (hx : x ∈ s) :
    Nat.card (q ⁻¹' {x}) = n :=
  (Nat.card_congr (cutEquiv q x hx)).trans (H.degree n hp ⟨x,hx⟩)

end GlueCover
