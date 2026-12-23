-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.LensTowerPull

@[expose] public section

/-! Proper cartesian squares of spaces. Fiberwise uniqueness identifies
the top source with an actual pullback. -/
noncomputable section
namespace GlueCover
open Set Topology LensTower

variable {L W L' W' : Type} [TopologicalSpace L] [TopologicalSpace W]
    [TopologicalSpace L'] [TopologicalSpace W']

structure Cartesian (f' : C(L',W')) (f : C(L,W)) (q : C(L',L)) (p : C(W',W)) : Prop where
  comm : ∀ z, f (q z) = p (f' z)
  fiber : ∀ x y, f x = p y → ∃! z, q z = x ∧ f' z = y

namespace Cartesian
variable {f' : C(L',W')} {f : C(L,W)} {q : C(L',L)} {p : C(W',W)}
    (h : Cartesian f' f q p)

def into : L' → Pull f p := fun z => ⟨(q z,f' z),h.comm z⟩

theorem continuous_into : Continuous h.into :=
  (q.continuous.prodMk f'.continuous).subtype_mk _

theorem bijective_into : Function.Bijective h.into := by
  constructor
  · intro a b e
    have eq : (q a,f' a) = (q b,f' b) := congrArg Subtype.val e
    exact (h.fiber (q b) (f' b) (h.comm b)).unique (Prod.mk.inj eq) ⟨rfl,rfl⟩
  · rintro ⟨⟨x,y⟩,hx⟩
    obtain ⟨z,⟨hz,hw⟩,_⟩ := h.fiber x y hx
    exact ⟨z,Subtype.ext (Prod.ext hz hw)⟩

def equiv [T2Space L] [T2Space W'] (hq : IsProperMap q) : L' ≃ₜ Pull f p :=
  (Equiv.ofBijective h.into h.bijective_into).toHomeomorphOfContinuousClosed
    h.continuous_into
    (isProperMap_of_comp_of_t2 h.continuous_into (Pull.proj_continuous f p) hq).isClosedMap

include h in
theorem covering [T2Space L] [T2Space W'] (hq : IsProperMap q) (hp : IsCoveringMap p) :
    IsCoveringMap q := (Pull.covering f hp).comp_homeomorph (h.equiv hq)

def fiberEquiv (x : L) : (q ⁻¹' {x}) ≃ (p ⁻¹' {f x}) :=
  Equiv.ofBijective (fun z : ↥(q ⁻¹' {x}) =>
    (⟨f' z.val,(h.comm z.val).symm.trans (congrArg f z.prop)⟩ : ↥(p ⁻¹' {f x}))) (by
    constructor
    · intro a b e
      exact Subtype.ext ((h.fiber x (f' b.val)
        ((congrArg f (show q b.val = x from b.prop)).symm.trans (h.comm b.val))).unique
          ⟨a.prop,congrArg Subtype.val e⟩ ⟨b.prop,rfl⟩)
    · intro y
      obtain ⟨z,⟨hz,hw⟩,_⟩ := h.fiber x y.val (show p y.val = f x from y.prop).symm
      exact ⟨⟨z,hz⟩,Subtype.ext hw⟩)

include h in
theorem degree (n : ℕ) (hp : ∀ y, Nat.card (p ⁻¹' {y}) = n) (x : L) :
    Nat.card (q ⁻¹' {x}) = n :=
  (Nat.card_congr (h.fiberEquiv x)).trans (hp _)

end Cartesian
end GlueCover
