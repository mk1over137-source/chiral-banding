-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.DoubleRestrict

@[expose] public section

/-! Extending a lift along the interval factor of a cylinder. No assumption
on connectivity of the target cover is required. -/
noncomputable section
namespace CylinderLift
open Topology Set
open scoped unitInterval
variable {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B]

theorem iso (p : C(X,B)) (q : C(Y,B)) (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (two : ∀ b, Nat.card (p ⁻¹' {b}) = 2) (two' : ∀ b, Nat.card (q ⁻¹' {b}) = 2)
    (f : C(X,Y)) (H : C(I × X,B)) (h₀ : ∀ x, H (0,x) = q (f x))
    (h₁ : ∀ x, H (1,x) = p x) (h : ∀ x y, p x = p y → ∀ t, H (t,x) = H (t,y))
    (sep : ∀ x y, p x = p y → f x = f y → x = y) :
    ∃ E : X ≃ₜ Y, ∀ x, q (E x) = p x := by
  let L := hq.liftHomotopy H f h₀
  have hl (t : I) (x : X) : q (L (t,x)) = H (t,x) :=
    congrFun (hq.liftHomotopy_lifts H f h₀) (t,x)
  let g : C(X,Y) := ⟨fun x ↦ L (1,x),by fun_prop⟩
  have hg (x : X) : q (g x) = p x := (hl _ x).trans (h₁ x)
  have he : q ∘ g = p := funext hg
  have hi : Function.Injective g := by
    intro x y e
    have hp' : p x = p y := (hg x).symm.trans ((congrArg q e).trans (hg y))
    have eq : (fun t : I ↦ L (t,x)) = fun t : I ↦ L (t,y) := by
      refine hq.eq_of_comp_eq (g₁ := fun t : I ↦ L (t,x)) (g₂ := fun t : I ↦ L (t,y)) (L.continuous.comp (continuous_id.prodMk continuous_const)) (L.continuous.comp (continuous_id.prodMk continuous_const)) ?_ 1 e
      exact funext fun t ↦ (hl t x).trans ((h x y hp' t).trans (hl t y).symm)
    apply sep x y hp'
    exact (hq.liftHomotopy_zero H f h₀ x).symm.trans
      ((congrFun eq 0).trans (hq.liftHomotopy_zero H f h₀ y))
  have hs : Function.Surjective g := by
    intro y
    let k : ↥(p ⁻¹' {q y}) → ↥(q ⁻¹' {q y}) :=
      fun x ↦ ⟨g x.val,(hg x.val).trans x.property⟩
    have hk : Function.Injective k := fun _ _ e ↦ Subtype.ext (hi (congrArg Subtype.val e))
    have : Finite ↥(q ⁻¹' {q y}) :=
      (Nat.card_pos_iff.mp (show 0 < Nat.card ↥(q ⁻¹' {q y}) by rw [two']; decide)).2
    have sur := ((Nat.bijective_iff_injective_and_card k).mpr ⟨hk,(two _).trans (two' _).symm⟩).2
    obtain ⟨v,hv⟩ := sur ⟨y,rfl⟩
    exact ⟨v.val,congrArg Subtype.val hv⟩
  have loc : IsLocalHomeomorph (q ∘ g) := he.symm ▸ hp.isLocalHomeomorph
  have op := (loc.of_comp hq.isLocalHomeomorph g.continuous).isOpenMap
  exact ⟨(Equiv.ofBijective g ⟨hi,hs⟩).toHomeomorphOfContinuousOpen g.continuous op,hg⟩
end CylinderLift
