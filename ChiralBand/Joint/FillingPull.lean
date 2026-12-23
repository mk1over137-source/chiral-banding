-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.DualTrace

@[expose] public section

/-!
# Moving the second filling to the common exterior

The matching of the marked tori transports the seam equation. The solid
torus and its parametrization in the second lens space stay fixed.
-/
noncomputable section
namespace Dual
open CapHomology (S1)
open scoped unitInterval

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {j : C(S1 × S1,X)} {k : C(S1 × S1,Y)}

def pullSecond (G : Filling standard (swap k)) (e : X ≃ₜ Y) (he : ∀ z, e (j z) = k z) :
    Filling standard (swap j) where
  i := G.i.comp ⟨e,e.continuous⟩
  a := G.a
  inj := G.inj.comp e.injective
  emb := G.emb
  cover := by
    intro y
    rcases G.cover y with ⟨x,hx⟩|h
    · left
      exact ⟨e.symm x,(congrArg G.i (e.apply_symm_apply x)).trans hx⟩
    · exact Or.inr h
  seam := by
    intro x s t r
    change G.i (e x) = _ ↔ x = j (t,s) ∧ r = 1
    rw [G.seam]
    change e x = k (t,s) ∧ r = 1 ↔ _
    rw [← he,e.injective.eq_iff]

theorem torus_injective {D : Polar} (F : Filling D j) : Function.Injective j := by
  rintro ⟨s,t⟩ ⟨s',t'⟩ h
  have eq := congrArg F.i h
  rw [F.along,F.along,F.emb.injective.eq_iff,Prod.mk.injEq,Prod.mk.injEq,D.eq] at eq
  exact Prod.ext (eq.1.2.2.resolve_left one_ne_zero) eq.2

end Dual
