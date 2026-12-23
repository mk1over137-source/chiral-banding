-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.LensTowerPull

@[expose] public section

/-!
# Comparing the monodromies of double covers

On a fiber of size two the action on one point detects the permutation.
Dividing the two resulting characters reduces agreement to triviality on
the specified test loops.
-/
noncomputable section
namespace DoubleWeight

open scoped Classical in
/-- The nonidentity permutation is sent to the nontrivial residue mod two. -/
def weight {A : Type} (x : A) (c : Nat.card A = 2) :
    Equiv.Perm A →* Multiplicative (ZMod 2) where
  toFun f := if f x = x then 1 else Multiplicative.ofAdd 1
  map_one' := by simp
  map_mul' f g := by
    rw [Equiv.Perm.mul_apply]
    by_cases hg : g x = x
    · simp [hg]
    by_cases hf : f x = x
    · have h : f (g x) ≠ x := fun e ↦ hg (f.injective (e.trans hf.symm))
      simp [hf,hg,h]
    have h : f (g x) = x := by
      by_contra ne
      exact hg (f.injective (((Nat.card_eq_two_iff' x).mp c).unique ne hf))
    rw [ite_eq_left h, ite_eq_right hf, ite_eq_right hg]
    decide

theorem weight_eq {A C : Type} (x : A) (y : C) (cx : Nat.card A = 2)
    (cy : Nat.card C = 2) (f : Equiv.Perm A) (g : Equiv.Perm C) :
    weight x cx f = weight y cy g ↔ (f x = x ↔ g y = y) := by
  classical
  change (if f x = x then 1 else Multiplicative.ofAdd (1 : ZMod 2)) =
    (if g y = y then 1 else Multiplicative.ofAdd 1) ↔ _
  have ne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
  by_cases hf : f x = x <;> by_cases hg : g y = y <;> simp [hf,hg,ne,ne.symm]

theorem matching {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace B] (p : X → B) (q : Y → B) (hp : IsCoveringMap p)
    (hq : IsCoveringMap q) (b : B) (x : p ⁻¹' {b}) (y : q ⁻¹' {b})
    (cx : Nat.card (p ⁻¹' {b}) = 2) (cy : Nat.card (q ⁻¹' {b}) = 2)
    (S : Set (FundamentalGroup B b))
    (detect : ∀ f : FundamentalGroup B b →* Multiplicative (ZMod 2),
      (∀ γ ∈ S, f γ = 1) → ∀ γ, f γ = 1)
    (test : ∀ γ ∈ S, hp.monodromy γ.toPath x = x ↔ hq.monodromy γ.toPath y = y) :
    ∀ γ : FundamentalGroup B b, hp.monodromy γ.toPath x = x ↔ hq.monodromy γ.toPath y = y := by
  let f := (weight x cx).comp (hp.monodromyPerm b)
  let g := (weight y cy).comp (hq.monodromyPerm b)
  have agree (γ : FundamentalGroup B b) : (f / g) γ = 1 ↔
      (hp.monodromy γ.toPath x = x ↔ hq.monodromy γ.toPath y = y) := by
    rw [MonoidHom.div_apply, div_eq_one]
    exact weight_eq x y cx cy (hp.monodromyPerm b γ) (hq.monodromyPerm b γ)
  have h := detect (f / g) fun γ hγ ↦ (agree γ).mpr (test γ hγ)
  exact fun γ ↦ (agree γ).mp (h γ)

end DoubleWeight
