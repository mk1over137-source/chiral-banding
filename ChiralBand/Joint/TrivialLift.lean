-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.CapHomologyCircle
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

/-!
# Sheets above a contractible handle

A nullhomotopy of the inclusion of a subset suffices to split the cover
over it. In particular the same contraction splits the cover over the
whole handle and over its intersection with the complement.
-/
namespace TrivialLift
open scoped unitInterval
variable {W E : Type} [TopologicalSpace W] [TopologicalSpace E] {p : E → W}

/-- Transport to the endpoint of a nullhomotopy, with inverse given by
transport in the opposite direction. -/
theorem overSubset (hp : IsCoveringMap p)
    (B : Set W) (w : W) (H : C(I × B, W))
    (h₀ : ∀ b, H (0, b) = b.val) (h₁ : ∀ b, H (1, b) = w) :
    Nonempty (↥(p ⁻¹' B) ≃ₜ (↥(p ⁻¹' {w}) × ↥B)) := by
  let q : C(↥(p ⁻¹' B), ↥B) := ⟨B.restrictPreimage p, hp.continuous.restrictPreimage⟩
  let A : C(I × ↥(p ⁻¹' B), W) := ⟨fun z ↦ H (z.1, q z.2), by fun_prop⟩
  let a : C(↥(p ⁻¹' B), E) := ⟨Subtype.val, continuous_subtypeVal⟩
  have ha (x) : A (0, x) = p (a x) := h₀ (q x)
  let F := hp.liftHomotopy A a ha
  have hf (t x) : p (F (t, x)) = H (t, q x) :=
    congrFun (hp.liftHomotopy_lifts A a ha) (t, x)
  have hf₀ (x) : F (0, x) = x.val := hp.liftHomotopy_zero A a ha x
  let R : C(I × (↥(p ⁻¹' {w}) × ↥B), W) :=
    ⟨fun z ↦ H (σ z.1, z.2.2), by fun_prop⟩
  let r : C(↥(p ⁻¹' {w}) × ↥B, E) := ⟨fun y ↦ y.1.val, by fun_prop⟩
  have hr (y) : R (0, y) = p (r y) := by
    change H (σ 0, y.2) = p y.1.val
    rw [unitInterval.symm_zero, h₁]
    exact y.1.property.symm
  let G := hp.liftHomotopy R r hr
  have hg (t y) : p (G (t, y)) = H (σ t, y.2) :=
    congrFun (hp.liftHomotopy_lifts R r hr) (t, y)
  have hg₀ (y) : G (0, y) = y.1.val := hp.liftHomotopy_zero R r hr y
  have hg₁ (y) : p (G (1, y)) = y.2.val := by
    rw [hg, unitInterval.symm_one, h₀]
  have inverse (x : ↥(p ⁻¹' B)) (y : ↥(p ⁻¹' {w}) × ↥B) (eq : q x = y.2) :
      F (1, x) = y.1.val ↔ G (1, y) = x.val := by
    have uniq := hp.eq_of_comp_eq
      (g₁ := fun t : I ↦ F (t, x)) (g₂ := fun t : I ↦ G (σ t, y))
      (by fun_prop) (by fun_prop) (by
        funext t
        rw [Function.comp_apply, Function.comp_apply, hf, hg, unitInterval.symm_symm, eq])
    constructor
    · intro h
      have e := congrFun (uniq 1 (by rw [unitInterval.symm_one, hg₀, h])) 0
      rw [hf₀, unitInterval.symm_zero] at e
      exact e.symm
    · intro h
      have e := congrFun (uniq 0 (by rw [unitInterval.symm_zero, hf₀, h])) 1
      rw [unitInterval.symm_one, hg₀] at e
      exact e
  let f : ↥(p ⁻¹' B) → ↥(p ⁻¹' {w}) × ↥B :=
    fun x ↦ (⟨F (1, x), (hf 1 x).trans (h₁ (q x))⟩, q x)
  let g : ↥(p ⁻¹' {w}) × ↥B → ↥(p ⁻¹' B) :=
    fun y ↦ ⟨G (1, y), show p (G (1, y)) ∈ B by rw [hg₁]; exact y.2.property⟩
  refine ⟨{ toFun := f, invFun := g, left_inv := ?_, right_inv := ?_,
            continuous_toFun := ?_, continuous_invFun := ?_ }⟩
  · intro x
    exact Subtype.ext ((inverse x (f x) rfl).mp rfl)
  · intro y
    have e : q (g y) = y.2 := Subtype.ext (hg₁ y)
    exact Prod.ext (Subtype.ext ((inverse (g y) y e).mpr rfl)) e
  · unfold f
    fun_prop
  · unfold g
    fun_prop

/-- A three-sheeted cover splits on every subset of a contractible set. -/
theorem threeSheets (hp : IsCoveringMap p) (hd : ∀ w, Nat.card (p ⁻¹' {w}) = 3)
    {B V : Set W} (hv : ContractibleSpace ↥V) (h : B ⊆ V) :
    Nonempty (↥(p ⁻¹' B) ≃ₜ (Fin 3 × ↥B)) := by
  obtain ⟨w, ⟨H⟩⟩ := id_nullhomotopic ↥V
  let i : C(↥B, ↥V) := ⟨Set.inclusion h, continuous_inclusion h⟩
  let H' : C(I × ↥B, W) := ⟨fun z ↦ (H (z.1, i z.2)).val, by fun_prop⟩
  obtain ⟨e⟩ := overSubset hp B w.val H'
    (fun b ↦ congrArg Subtype.val (H.apply_zero (i b)))
    (fun b ↦ congrArg Subtype.val (H.apply_one (i b)))
  let : DiscreteTopology (p ⁻¹' {w.val}) := (hp w.val).discreteTopology_fiber
  let : Finite (p ⁻¹' {w.val}) := Nat.finite_of_card_ne_zero (by rw [hd]; decide)
  let d := (Finite.equivFinOfCardEq (hd w.val)).toHomeomorphOfDiscrete
  exact ⟨e.trans (d.prodCongr (.refl ↥B))⟩

theorem twoSets (hp : IsCoveringMap p) (hd : ∀ w, Nat.card (p ⁻¹' {w}) = 3)
    (U V : Set W) (hv : ContractibleSpace ↥V)
    (hc : Nonempty (ContinuousMap.HomotopyEquiv ↥(U ∩ V : Set W) CapHomology.S1)) :
    Nonempty (ContinuousMap.HomotopyEquiv ↥(p ⁻¹' V) (Fin 3)) ∧
    Nonempty (ContinuousMap.HomotopyEquiv ↥(p ⁻¹' U ∩ p ⁻¹' V : Set E)
      (Fin 3 × CapHomology.S1)) := by
  obtain ⟨e⟩ := threeSheets hp hd hv (Set.Subset.refl V)
  obtain ⟨f⟩ := threeSheets hp hd hv (Set.inter_subset_right (s := U))
  obtain ⟨v⟩ := ContractibleSpace.hequiv_unit ↥V
  obtain ⟨c⟩ := hc
  let i := ContinuousMap.HomotopyEquiv.refl (Fin 3)
  exact ⟨⟨(e.toHomotopyEquiv.trans (i.prodCongr v)).trans
      (Homeomorph.prodUnique (Fin 3) Unit).toHomotopyEquiv⟩,
    ⟨f.toHomotopyEquiv.trans (i.prodCongr c)⟩⟩

end TrivialLift
