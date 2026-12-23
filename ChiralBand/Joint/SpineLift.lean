-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.LensTowerPull

@[expose] public section

namespace LensTower.Pull
open scoped unitInterval ContinuousMap
variable {W E L : Type} [TopologicalSpace W] [TopologicalSpace E] [TopologicalSpace L]
  {p : E → W}

/-- If the set `U` retracts strongly onto the end `i`, the part of the covering
over `U` is homotopy equivalent to the pullback of the covering along `i`.
This needs no local hypotheses on the end. -/
theorem ofRetraction (hp : IsCoveringMap p)
    (U : Set W) (i : C(L, W)) (r : C(↥U, L)) (s : C(L, ↥U))
    (hi : ∀ x, (s x).val = i x) (hr : ∀ x, r (s x) = x)
    (H : ContinuousMap.Homotopy (s.comp r) (ContinuousMap.id ↥U))
    (hfix : ∀ t x, H (t, s x) = s x) :
    Nonempty (↥(p ⁻¹' U) ≃ₕ Pull i p) := by
  let q : C(↥(p ⁻¹' U), ↥U) := ⟨U.restrictPreimage p, hp.continuous.restrictPreimage⟩
  let a : C(↥(p ⁻¹' U), E) := ⟨Subtype.val, continuous_subtypeVal⟩
  let A : C(I × ↥(p ⁻¹' U), W) := ⟨fun z ↦ (H.symm (z.1, q z.2)).val, by fun_prop⟩
  have ha (x) : A (0, x) = p (a x) := congrArg Subtype.val (H.symm.apply_zero (q x))
  let F := hp.liftHomotopy A a ha
  have hf (t x) : p (F (t, x)) = (H.symm (t, q x)).val :=
    congrFun (hp.liftHomotopy_lifts A a ha) (t, x)
  have hf₀ (x) : F (0, x) = x.val := hp.liftHomotopy_zero A a ha x
  have hf₁ (x) : i (r (q x)) = p (F (1, x)) := by
    rw [hf, H.symm.apply_one]
    exact (hi _).symm
  let f : C(↥(p ⁻¹' U), Pull i p) :=
    ⟨fun x ↦ ⟨(r (q x), F (1, x)), hf₁ x⟩, by fun_prop⟩
  have hm (y : Pull i p) : y.val.2 ∈ p ⁻¹' U := by
    rw [Set.mem_preimage, ← y.prop, ← hi]
    exact (s _).prop
  let g : C(Pull i p, ↥(p ⁻¹' U)) :=
    ⟨fun y ↦ ⟨y.val.2, hm y⟩, by fun_prop⟩
  refine ⟨⟨f, g, ?_, ?_⟩⟩
  · apply ContinuousMap.Homotopic.symm
    have hU (z : I × ↥(p ⁻¹' U)) : F z ∈ p ⁻¹' U := by
      rw [Set.mem_preimage, ← Prod.mk.eta (p := z), hf]
      exact (H.symm _).prop
    exact ⟨⟨⟨fun z ↦ ⟨F z, hU z⟩, by fun_prop⟩, fun x ↦ Subtype.ext (hf₀ x),
      fun _ ↦ rfl⟩⟩
  · have hg (y : Pull i p) : q (g y) = s y.val.1 :=
      Subtype.ext (y.prop.symm.trans (hi _).symm)
    have he : f.comp g = ContinuousMap.id (Pull i p) := by
      ext y : 1
      apply Subtype.ext
      refine Prod.ext ?_ ?_
      · change r (q (g y)) = y.val.1
        rw [hg, hr]
      · exact congrFun (hp.eq_of_comp_eq
          (g₁ := fun t : I ↦ F (t, g y)) (g₂ := fun _ ↦ y.val.2)
          (by fun_prop) continuous_const (by
            funext t
            rw [Function.comp_apply, Function.comp_apply, hf, hg]
            change (H (σ t, s y.val.1)).val = p y.val.2
            rw [hfix, hi, y.prop]) 0 (hf₀ _)) 1
    rw [he]
end LensTower.Pull
