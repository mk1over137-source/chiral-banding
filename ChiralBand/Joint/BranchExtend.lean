-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.LensTowerPull

@[expose] public section

/-!
# Extending an isomorphism across singleton fibers

The matching on the open part fixes every remaining value by the singleton
fiber property. If V is open in the target, its inverse image is the union
of the inverse image on the open part and the inverse image of the base
points whose entire target fiber lies in V. The latter set is open because
the target projection is closed. No density hypothesis is needed.
-/
namespace BranchExtend

variable {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B]

theorem continuous_lift (f : C(X,B)) (g : C(Y,B)) (U : Set B) (ho : IsOpen U)
    (hc : IsClosedMap g)
    (hy : ∀ b ∉ U, ∀ a a', g a = b → g a' = b → a = a')
    (e : ↥(f ⁻¹' U) ≃ₜ ↥(g ⁻¹' U))
    (l : X → Y) (hl : ∀ x, g (l x) = f x)
    (he : ∀ z : ↥(f ⁻¹' U), l z.val = (e z).val) : Continuous l := by
  refine continuous_def.mpr fun V hv => ?_
  let S : Set ↥(f ⁻¹' U) := {z | (e z).val ∈ V}
  have hs : IsOpen S := hv.preimage (continuous_subtypeVal.comp e.continuous)
  have eq : l ⁻¹' V = Subtype.val '' S ∪ f ⁻¹' (g '' Vᶜ)ᶜ := by
    ext x
    constructor
    · intro h
      by_cases hx : f x ∈ U
      · left
        refine ⟨⟨x,hx⟩,?_,rfl⟩
        change (e ⟨x,hx⟩).val ∈ V
        rw [← he]
        exact h
      · right
        rintro ⟨y,hyV,hey⟩
        exact hyV ((hy _ hx y _ hey (hl x)).symm ▸ (show l x ∈ V from h))
    · rintro (⟨z,hz,rfl⟩|h)
      · change l z.val ∈ V
        rw [he]
        exact hz
      · by_contra hn
        exact h ⟨l x,hn,hl x⟩
  rw [eq]
  exact ((ho.preimage f.continuous).isOpenMap_subtypeVal S hs).union
    ((hc _ hv.isClosed_compl).isOpen_compl.preimage f.continuous)

/-- Extend the matching on the regular fibers to a homeomorphism over the base. -/
theorem extend [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y] [T2Space B]
    (f : C(X,B)) (g : C(Y,B)) (U : Set B) (ho : IsOpen U)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hx : ∀ b ∉ U, ∀ a a', f a = b → f a' = b → a = a')
    (hy : ∀ b ∉ U, ∀ a a', g a = b → g a' = b → a = a')
    (e : ↥(f ⁻¹' U) ≃ₜ ↥(g ⁻¹' U)) (he : ∀ x, g (e x).val = f x.val) :
    ∃ E : X ≃ₜ Y, (∀ x, g (E x) = f x) ∧ ∀ z : ↥(f ⁻¹' U), E z.val = (e z).val := by
  classical
  let l (x : X) := if h : f x ∈ U then (e ⟨x,h⟩).val else (hg (f x)).choose
  have hreg (z : ↥(f ⁻¹' U)) : l z.val = (e z).val := dite_eq_left z.property
  have hl (x : X) : g (l x) = f x := by
    unfold l
    split
    · exact he _
    · exact (hg _).choose_spec
  have hi : Function.Injective l := by
    intro x y h
    have eq : f x = f y := (hl x).symm.trans ((congrArg g h).trans (hl y))
    by_cases hxu : f x ∈ U
    · have hyu : f y ∈ U := eq ▸ hxu
      have eq' : e ⟨x,hxu⟩ = e ⟨y,hyu⟩ :=
        Subtype.ext ((hreg ⟨x,hxu⟩).symm.trans (h.trans (hreg ⟨y,hyu⟩)))
      exact congrArg Subtype.val (e.injective eq')
    · exact hx _ hxu x y rfl eq.symm
  have hs : Function.Surjective l := by
    intro y
    by_cases hyu : g y ∈ U
    · obtain ⟨z,hz⟩ := e.surjective ⟨y,hyu⟩
      exact ⟨z.val,(hreg z).trans (congrArg Subtype.val hz)⟩
    · obtain ⟨x,hx'⟩ := hf (g y)
      exact ⟨x,hy _ hyu _ _ ((hl x).trans hx') rfl⟩
  have hc := continuous_lift f g U ho g.continuous.isClosedMap hy e l hl hreg
  exact ⟨(Equiv.ofBijective l ⟨hi,hs⟩).toHomeomorphOfContinuousClosed hc hc.isClosedMap,
    hl,hreg⟩

end BranchExtend
