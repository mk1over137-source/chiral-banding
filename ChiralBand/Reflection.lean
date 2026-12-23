-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Consistency

/-! # Band moves and linear changes of coordinates

An invertible linear map of `ℝ³` takes smooth knots to smooth knots, bands to bands and ambient
isotopies to ambient isotopies. For the reflection in the plane `z = 0` this exchanges the two
hands of a torus knot, so the main theorem does not depend on which of them is called `T(2,9)`. -/

@[expose] public section

namespace ChiralBand

open scoped ContDiff

variable (L : E3 ≃L[ℝ] E3)

theorem IsSmoothKnot.image {K : Set E3} (h : IsSmoothKnot K) : IsSmoothKnot (L '' K) := by
  obtain ⟨γ, hγ, hper, hinj, hder, rfl⟩ := h
  refine ⟨L ∘ γ, L.contDiff.comp hγ, fun t => congrArg L (hper t), L.injective.comp_injOn hinj,
    fun t h => hder t ?_, Set.range_comp L γ⟩
  have h' : HasDerivAt (L ∘ γ) (L (deriv γ t)) t :=
    L.hasFDerivAt.comp_hasDerivAt t (hγ.differentiable (by simp) t).hasDerivAt
  exact L.map_eq_zero_iff.mp (h'.deriv ▸ h)

theorem AmbientIsotopic.image {A B : Set E3} (h : AmbientIsotopic A B) :
    AmbientIsotopic (L '' A) (L '' B) := by
  obtain ⟨F, hF, hF', h₀, rfl⟩ := h
  refine ⟨fun s => L.toHomeomorph.symm.trans ((F s).trans L.toHomeomorph),
    L.continuous.comp (hF.comp (continuous_fst.prodMk (L.symm.continuous.comp continuous_snd))),
    L.continuous.comp (hF'.comp (continuous_fst.prodMk (L.symm.continuous.comp continuous_snd))),
    fun x => ?_, ?_⟩
  · simp [h₀]
  · simp [← Set.image_comp, Function.comp_def]

theorem IsBand.image {K : Set E3} {b : ℝ × ℝ → E3} (h : IsBand K b) :
    IsBand (L '' K) (L ∘ b) := by
  obtain ⟨hb, hinj, hder, hK⟩ := h
  refine ⟨L.contDiff.comp hb, L.injective.comp_injOn hinj, fun p hp => ?_, ?_⟩
  · rw [L.comp_fderiv]
    exact L.injective.comp (hder p hp)
  · rw [Set.image_comp, ← Set.image_inter L.injective, hK, Set.image_comp]

theorem bandMove_image (K : Set E3) (b : ℝ × ℝ → E3) :
    bandMove (L '' K) (L ∘ b) = L '' bandMove K b := by
  simp only [bandMove, Set.image_comp, Set.image_union, Set.image_sdiff L.injective]

theorem ConvertibleBySingleSmoothing.image {K J : Set E3}
    (h : ConvertibleBySingleSmoothing K J) :
    ConvertibleBySingleSmoothing (L '' K) (L '' J) := by
  obtain ⟨K', hK', hKK', b, hb, hJ⟩ := h
  exact ⟨_, hK'.image L, hKK'.image L, L ∘ b, hb.image L, bandMove_image L K' b ▸ hJ.image L⟩

/-- The reflection of `ℝ³` in the plane `z = 0`. -/
noncomputable def reflection : E3 ≃L[ℝ] E3 :=
  (LinearEquiv.ofInvolutive
    { toFun := fun p : E3 => !₂[p 0, p 1, -p 2]
      map_add' := fun p q => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c p => by ext i; fin_cases i <;> simp }
    fun p => by ext i; fin_cases i <;> simp).toContinuousLinearEquiv

/-- A band move between `T(2,m)` and its mirror image can be reflected. -/
theorem ConvertibleBySingleSmoothing.mirror {m : ℤ}
    (h : ConvertibleBySingleSmoothing (torusKnot m) (torusKnot (-m))) :
    ConvertibleBySingleSmoothing (torusKnot (-m)) (torusKnot m) := by
  have e (k : ℤ) : reflection '' torusKnot k = torusKnot (-k) := (torusKnot_neg k).symm
  simpa only [e, neg_neg] using h.image reflection

end ChiralBand
