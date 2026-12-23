-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.LensTowerPull

@[expose] public section

/-!
# Matching coverings over the common exterior

A loop belongs to the image of the fundamental group precisely when
its lift returns to the chosen point. Equal sets of such loops give
inverse lifts of the two covering projections.
-/

noncomputable section
namespace DoubleTransport
open Path.Homotopic.Quotient

variable {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B]

theorem fixed_iff (p : X → B) (hp : IsCoveringMap p) (b : B)
    (x : p ⁻¹' {b}) (γ : FundamentalGroup B b) :
    hp.monodromy γ.toPath x = x ↔
    γ ∈ (FundamentalGroup.mapOfEq (⟨p,hp.continuous⟩ : C(X,B))
      (show p x.val = b from x.prop)).range := by
  constructor
  · intro h
    let δ := (hp.liftPathQuotient γ.toPath x).cast rfl (congrArg Subtype.val h.symm)
    refine ⟨FundamentalGroup.fromPath δ, ?_⟩
    rw [FundamentalGroup.mapOfEq_apply]
    apply CategoryTheory.End.ext
    change (δ.map ⟨p,hp.continuous⟩).cast x.prop.symm x.prop.symm = γ.toPath
    unfold δ
    erw [map_cast, hp.map_liftPathQuotient, Path.Homotopic.Quotient.cast_cast,
      Path.Homotopic.Quotient.cast_cast]
    exact cast_rfl_rfl _
  · rintro ⟨δ,rfl⟩
    apply hp.monodromy_eq_of_map_eq δ.toPath
    rw [FundamentalGroup.mapOfEq_apply]
    change δ.toPath.map ⟨p,hp.continuous⟩ =
      ((δ.toPath.map ⟨p,hp.continuous⟩).cast x.prop.symm x.prop.symm).cast x.prop x.prop
    erw [Path.Homotopic.Quotient.cast_cast]
    exact (cast_rfl_rfl _).symm

theorem lift [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (p : X → B) (q : Y → B) (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (b : B) (x : p ⁻¹' {b}) (y : q ⁻¹' {b})
    (h : ∀ γ : FundamentalGroup B b, hp.monodromy γ.toPath x = x → hq.monodromy γ.toPath y = y) :
    ∃ f : C(X,Y), f x.val = y.val ∧ q ∘ f = p := by
  obtain ⟨a,ha⟩ := x
  change p a = b at ha
  subst b
  let P : C(X,B) := ⟨p,hp.continuous⟩
  refine (hq.existsUnique_continuousMap_lifts_of_range_le (f := P) (a₀ := a)
    (e₀ := y.val) y.prop ?_).exists
  rintro γ ⟨δ,rfl⟩
  exact (fixed_iff q hq (p a) y _).mp (h _ (hp.monodromy_map δ.toPath))

/-- A based equivalence of covers from matching monodromy stabilizers.
The number of sheets need not be finite. -/
theorem matching [PathConnectedSpace X] [PathConnectedSpace Y]
    [LocallyPathConnectedSpace X] [LocallyPathConnectedSpace Y]
    (p : X → B) (q : Y → B) (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (b : B) (x : p ⁻¹' {b}) (y : q ⁻¹' {b})
    (h : ∀ γ : FundamentalGroup B b, hp.monodromy γ.toPath x = x ↔ hq.monodromy γ.toPath y = y) :
    ∃ e : X ≃ₜ Y, (∀ t, q (e t) = p t) ∧ e x.val = y.val := by
  obtain ⟨f,hf,ef⟩ := lift p q hp hq b x y (fun γ => (h γ).mp)
  obtain ⟨g,hg,eg⟩ := lift q p hq hp b y x (fun γ => (h γ).mpr)
  have hl : g ∘ f = id := by
    refine hp.eq_of_comp_eq (g.continuous.comp f.continuous) continuous_id ?_ x.val ?_
    · rw [← Function.comp_assoc,eg,ef,Function.comp_id]
    · exact (congrArg g hf).trans hg
  have hr : f ∘ g = id := by
    refine hq.eq_of_comp_eq (f.continuous.comp g.continuous) continuous_id ?_ y.val ?_
    · rw [← Function.comp_assoc,ef,eg,Function.comp_id]
    · exact (congrArg f hg).trans hf
  exact ⟨⟨⟨f,g,congrFun hl,congrFun hr⟩,f.continuous,g.continuous⟩,congrFun ef,hf⟩

end DoubleTransport
