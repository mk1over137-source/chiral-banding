-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.HeegaardRectangle
public import ChiralBand.Joint.PunctureFactor

@[expose] public section

/-! On the slit, the angular coordinate belongs to a contractible
punctured circle. The overlap inclusion therefore has a homotopy left
inverse which resets the angular coordinate and preserves the ratio. -/
noncomputable section
namespace Heegaard
open LensTower DiskCaps Topology Metric Set NormedSpace
open scoped unitInterval

open CapHomology (S1)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem pull (e : X ≃ₜ Y) (g : C(X,X)) (k : C(Y,Y))
    (h : (ContinuousMap.id Y).Homotopic k) (eqn : ∀ x, e (g x) = k (e x)) :
    (ContinuousMap.id X).Homotopic g := by
  have ht := (ContinuousMap.Homotopic.refl (⟨e.symm,e.symm.continuous⟩ : C(Y,X))).comp
    (h.comp (ContinuousMap.Homotopic.refl (⟨e,e.continuous⟩ : C(X,Y))))
  have ea : (⟨e.symm,e.symm.continuous⟩ : C(Y,X)).comp ((ContinuousMap.id Y).comp (⟨e,e.continuous⟩ : C(X,Y))) =
      ContinuousMap.id X := ContinuousMap.ext fun x => e.symm_apply_apply x
  have eb : (⟨e.symm,e.symm.continuous⟩ : C(Y,X)).comp (k.comp (⟨e,e.continuous⟩ : C(X,Y))) = g := by
    apply ContinuousMap.ext
    intro x
    change e.symm (k (e x)) = g x
    rw [← eqn,e.symm_apply_apply]
  rwa [ea,eb] at ht

theorem pull_factor (e : X ≃ₜ Y) (h : ∃ f : C(Y,S1), ∃ g : C(S1,Y),
    (ContinuousMap.id _).Homotopic (g.comp f)) :
    ∃ f : C(X,S1), ∃ g : C(S1,X), (ContinuousMap.id _).Homotopic (g.comp f) := by
  obtain ⟨f,g,hg⟩ := h
  refine ⟨f.comp (⟨e,e.continuous⟩ : C(X,Y)),(⟨e.symm,e.symm.continuous⟩ : C(Y,X)).comp g,?_⟩
  exact pull e _ _ hg (fun x => e.apply_symm_apply (g (f (e x))))

theorem factor_solid : ∃ f : C(↥(solid 0),S1), ∃ g : C(S1,↥(solid 0)),
    (ContinuousMap.id _).Homotopic (g.comp f) :=
  pull_factor (coordinates (by decide : (0 : Fin 2) ≠ 1)) (Puncture.factor ℂ)

theorem factor_slit : ∃ f : C(↥slit,S1), ∃ g : C(S1,↥slit),
    (ContinuousMap.id _).Homotopic (g.comp f) := by
  let : ContractibleSpace ↥Cut := Puncture.avoid
  let : ContractibleSpace ↥(univ : Set ℂ) := (Homeomorph.Set.univ ℂ).contractibleSpace
  exact pull_factor slitChart (Puncture.contract _)

def reset (a : ↥Cut) : C(↥Wide,↥Narrow) :=
  ⟨fun x => narrowChart.symm (a,(wideChart x).2), narrowChart.symm.continuous.comp
    (continuous_const.prodMk wideChart.continuous.snd)⟩

theorem overlap : ∃ g : C(↥Wide,↥Narrow),
    (ContinuousMap.id _).Homotopic (g.comp narrowIn) := by
  let : ContractibleSpace ↥Cut := Puncture.avoid
  obtain ⟨a,ha⟩ := id_nullhomotopic ↥Cut
  refine ⟨reset a,pull narrowChart _ ((ContinuousMap.const ↥Cut a).prodMap
    (ContinuousMap.id ↥Tilt)) (ha.prodMap (ContinuousMap.Homotopic.refl (ContinuousMap.id ↥Tilt))) ?_⟩
  intro x
  exact narrowChart.apply_symm_apply (a,(narrowChart x).2)

end Heegaard
