-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.ShuffleValue

@[expose] public section

/-! A degree-two rational functional with nonzero square after summing
its two pullbacks to the Cartesian square. No finiteness assumptions. -/
noncomputable section
namespace Chiral.Shuffle
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Simplicial
open CapHomology CapHomology.Mesh.Universal AW Relative LocalForm
variable {X : Type} [TopologicalSpace X]

theorem detector {φ : Dual X} (hφ : φ ≠ 0) {a : (K X).X 2 ⟶ Q} (ha : Rep a φ) :
    ∃ z : Q ⟶ (K X).X 2, z ≫ (K X).d 2 1 = 0 ∧ (z ≫ a) (1 : ℚ) ≠ 0 := by
  obtain ⟨u,hu⟩ : ∃ u, φ u ≠ 0 := by
    by_contra! h
    exact hφ (LinearMap.ext h)
  obtain ⟨v,rfl⟩ := (ModuleCat.epi_iff_surjective ((K X).homologyπ 2)).mp inferInstance u
  let e : Q ⟶ (K X).cycles 2 :=
    ModuleCat.ofHom ((LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight v)
  refine ⟨e ≫ (K X).iCycles 2,by rw [Category.assoc,iCycles_d,Limits.comp_zero],?_⟩
  change a ((K X).iCycles 2 ((1 : ℚ) • v)) ≠ 0
  rw [one_smul,ha]
  exact hu

theorem nonzero (φ : Dual X) (hφ : φ ≠ 0) :
    ∃ c : H4 (X × X), sqr c (pull ContinuousMap.fst φ + pull ContinuousMap.snd φ) ≠ 0 := by
  obtain ⟨a,h⟩ := exists_rep φ
  obtain ⟨z,hz,he⟩ := detector hφ h
  refine ⟨class4 (z ≫ column z) (cycle z z hz hz),?_⟩
  rw [evaluated h z z hz hz]
  exact mul_ne_zero (mul_ne_zero (by norm_num) he) he

end Chiral.Shuffle
