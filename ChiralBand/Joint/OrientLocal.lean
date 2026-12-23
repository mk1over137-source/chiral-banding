-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.OrientFixed

@[expose] public section

/-! A local detector for the top degree of a self-map of the compactified
three-space, obtained by shrinking off the chosen open set. -/
noncomputable section
namespace Chiral.Orient
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open SphereBand Relative CapHomology ChiralBand Topology Set
open scoped unitInterval

def punctured (x : Space) : Cuts.puncture x ≃ₜ E3 := by
  have : Fact (Module.finrank ℝ (SphereCuts.R 4) = 3 + 1) := ⟨by simp [SphereCuts.R]⟩
  exact (toSphere.subtype (show
    ∀ y, y ∈ ({x}ᶜ : Set Space) ↔ toSphere y ∈ ({toSphere x}ᶜ : Set _) from fun y => toSphere.injective.ne_iff.symm)).trans
    (SphereCuts.chart 3 (toSphere x))

theorem local_chart (x : Space) : ∃ e : Space ≃ₜ Space, e OnePoint.infty = x := by
  let f : E3 → Space := fun y => ((punctured x).symm y).val
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp (punctured x).symm.isEmbedding
  have he : range f = {x}ᶜ := by
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      exact ((punctured x).symm z).property
    · intro hy
      exact ⟨punctured x ⟨y,hy⟩,congrArg Subtype.val ((punctured x).symm_apply_apply _)⟩
  exact ⟨OnePoint.equivOfIsEmbeddingOfRangeEq x f hf he,rfl⟩

theorem local_detector {O : Set Space} (h : IsOpen O) (ne : O.Nonempty) :
    ∃ c : C(Space,Space), Mono (homologyMap (inc c) 3) ∧ ∀ x ∉ O, c x = (↑(0:E3) : Space) := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨e,he⟩ := local_chart x
  let K := e ⁻¹' Oᶜ
  have hk : IsCompact K := (h.isClosed_compl.preimage e.continuous).isCompact
  have hK : K ⊆ range ((↑) : E3 → Space) := by
    intro y hy
    induction y using OnePoint.rec with
    | coe y => exact ⟨y,rfl⟩
    | infty => exact ((show e OnePoint.infty ∉ O from hy) (he.symm ▸ hx)).elim
  have hc := (OnePoint.isOpenEmbedding_coe.isEmbedding.isCompact_preimage_iff hK).mpr hk
  obtain ⟨r,hr⟩ := hc.isBounded.exists_norm_le
  let c : C(Space,Space) :=
    ⟨fun y => compress r (1,y),(continuous_compress r).comp (continuous_const.prodMk continuous_id)⟩
  have hm : (ContinuousMap.id Space).Homotopic c := by
    refine ⟨⟨⟨compress r,continuous_compress r⟩,?_,fun _ => rfl⟩⟩
    intro y
    change compress r (0,y) = y
    induction y using OnePoint.rec with
    | coe y => simp [compress]
    | infty => rfl
  let f : C(Space,Space) := ⟨e.symm,e.symm.continuous⟩
  refine ⟨c.comp f,?_,?_⟩
  · rw [← maps_homotopic (hm.comp (ContinuousMap.Homotopic.refl f))]
    have : IsIso (homologyMap (inc f) 3) := (homologyIso e.symm.toHomotopyEquiv 3).isIso_hom
    exact inferInstanceAs (Mono (homologyMap (inc f) 3))
  · intro y hy
    have mem : e.symm y ∈ K := by change e (e.symm y) ∉ O; rwa [e.apply_symm_apply]
    obtain ⟨z,hz⟩ := hK mem
    have h₀ : (1:ℝ) ≤ r + 1 - ‖z‖ := by
      have hv := hr z (show (z : Space) ∈ K by rwa [hz])
      linarith
    change c (e.symm y) = _
    rw [← hz]
    simp [c,compress,min_eq_left h₀]

end Chiral.Orient
