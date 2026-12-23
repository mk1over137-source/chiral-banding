-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.BothTangles
public import ChiralBand.Joint.CornerStraight
public import ChiralBand.Joint.BoxCollar
public import ChiralBand.Joint.DetectMotion

@[expose] public section

/-! The two marked fillings of the common exterior, constructed from the band data `R` alone.
`actual_fillings` collects the properties of the resulting pair `surgery`. -/
noncomputable section
namespace Chiral.SmoothData
open SphereBand LensTower MatchBoundary Topology Set
open CapHomology (S1)
open scoped unitInterval
open DetectBoundary

theorem baseCollar (R : SmoothData) : Collar R.regular R.border := by
  obtain ⟨e,hs,he,hk⟩ := R.straighten
  exact R.collarStraight e hs he (fun p hp _ ↦ hk p hp)

namespace Slices
variable {R : SmoothData} (S : Slices R)
theorem identified : ∃ E : ↥(R.left ⁻¹' R.exterior) ≃ₜ ↥(R.right ⁻¹' R.exterior),
    (∀ x, R.right (E x).val = R.left x.val) ∧ (∀ z, E (S.F.j z) = S.k z) ∧
    ∃ c : C((S1 × S1) × I, ↥(R.left ⁻¹' R.exterior)), IsEmbedding c ∧
      (∀ z, c (z,0) = S.F.j z) ∧ IsOpen (c '' {z | z.2 < 1})
    := by
  have := S.paths
  have hz : PreconnectedSpace ↥(S.m ⁻¹' R.regular) := inferInstance
  let o := Classical.arbitrary ↥(S.m ⁻¹' R.regular)
  have hX := paths_auto R R.left _ R.before R.regularLeft
    S.F.filling (fun _ ↦ rfl) S.F.j rfl S.m rfl hz o
  have hY := paths_auto R R.right _ R.after R.regularRight
    S.G.filling (fun _ ↦ rfl) S.k (swap_range S.k) S.m S.common hz o
  have hd := R.detect_auto hX.1 hX.2 S.F.filling (fun _ ↦ rfl) S.m rfl hz o
  have : CompactSpace ↥(R.left ⁻¹' R.exterior) := isCompact_iff_compactSpace.mp
    (R.closedExterior.preimage R.left.continuous).isCompact
  have : CompactSpace ↥(R.right ⁻¹' R.exterior) := isCompact_iff_compactSpace.mp
    (R.closedExterior.preimage R.right.continuous).isCompact
  have hf := restrictDouble R.left _ R.before _ _ R.regularLeft hX.1 hX.2
  have hg := restrictDouble R.right _ R.after _ _ R.regularRight hY.1 hY.2
  have hk : Function.Injective S.k := by
    intro a b e
    have eq : Dual.swap S.k a.swap = Dual.swap S.k b.swap := e
    have he := Dual.torus_injective S.G.filling eq
    exact Prod.swap_injective he
  obtain ⟨E,he,hj⟩ := branched _ _ _ R.openRegular hf hg S.F.j S.k (Dual.torus_injective S.F.filling) hk
    _ (show (cut R.left R.exterior).comp S.F.j = S.m from rfl) S.common hz o hd
  exact ⟨E,fun x ↦ congrArg Subtype.val (he x),hj,R.collar_of_base hX.1 hX.2 S.F.filling (fun _ ↦ rfl) R.baseCollar⟩

def dual : Dual.Pair := by
  have : CompactSpace ↥(R.left ⁻¹' R.exterior) :=
    isCompact_iff_compactSpace.mp (R.closedExterior.preimage R.left.continuous).isCompact
  exact ⟨_,S.F.j,S.F.filling,Dual.pullSecond (k := S.k) S.G.filling S.identified.choose
    S.identified.choose_spec.2.1⟩

theorem dual_agrees : Agrees R S.dual := by
  intro x
  exact (S.identified.choose_spec.1 x).symm

theorem dual_collar : Collared S.dual := S.identified.choose_spec.2.2

end Slices

def surgery (R : SmoothData) : Dual.Pair := R.tangles.dual

theorem actual_fillings (R : SmoothData) :
    Agrees R R.surgery ∧ Collared R.surgery ∧ Reflected R.surgery :=
  ⟨R.tangles.dual_agrees,R.tangles.dual_collar,reflected_exterior R _ R.tangles.dual_agrees⟩

end Chiral.SmoothData
