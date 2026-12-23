-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.TanglePieces

@[expose] public section

/-! The common exterior is determined by the actual box in the band chart. -/
noncomputable section
namespace Chiral.SmoothData
open SphereBand BandCharts ChiralBand Set

variable (R : SmoothData)

def region := R.e '' box R.a
def ball : Set Space := includeSet R.region
def exterior : Set Space := (includeSet (interior R.region))ᶜ
def regular : Set ↥R.exterior := Subtype.val ⁻¹' (includeSet R.K)ᶜ

theorem compactRegion : IsCompact R.region := by
  have hc : IsCompact (box R.a) := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  exact hc.image_of_continuousOn (R.e.continuousOn.mono R.source)

theorem closedBall : IsClosed R.ball :=
  (R.compactRegion.image OnePoint.continuous_coe).isClosed

theorem closedExterior : IsClosed R.exterior :=
  (OnePoint.isOpen_image_coe.mpr (isOpen_interior (s := R.region))).isClosed_compl

theorem covers : R.ball ∪ R.exterior = univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  by_cases h : x ∈ includeSet (interior R.region)
  · exact Or.inl (image_mono interior_subset h)
  · exact Or.inr h

theorem agreeOnExterior (x : R.exterior) :
    x.val ∈ includeSet R.K ↔ x.val ∈ includeSet R.J := by
  have outside (p : E3) (h : p ∉ interior R.region) : p ∈ R.K ↔ p ∈ R.J := by
    by_cases hp : p ∈ R.region
    · have hf : p ∈ frontier R.region := by
        rw [R.compactRegion.isClosed.frontier_eq]
        exact ⟨hp,h⟩
      have e : frontier R.region ∩ R.K = frontier R.region ∩ R.J :=
        R.k_front.trans R.j_front.symm
      simpa only [mem_inter_iff, hf, true_and] using Set.ext_iff.mp e p
    · have e : R.K \ R.region = R.J \ R.region := R.outside
      simpa only [mem_sdiff,hp,not_false_eq_true,and_true] using Set.ext_iff.mp e p
  have hx := x.property
  change x.val ∉ includeSet (interior R.region) at hx
  constructor
  · rintro ⟨p,hp,he⟩
    exact ⟨p,(outside p (fun h ↦ hx ⟨p,h,he⟩)).mp hp,he⟩
  · rintro ⟨p,hp,he⟩
    exact ⟨p,(outside p (fun h ↦ hx ⟨p,h,he⟩)).mpr hp,he⟩

theorem openRegular : IsOpen R.regular :=
  ((knot_compact R.smooth).image OnePoint.continuous_coe).isClosed.isOpen_compl.preimage
    continuous_subtypeVal

theorem regularLeft (x : R.exterior) : x ∈ R.regular ↔ x.val ∉ includeSet R.K := Iff.rfl

theorem regularRight (x : R.exterior) : x ∈ R.regular ↔ x.val ∉ includeSet R.J :=
  not_congr (R.agreeOnExterior x)

end Chiral.SmoothData
