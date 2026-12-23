-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.RoundBox
public import ChiralBand.Joint.DetectRetract

@[expose] public section

/-!
The exterior of the actual chart box is a retract of the punctured sphere.
This avoids any appeal to a Schoenflies theorem for a general embedding.
-/
noncomputable section
namespace Chiral.SmoothData
open SphereBand BandCharts ChiralBand Set Topology Metric NormedSpace
open scoped Classical

variable (R : SmoothData)

abbrev P := ↥({R.center}ᶜ : Set Space)

def sec : C(↥R.exterior, R.P) :=
  ⟨fun z ↦ ⟨z.val,show z.val ≠ R.center from fun h ↦ R.center_out (h ▸ z.property)⟩,
    continuous_subtypeVal.subtype_mk _⟩

def core : Set R.P := Subtype.val ⁻¹' R.ball

def v (x : R.core) : A := (R.round ⟨x.val.val,x.property⟩).val

theorem vn (x : R.core) : R.v x ≠ 0 := by
  intro e
  have eq : R.round ⟨x.val.val,x.property⟩ = origin := Subtype.ext e
  have h := R.round.symm_apply_eq.mpr eq.symm
  exact x.val.property (congrArg Subtype.val h.symm)

theorem vc : Continuous R.v := by
  unfold v
  fun_prop

def unit (x : R.core) : Solid :=
  ⟨normalize (R.v x),mem_closedBall_zero_iff.mpr (norm_normalize (R.vn x)).le⟩

theorem uc : Continuous R.unit := by
  apply Continuous.subtype_mk
  unfold NormedSpace.normalize
  exact (R.vc.norm.inv₀ fun x ↦ norm_ne_zero_iff.mpr (R.vn x)).smul R.vc

def proj (x : R.core) : Space := (R.round.symm (R.unit x)).val

theorem proj_in (x : R.core) : R.proj x ∈ R.exterior := by
  unfold proj
  rw [R.round_rim,R.round.apply_symm_apply]
  exact norm_normalize (R.vn x)

theorem proj_fixed (x : R.core) (hx : x.val.val ∈ R.exterior) : R.proj x = x.val.val := by
  have h : R.unit x = R.round ⟨x.val.val,x.property⟩ :=
    Subtype.ext (normalize_eq_self_of_norm_eq_one ((R.round_rim ⟨_,x.property⟩).mp hx))
  unfold proj
  rw [h,R.round.symm_apply_apply]

def extend (x : R.P) : Space := if h : x ∈ R.core then R.proj ⟨x,h⟩ else x.val

theorem extend_fixed (x : R.P) (h : x.val ∈ R.exterior) : R.extend x = x.val := by
  unfold extend
  split
  · exact R.proj_fixed _ h
  · rfl

theorem extend_in (x : R.P) : R.extend x ∈ R.exterior := by
  unfold extend
  split
  · exact R.proj_in _
  · have h : x.val ∈ R.ball ∪ R.exterior := by rw [R.covers]; trivial
    exact h.resolve_left (by assumption)

theorem extend_continuous : Continuous R.extend := by
  have h₁ : ContinuousOn R.extend R.core := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : R.core.domRestrict R.extend = R.proj :=
      funext fun x ↦ dite_eq_left x.property
    rw [he]
    exact continuous_subtypeVal.comp (R.round.symm.continuous.comp R.uc)
  have h₂ : ContinuousOn R.extend (Subtype.val ⁻¹' R.exterior) :=
    continuous_subtypeVal.continuousOn.congr fun x hx ↦ R.extend_fixed x hx
  have hc := h₁.union_of_isClosed h₂ (R.closedBall.preimage continuous_subtypeVal)
    (R.closedExterior.preimage continuous_subtypeVal)
  unfold core at hc
  rw [← preimage_union,R.covers,preimage_univ,continuousOn_univ] at hc
  exact hc

def radial : C(R.P, ↥R.exterior) :=
  ⟨fun x ↦ ⟨R.extend x,R.extend_in x⟩, R.extend_continuous.subtype_mk _⟩

theorem retract : Function.LeftInverse R.radial R.sec :=
  fun z ↦ Subtype.ext (R.extend_fixed _ z.property)

theorem exterior_contractible : ContractibleSpace ↥R.exterior := by
  have : ContractibleSpace R.P := (puncture R.center).contractibleSpace
  have h := ((id_nullhomotopic R.P).comp_left R.sec).comp_right R.radial
  have he : R.radial.comp ((ContinuousMap.id R.P).comp R.sec) = ContinuousMap.id _ :=
    ContinuousMap.ext R.retract
  rw [he] at h
  exact (contractible_iff_id_nullhomotopic _).mpr h

theorem exterior_locally : LocallyPathConnectedSpace ↥R.exterior := by
  have : LocallyPathConnectedSpace R.P := (puncture R.center).symm.isQuotientMap.locallyPathConnectedSpace
  have hq : IsQuotientMap R.radial := by
    refine ⟨.of_isOpen_preimage_iff_isOpen fun s ↦ ⟨?_,fun h ↦ h.preimage R.radial.continuous⟩,
      R.retract.surjective⟩
    intro h
    have ht := h.preimage R.sec.continuous
    rwa [← preimage_comp,R.retract.comp_eq_id,preimage_id] at ht
  exact hq.locallyPathConnectedSpace

end Chiral.SmoothData
