-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PillowChart

@[expose] public section

/-! Remove the middle disk and cylindrical side from the ambient sphere.
The remaining part inside the box retracts to the two end disks by moving
along the first coordinate. This preserves both the knot and its complement.
Only two points of the knot were removed. -/
noncomputable section
namespace Chiral.SmoothData
open SphereBand Pillow Set Topology NormedSpace
open scoped Classical

variable (R : SmoothData)

def midArc (b : Bool) : SphereBand.Space := (chart R (line b middle)).val

theorem mid_in (b : Bool) : R.midArc b ∈ includeSet R.K := by
  rw [midArc,chart_branch,straight]
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem mid_out (b : Bool) : R.midArc b ∉ R.exterior := by
  rw [midArc,chart_wall,wall_line]
  simp [middle]

theorem mid_ne : R.midArc false ≠ R.midArc true := fun h =>
  distinct (congrArg Prod.snd ((chart R).injective (Subtype.ext h)))

def avoid : Set Ball := {p | p.1 = middle ∨ ‖p.2.val‖ = 1}

theorem avoid_closed : IsClosed avoid :=
  (isClosed_eq continuous_fst continuous_const).union
    (isClosed_eq (by fun_prop : Continuous fun p : Ball => ‖p.2.val‖) continuous_const)

def caps : Set SphereBand.Space :=
  ((fun p => (chart R p).val) '' avoid)ᶜ

theorem caps_open : IsOpen R.caps :=
  (avoid_closed.isCompact.image (continuous_subtypeVal.comp (chart R).continuous)).isClosed.isOpen_compl

theorem caps_knot (x : SphereBand.Space) (hx : x ∈ includeSet R.K)
    (hp : x ≠ R.midArc false) (hq : x ≠ R.midArc true) : x ∈ R.caps := by
  rintro ⟨z,hz,rfl⟩
  rw [chart_branch,line_union] at hx
  have e (b : Bool) (u : J) (h : line b u ∈ avoid) : u = middle := by
    rcases h with e|e
    · exact e
    · have he := (wall_line b middle).mp (Or.inr e)
      simp [middle] at he
  rcases hx with ⟨u,rfl⟩|⟨u,rfl⟩
  · exact hp (by rw [e false u hz]; rfl)
  · exact hq (by rw [e true u hz]; rfl)

def halves : Set ↥R.caps := Subtype.val ⁻¹' R.ball

def insideCoords (x : R.halves) := (chart R).symm ⟨x.val.val,x.prop⟩

theorem restore (x : R.halves) : (chart R (R.insideCoords x)).val = x.val.val :=
  congrArg Subtype.val ((chart R).apply_symm_apply _)

theorem avoids (x : R.halves) : R.insideCoords x ∉ avoid :=
  fun e => x.val.prop ⟨_,e,R.restore x⟩

theorem noncentral (x : R.halves) : (R.insideCoords x).1.val ≠ 0 :=
  fun e => R.avoids x (Or.inl (Subtype.ext e))

def endCoord (x : R.halves) : J := ⟨NormedSpace.normalize (R.insideCoords x).1.val,by
  have hn := norm_normalize (R.noncentral x)
  rw [Real.norm_eq_abs] at hn
  exact abs_le.mp hn.le⟩

theorem end_cont : Continuous R.endCoord := by
  have hu : Continuous (fun x => (R.insideCoords x).1.val) := by unfold insideCoords; fun_prop
  apply Continuous.subtype_mk
  unfold NormedSpace.normalize
  exact (hu.norm.inv₀ fun x => norm_ne_zero_iff.mpr (R.noncentral x)).smul hu

def capImage (x : R.halves) : SphereBand.Space :=
  (chart R (R.endCoord x,(R.insideCoords x).2)).val

theorem cap_in (x : R.halves) : R.capImage x ∈ R.exterior := by
  rw [capImage,chart_wall]
  exact Or.inl ((Real.norm_eq_abs _).symm.trans (norm_normalize (R.noncentral x)))

theorem cap_fixed (x : R.halves) (h : x.val.val ∈ R.exterior) : R.capImage x = x.val.val := by
  rw [← R.restore x,chart_wall] at h
  have he : R.endCoord x = (R.insideCoords x).1 :=
    Subtype.ext (normalize_eq_self_of_norm_eq_one
      ((Real.norm_eq_abs _).trans (h.resolve_right fun hn => R.avoids x (Or.inr hn))))
  rw [capImage,he,Prod.mk.eta,R.restore]

theorem cap_knot (x : R.halves) : R.capImage x ∈ includeSet R.K ↔ x.val.val ∈ includeSet R.K := by
  rw [← R.restore x,capImage,chart_branch,chart_branch,straight,straight]

def pushCap (x : R.caps) : SphereBand.Space :=
  if h : x ∈ R.halves then R.capImage ⟨x,h⟩ else x.val

theorem push_fixed (x : R.caps) (h : x.val ∈ R.exterior) : R.pushCap x = x.val := by
  unfold pushCap
  split
  · exact R.cap_fixed _ h
  · rfl

theorem push_exterior (x : R.caps) : R.pushCap x ∈ R.exterior := by
  unfold pushCap
  split
  · exact R.cap_in _
  · exact (show x.val ∈ R.ball ∪ R.exterior by rw [R.covers]; trivial).resolve_left (by assumption)

theorem push_rim (x : R.caps) (h : x.val ∉ R.exterior) : R.pushCap x ∈ R.ball := by
  have hx : x ∈ R.halves :=
    (show x.val ∈ R.ball ∪ R.exterior by rw [R.covers]; trivial).resolve_right h
  rw [pushCap,dite_eq_left hx]
  exact (chart R _).prop

theorem push_knot (x : R.caps) : R.pushCap x ∈ includeSet R.K ↔ x.val ∈ includeSet R.K := by
  unfold pushCap
  split
  · exact R.cap_knot _
  · rfl

theorem push_cont : Continuous R.pushCap := by
  have h₁ : ContinuousOn R.pushCap R.halves := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : R.halves.domRestrict R.pushCap = R.capImage :=
      funext fun x => dite_eq_left x.prop
    rw [he]
    have hi : Continuous R.insideCoords := by unfold insideCoords; fun_prop
    exact continuous_subtypeVal.comp ((chart R).continuous.comp (R.end_cont.prodMk hi.snd))
  have h₂ : ContinuousOn R.pushCap (Subtype.val ⁻¹' R.exterior) :=
    continuous_subtypeVal.continuousOn.congr fun x hx => R.push_fixed x hx
  have hc := h₁.union_of_isClosed h₂ (R.closedBall.preimage continuous_subtypeVal)
    (R.closedExterior.preimage continuous_subtypeVal)
  unfold halves at hc
  rw [← preimage_union,R.covers,preimage_univ,continuousOn_univ] at hc
  exact hc

end Chiral.SmoothData
