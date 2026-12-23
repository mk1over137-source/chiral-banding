-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PillowArcs

@[expose] public section

/-! Transverse circles above a branch line. Each circle `contour` is invariant under the deck
involution (`opposite`) and lies over the regular part when its radius is nonzero (`regular`).
Every neighbourhood of the branch point contains the projection of such a circle (`small`).
Joint/SlitFold.lean uses this to show that no section exists over the regular part of such a
neighbourhood. -/
noncomputable section
namespace Pillow
open Set MatchBoundary
open scoped unitInterval

namespace Transverse

def radial (d : I) (z : Circle) : J :=
  ⟨d.val * x z,by
    have h : (d.val * x z)^2 ≤ 1 := by
      rw [mul_pow]
      exact mul_le_one₀ (by nlinarith [d.prop.1,d.prop.2]) (sq_nonneg _)
        (by nlinarith [circle z,sq_nonneg (y z)])
    constructor <;> nlinarith⟩

def arc (b : Bool) (d : I) (z : Circle) : Circle :=
  angle ((sign b).val * Real.sqrt (1-(d.val * y z)^2)) (d.val * y z) (by
    have h : (d.val * y z)^2 ≤ 1 := by
      rw [mul_pow]
      exact mul_le_one₀ (by nlinarith [d.prop.1,d.prop.2]) (sq_nonneg _)
        (by nlinarith [circle z,sq_nonneg (x z)])
    rw [mul_pow,(abs_one _).mp (sign_abs b), Real.sq_sqrt (sub_nonneg.mpr h)]
    ring)

theorem arc_cont (b : Bool) : Continuous fun p : I × Circle => arc b p.1 p.2 := by
  apply Continuous.subtype_mk
  change Continuous (fun p : I × Circle => Complex.equivRealProdCLM.symm
    ((sign b).val * Real.sqrt (1-(p.1.val * y p.2)^2),p.1.val * y p.2))
  unfold y
  fun_prop

def contour (b : Bool) : C(I × Circle,Solid) :=
  ⟨fun p => axes.symm (middle,radial p.1 p.2,arc b p.1 p.2),
    axes.symm.continuous.comp (continuous_const.prodMk
      ((show Continuous (fun p : I × Circle => radial p.1 p.2) by
        unfold radial x; fun_prop).prodMk (arc_cont b)))⟩

theorem base (b : Bool) (z : Circle) : proj (contour b (0,z)) = (middle,foot b) := by
  have hr : radial 0 z = middle := Subtype.ext (zero_mul _)
  have ha : arc b 0 z = PiHandle.roundCircle (tip b) := by
    apply eq_angle
    · rw [tip_x]
      change (sign b).val * Real.sqrt (1-((0 : ℝ)*y z)^2) = _
      simp
    · rw [tip_y]
      exact zero_mul _
  change proj (axes.symm (middle,radial 0 z,arc b 0 z)) = _
  rw [proj_axes,hr,ha,tip_fold]

theorem opposite (b : Bool) (d : I) (z : Circle) :
    contour b (d,-z) = flip (contour b (d,z)) := by
  have hr : radial d (-z) = neg (radial d z) := by
    apply Subtype.ext
    change d.val * x (-z) = -(d.val * x z)
    simp [x]
  have ha : arc b d (-z) = (arc b d z)⁻¹ := by
    apply eq_angle
    · rw [x_inv]
      change (sign b).val * Real.sqrt (1-(d.val*y (-z))^2) =
        (sign b).val * Real.sqrt (1-(d.val*y z)^2)
      simp [y]
    · rw [y_inv]
      change d.val * y (-z) = -(d.val * y z)
      simp [y]
  change axes.symm (middle,radial d (-z),arc b d (-z)) =
    flip (axes.symm (middle,radial d z,arc b d z))
  rw [flip_axes,hr,ha]

theorem regular (b : Bool) (d : I) (hd : d ≠ 0) (z : Circle) :
    proj (contour b (d,z)) ∉ branch := by
  change proj (axes.symm (middle,radial d z,arc b d z)) ∉ branch
  rw [proj_axes]
  intro h
  have dn : d.val ≠ 0 := fun e => hd (Subtype.ext e)
  obtain ⟨hx,hy⟩ := (raw_branch (radial d z).val (arc b d z)).mp h
  have h1 : x z = 0 := (mul_eq_zero.mp (show d.val * x z = 0 from hx)).resolve_left dn
  have h2 : y z = 0 := (mul_eq_zero.mp (show d.val * y z = 0 from hy)).resolve_left dn
  have := circle z
  simp [h1,h2] at this

theorem small (b : Bool) (N : Set Ball) (ho : IsOpen N) (hw : (middle,foot b) ∈ N) :
    ∃ d : I, d ≠ 0 ∧ ∀ z, proj (contour b (d,z)) ∈ N := by
  have sub : ({0} : Set I) ×ˢ (univ : Set Circle) ⊆ (proj.comp (contour b)) ⁻¹' N := by
    rintro ⟨d,z⟩ ⟨hd,-⟩
    change d = 0 at hd
    change proj (contour b (d,z)) ∈ N
    rwa [hd,base]
  obtain ⟨U,V,hU,-,hu,hv,h⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    (ho.preimage (proj.comp (contour b)).continuous) sub
  have ex : ∃ d ∈ U, d ≠ (0 : I) := by
    by_contra! hn
    have eq : U = {0} := Subset.antisymm (fun d hd => hn d hd) hu
    have hc : IsClopen U := ⟨eq.symm ▸ isClosed_singleton,hU⟩
    have h1 : (1 : I) ∈ U := (hc.eq_univ ⟨_,hu rfl⟩).symm ▸ mem_univ _
    exact one_ne_zero (hn 1 h1)
  obtain ⟨d,hd,he⟩ := ex
  exact ⟨d,he,fun z => h ⟨hd,hv (mem_univ z)⟩⟩

end Transverse
end Pillow
