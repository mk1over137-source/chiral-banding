-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.JointAtlas
public import ChiralBand.Joint.PlaneHome
public import ChiralBand.Joint.PlugProjectiveFaces

@[expose] public section

/-! Away from the attaching spheres the two projective patches are open in complex two-space. -/
noncomputable section
namespace Chiral.Joint
open Topology Set PlanePatch FreePlug

def strictBag : Set Pair := {w | 1 < ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 ∧ ‖w.1‖ < 2 ∧
  2 * ‖w.1‖ ^ 2 + 3 * ‖w.2‖ ^ 2 < 10}

theorem strict_open : IsOpen strictBag := by
  change IsOpen ({w : Pair | 1 < ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2} ∩
    ({w : Pair | ‖w.1‖ < 2} ∩ {w : Pair | 2 * ‖w.1‖ ^ 2 + 3 * ‖w.2‖ ^ 2 < 10}))
  refine IsOpen.inter (isOpen_lt continuous_const ?_) (IsOpen.inter
    (isOpen_lt continuous_fst.norm continuous_const) (isOpen_lt ?_ continuous_const)) <;> fun_prop

theorem strict_sub : strictBag ⊆ Bag false :=
  fun _ h => ⟨h.1.le,h.2.1.le,h.2.2,by simp⟩

theorem patch_embed (i : Bool) :
    IsOpenEmbedding ((Subtype.val : ↥(region i false) → FreePlug.Plane) ∘ chart i false) := by
  have hr : IsOpen (region i false) := by simpa [region] using patch_open i
  exact hr.isOpenEmbedding_subtypeVal.comp (chart i false).isOpenEmbedding

theorem strict_of_away (i : Bool) (w : ↥(Bag false))
    (h : q (point i false w) ∈ away (seams face)) : w.val ∈ strictBag := by
  have bound (k : Fin 3) : ‖lift i w.val k‖ < 2 := by
    refine lt_of_le_of_ne (((frame_iff _).mp (point i false w).prop).1 k) ?_
    exact fun e => h ((face_seams_range _).mpr ⟨k,e⟩)
  have a := bound (lead i)
  have b := bound 0
  rw [lift_zero] at b
  exact ⟨by nlinarith [lead_norm i false w,norm_nonneg (lift i w.val (lead i))],
    b,w.prop.2.2.1⟩

theorem strict_chart (x : ↥strictBag) : HasChart x := by
  let e : Cap.Model ≃L[ℝ] Pair := ContinuousLinearEquiv.ofFinrankEq (by
    simp [Cap.Model,Pair,Module.finrank_prod,Complex.finrank_real_complex])
  let : ChartedSpace Cap.Model Pair := e.toHomeomorph.chartedSpace
  exact chart_part strict_open x.prop ⟨chartAt Cap.Model x.val,mem_chart_source _ _⟩

theorem strict_forward (i : Bool) (w : ↥(Bag false)) (h : w.val ∈ strictBag) :
    HasChart (q (point i false w)) := by
  have j := IsOpenEmbedding.inclusion strict_sub (strict_open.preimage continuous_subtypeVal)
  have hc : HasChart w := chart_down j.isLocalHomeomorph (strict_chart ⟨w.val,h⟩)
  change HasChart (((Subtype.val : ↥(region i false) → FreePlug.Plane) ∘ chart i false) w)
  exact chart_down (patch_embed i).isLocalHomeomorph hc

theorem planeChart (p : FreePlug.Plane) (hp : p ∈ away (seams face)) : HasChart p := by
  have cover : ∃ i, p ∈ region i false := by
    have h : p ∈ patch false ∪ patch true := patch_cover.symm ▸ mem_univ p
    rcases h with h|h
    · exact ⟨false,h,by simp⟩
    · exact ⟨true,h,by simp⟩
  obtain ⟨i,hi⟩ := cover
  obtain ⟨w,hw⟩ := (chart i false).surjective ⟨p,hi⟩
  have eq : q (point i false w) = p := congrArg Subtype.val hw
  have h := strict_of_away i w (eq.symm ▸ hp)
  rw [← eq]
  exact strict_forward i w h

end Chiral.Joint
