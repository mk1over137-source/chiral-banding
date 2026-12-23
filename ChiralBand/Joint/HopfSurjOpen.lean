-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.HopfSurjGlue

@[expose] public section

/-! The Mayer–Vietoris probe reads the sign of the boundary on the right. -/
noncomputable section
namespace Chiral.HopfSurj
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology
open Pinch Relative Orient Join LocalLift
open FreePlug FreePlug.Detect
open CapHomology.OpenCover

variable {X : Type} [TopologicalSpace X] (s t : Set X)

def incl (s : Set X) : C(↥s,X) := ⟨Subtype.val,continuous_subtypeVal⟩

abbrev intoLeft : C(↥(s ∩ t),↥s) :=
  ⟨fun x => ⟨x.val,x.prop.1⟩,continuous_subtypeVal.subtype_mk _⟩

abbrev intoRight : C(↥(s ∩ t),↥t) :=
  ⟨fun x => ⟨x.val,x.prop.2⟩,continuous_subtypeVal.subtype_mk _⟩

theorem patch_exact :
    (glueSequence (inc (intoLeft s t)) (inc (intoRight s t))).ShortExact := by
  have := mono_inc (intoLeft s t) (fun _ _ h => Subtype.ext (congrArg (fun x : ↥s => (x.val : X)) h))
  exact glueExact _ _

variable (q : QuasiIsoAt (comparison s t) 4)

def probe : H4 X →ₗ[ℚ] H3 ↥(s ∩ t) :=
  -(@boundary₄ X _ _ (patch_exact s t) (comparison s t) q).hom

theorem probe_injective (hs : IsZero (H4 ↥s)) (ht : IsZero (H4 ↥t)) :
    Function.Injective (probe s t q) := by
  have h := @boundary₄_mono X _ _ (patch_exact s t) (comparison s t) q (sumZero 4 hs ht)
  have k := (ModuleCat.mono_iff_injective _).mp h
  intro x y e
  apply k
  exact neg_injective e

theorem probe_eval (u : Cn ↥s 4) (v : Cn ↥t 4) (w : Cn ↥(s ∩ t) 3) (hw : bd w = 0)
    (hu : bd u = -send (intoLeft s t) w) (hv : bd v = send (intoRight s t) w) :
    probe s t q (ev X (send (incl s) u + send (incl t) v)) = value w hw := by
  have b := pair_lift_bd (inc (intoLeft s t)) (inc (intoRight s t)) u v w hu hv
  have e : pairLift u v ≫
      (glueSequence (inc (intoLeft s t)) (inc (intoRight s t))).g.f 4 ≫ (comparison s t).f 4 =
      -(send (incl s) u + send (incl t) v) :=
    pair_lift_sum _ _ u v (inc (incl s)) (inc (incl t))
      (by unfold inc; rw [← singular.map_comp,← singular.map_comp]; rfl)
  have y := @boundary₄_eval X _ _ (patch_exact s t) (comparison s t) q (pairLift u v) w b _ e hw
  rw [map_neg,map_neg] at y
  exact y

end Chiral.HopfSurj
