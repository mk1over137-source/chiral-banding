-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.VanNatural
public import ChiralBand.Joint.VanCone
public import ChiralBand.Joint.HopfPCone

@[expose] public section

/-! Change of attaching space along S³ → L₃ does not change H₂ over ℚ.
Descend a functional from the Hopf cone and compare its square on sectors. -/
noncomputable section
namespace FreePlug.Van
open CategoryTheory HomologicalComplex
open LensTower CapHomology Chiral Chiral.Pinch Chiral.Pinch.Hopf
open Calibration Relative Orient LocalForm DoubleCyl LocalLift

def quotient3 : C(S3,L3) := ⟨q3,covering3.toIsQuotientMap.continuous⟩
abbrev rim3 := shellOuter.comp quotient3

theorem down : shellOuter.comp quotient3 = (ContinuousMap.id _).comp rim3 := rfl

theorem across : hopf.comp doubleMap = coned.comp rim3 :=
  ContinuousMap.ext fun x => (coned_outer x).symm

theorem down_bijective : Function.Bijective (induced (inducedCone down)) := by
  have e : ⇑(induced (inducedCone down)) ∘ induced (includeCap rim3) =
      induced (includeCap shellOuter) := by
    funext x
    rw [Function.comp_apply,induced_comp]
    rfl
  have q : Function.Bijective (⇑(induced (inducedCone down)) ∘ induced (includeCap rim3)) := by
    rw [e]
    exact includeCap_bijective _ Mesh.lens_three
  refine ⟨?_,Function.Surjective.of_comp q.surjective⟩
  intro x y h
  have onto := (includeCap_bijective rim3 PlanePatch.sphere_bounds.1).surjective
  obtain ⟨a,rfl⟩ := onto x
  obtain ⟨b,rfl⟩ := onto y
  exact congrArg _ (q.injective h)

def downIso : H2 (Cone rim3) ≃ₗ[ℚ] H2 ShellCone :=
  LinearEquiv.ofBijective _ down_bijective

def shell (a : Dual (Cone hopf)) : Dual ShellCone :=
  (pull (inducedCone across) a).comp downIso.symm.toLinearMap

theorem shell_pull (a : Dual (Cone hopf)) :
    pull (inducedCone down) (shell a) = pull (inducedCone across) a :=
  LinearMap.ext fun x => congrArg (pull (inducedCone across) a) (downIso.symm_apply_apply x)

theorem compare (a : Dual (Cone hopf)) (v : H4 (Cone rim3)) :
    sqr (push4 (inducedCone down) v) (shell a) = sqr (push4 (inducedCone across) v) a := by
  rw [← pull_sqr,shell_pull,pull_sqr]

theorem send_identity {X : Type} [TopologicalSpace X] {n : ℕ} (t : Cn X n) :
    send (ContinuousMap.id X) t = t := by
  unfold send inc
  have eq : TopCat.ofHom (ContinuousMap.id X) = 𝟙 (TopCat.of X) := rfl
  rw [eq,singular.map_id,id_f,Category.comp_id]

variable (z : Cn S3 3) (hz : bd z = 0) (t : Cn (Cone (seams inner)) 4)
  (ht : bd t = send shellOuter (send quotient3 z))

include ht in
theorem rim_bound : bd t = send rim3 z := by rw [ht,send_comp]

include ht in
theorem hopf_bound : bd (send coned t) = send hopf (send doubleMap z) :=
  change_boundary across z t (rim_bound z t ht)

theorem sector_compare (a : Dual (Cone hopf)) :
    sqr (closedSector shellOuter (send quotient3 z) (pushed_closed quotient3 z hz) t ht)
      (shell a) = sqr (closedSector hopf (send doubleMap z) (pushed_closed doubleMap z hz)
        (send coned t) (hopf_bound z t ht)) a := by
  have e := compare a (closedSector rim3 z hz t (rim_bound z t ht))
  rw [natural down z hz t (rim_bound z t ht),natural across z hz t (rim_bound z t ht)] at e
  simpa only [send_identity] using e

theorem left_triangle : shellOuter.comp (ContinuousMap.id L3) = turnLeft.comp rim := rfl

variable (u : Cn Upper 4) (hu : bd u = send rim (send quotient3 z))

include hu in
theorem left_bound : bd (send turnLeft u) = send shellOuter (send quotient3 z) := by
  rw [bd_send,hu,send_comp]
  rfl

theorem left_sector :
    push4 toShell (closedSector rim (send quotient3 z) (pushed_closed quotient3 z hz) u hu) =
      closedSector shellOuter (send quotient3 z) (pushed_closed quotient3 z hz)
        (send turnLeft u) (left_bound z u hu) := by
  have e := natural left_triangle (send quotient3 z) (pushed_closed quotient3 z hz) u hu
  rw [show inducedCone left_triangle = toShell from rfl] at e
  simpa only [send_identity] using e

theorem upper_compare (a : Dual (Cone hopf)) :
    sqr (push4 toShell (closedSector rim (send quotient3 z) (pushed_closed quotient3 z hz)
      u hu)) (shell a) =
        sqr (closedSector hopf (send doubleMap z) (pushed_closed doubleMap z hz)
          (send coned (send turnLeft u))
          (hopf_bound z (send turnLeft u) (left_bound z u hu))) a := by
  rw [left_sector z hz u hu,sector_compare z hz]

end FreePlug.Van
