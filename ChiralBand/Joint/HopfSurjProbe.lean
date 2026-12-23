-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.HopfSurjCompare

@[expose] public section

/-! For a cone, the Mayer–Vietoris map to the overlap followed by the
projection back to the attaching space recovers the original seam class. -/
noncomputable section
namespace Chiral.HopfSurj
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology
open Pinch Relative Orient Join LocalLift
open FreePlug FreePlug.Detect
open DoubleCyl
open scoped unitInterval

variable {L A : Type} [TopologicalSpace L] [TopologicalSpace A] (g : C(L,A))

theorem patches : QuasiIsoAt (OpenCover.comparison (up g) (down g)) 4 := by
  have := OpenCover.quasi_comparison (up g) (down g) (openU _ _) (openV _ _) (union _ _)
  infer_instance

def seam : H4 (Cone g) →ₗ[ℚ] H3 L :=
  (pushThree (rO (pt L) g)).comp (probe (up g) (down g) (patches g))

theorem seam_injective (ha : IsZero (H4 A)) : Function.Injective (seam g) := by
  have e : Mono (homologyMap (inc (rO (pt L) g)) 3) :=
    inferInstanceAs (Mono (homologyIso (overlap (pt L) g) 3).hom)
  have he : Function.Injective (pushThree (rO (pt L) g)) :=
    (ModuleCat.mono_iff_injective _).mp e
  have hu := (contractibleHomology Unit 4 (by decide)).of_iso (homologyIso (eU (pt L) g) 4)
  have hv := ha.of_iso (homologyIso (eV (pt L) g) 4)
  exact he.comp (probe_injective _ _ (patches g) hu hv)

theorem seam_sector (z : Cn L 3) (hz : bd z = 0) (a : Cn A 4) (ha : bd a = send g z) :
    seam g (closedSector g z hz a ha) = value z hz := by
  rw [seam,LinearMap.comp_apply,← sector_value g z hz a ha,
    probe_eval _ _ _ _ _ _ (pushed_closed (equator g) z hz)
      (upper_bd g z hz a ha) (lower_bd g z hz a ha),
    move _ _ hz,push_comp,equator_left]
  have h : TopCat.ofHom (ContinuousMap.id L) = 𝟙 _ := rfl
  unfold pushThree inc
  rw [h,singular.map_id,homologyMap_id]
  rfl

end Chiral.HopfSurj
