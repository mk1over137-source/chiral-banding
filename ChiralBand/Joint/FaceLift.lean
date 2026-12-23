-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.FaceTurn
public import ChiralBand.Joint.FaceSplit

@[expose] public section

/-! Two of the boundary parametrizations lie in separate summands. -/
noncomputable section
namespace FreePlug.Projective
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology
open PlanePatch LensTower Chiral.Orient

theorem patch_face (b : Bool) (x : S3) : face (lead b) x ∈ patch b := by
  rw [show face (lead b) x = q (faceRep (lead b) x) from rfl,mag_sq]
  have t := (Puncture.sphere_iff _).mp x.prop
  cases b <;> norm_num [lead,faceRep] <;>
    nlinarith [sq_nonneg ‖x.val 0‖,sq_nonneg ‖x.val 1‖]

def localFace (b : Bool) : C(S3,↥(patch b)) :=
  ⟨fun x => ⟨face (lead b) x,patch_face b x⟩,(face _).continuous.subtype_mk _⟩

def left : chains (TopCat.of S3) ⟶ part false ⊞ part true :=
  singular.map (TopCat.ofHom (localFace false)) ≫ biprod.inl

def right : chains (TopCat.of S3) ⟶ part false ⊞ part true :=
  singular.map (TopCat.ofHom (localFace true)) ≫ biprod.inr

theorem left_edge : homologyMap left 3 ≫ homologyMap joinMap 3 = edge 1 := by
  rw [← homologyMap_comp,left,joinMap,Category.assoc,biprod.inl_desc,← singular.map_comp]
  rfl

theorem right_edge : homologyMap right 3 ≫ homologyMap joinMap 3 = edge 2 := by
  rw [← homologyMap_comp,right,joinMap,Category.assoc,biprod.inr_desc,← singular.map_comp]
  rfl

theorem separate (x y : H3 S3) (h : edge 1 x = edge 2 y) : edge 1 x = 0 := by
  have hi := join_iso
  have k : homologyMap left 3 x = homologyMap right 3 y := by
    apply (ModuleCat.mono_iff_injective (homologyMap joinMap 3)).mp (by infer_instance)
    rw [← left_edge,← right_edge] at h
    exact h
  let l : part false ⊞ part true ⟶ part false ⊞ part true := biprod.fst ≫ biprod.inl
  have el : left ≫ l = left := by simp [l,left]
  have er : right ≫ l = 0 := by simp [l,right]
  have k' : (homologyMap left 3 ≫ homologyMap l 3) x =
      (homologyMap right 3 ≫ homologyMap l 3) y :=
    congrArg (homologyMap l 3).hom k
  rw [← homologyMap_comp,← homologyMap_comp,el,er,homologyMap_zero] at k'
  change homologyMap left 3 x = 0 at k'
  rw [← left_edge]
  exact (congrArg (homologyMap joinMap 3).hom k').trans (map_zero _)

end FreePlug.Projective
