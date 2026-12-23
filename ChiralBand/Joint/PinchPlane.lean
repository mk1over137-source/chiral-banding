-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PinchNest
public import ChiralBand.Joint.PlugLine

@[expose] public section

/-! The projective patch maps to the projective plane by its original
homogeneous coordinates (`planeIn`). The map extends to `PlaneCone`
(`planeMap`). On the cones over the three spherical boundaries the lift
`faceLift` runs in a straight line from (2,2,2) to the boundary point, and
one coordinate stays equal to 2. -/
noncomputable section
namespace Chiral.Pinch
open DoubleCyl FreePlug LensTower Topology
open scoped unitInterval

/-- Projectivization equipped with the quotient topology of punctured ℂ³. -/
def CP2 := Projectivization ℂ F

abbrev Punctured := {v : F // v ≠ 0}
def project : Punctured → CP2 := Projectivization.mk' ℂ

instance : TopologicalSpace CP2 := TopologicalSpace.coinduced project inferInstance

theorem project_quotient : IsQuotientMap project := by
  refine ⟨⟨rfl⟩,?_⟩
  intro x
  change Projectivization ℂ F at x
  exact ⟨⟨x.rep,x.rep_ne_zero⟩,Projectivization.mk_rep x⟩

theorem frame_ne_zero (v : Frame) : v.val ≠ 0 := by
  intro h
  have e := ((frame_iff _).mp v.prop).2
  simp [h] at e

def coordinates (v : Frame) : Punctured := ⟨v.val,frame_ne_zero v⟩

def planeIn : C(Plane,CP2) := by
  let f : Plane → CP2 := Quotient.lift (fun v => project (coordinates v)) (by
    intro v w h
    obtain ⟨z,hz⟩ := (qeq v w).mp (Quotient.sound h)
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨z.val,congrArg Subtype.val hz⟩)
  refine ⟨f,FreePlug.quotient.continuous_iff.mpr ?_⟩
  exact project_quotient.continuous.comp (continuous_subtypeVal.subtype_mk _ :
    Continuous coordinates)

def faceLift (z : Seams × I) : F := fun k =>
  2 + (z.2.val : ℂ) * (faceVec z.1.1 z.1.2 k - 2)

theorem faceLift_axis (z : Seams × I) : faceLift z z.1.1 = 2 := by
  simp [faceLift,faceVec]

theorem faceLift_ne (z : Seams × I) : faceLift z ≠ 0 := by
  intro h
  have e := faceLift_axis z
  simp [h] at e

theorem continuous_faceLift : Continuous faceLift := by
  have he : Continuous (fun z : Fin 3 × S3 => faceVec z.1 z.2) := by
    apply continuous_prod_of_discrete_left.mpr
    intro i
    apply continuous_pi
    intro k
    simp only [faceVec]
    generalize k-i = j
    fin_cases j <;> simp <;> fun_prop
  have hf : Continuous (fun z : Seams × I => faceVec z.1.1 z.1.2) :=
    he.comp (continuous_fst : Continuous (fun z : Seams × I => z.1))
  apply continuous_pi
  intro k
  exact continuous_const.add ((Complex.continuous_ofReal.comp
    (continuous_subtypeVal.comp continuous_snd)).mul
    (((continuous_apply k).comp hf).sub continuous_const))

def centerFrame : Punctured := ⟨fun _ => 2,fun h => by
  have he : (2 : ℂ) = 0 := congrFun h 0
  norm_num at he⟩

def planeMap : C(PlaneCone,CP2) :=
  desc (pt Seams) (seams face) (ContinuousMap.const Unit (project centerFrame))
    planeIn ⟨fun z => project ⟨faceLift z,faceLift_ne _⟩,
      project_quotient.continuous.comp (continuous_faceLift.subtype_mk _)⟩
    (by
      intro z
      apply congrArg project
      apply Subtype.ext
      funext i
      simp [centerFrame,faceLift])
    (by
      intro z
      change project _ = project (coordinates (faceRep z.1 z.2))
      apply congrArg project
      apply Subtype.ext
      funext i
      simp [coordinates,faceRep,faceLift])

@[simp] theorem planeMap_on_cap (a : Plane) :
    planeMap (includeCap (seams face) a) = planeIn a := rfl

@[simp] theorem planeMap_on_cone (z : Seams × I) :
    planeMap (mid (pt Seams) (seams face) z) = project ⟨faceLift z,faceLift_ne _⟩ :=
  desc_mid _ _ _ _ _ _ _ _

end Chiral.Pinch
