-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.OrientSphere
public import ChiralBand.Joint.PlaneBound
public import ChiralBand.Joint.PlugFaces

@[expose] public section

/-! The coordinate cycle carries each oriented face parametrization to the next. -/
noncomputable section
namespace FreePlug.Projective
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology
open PlanePatch LensTower Chiral.Orient

def perm (x : Frame) : Frame :=
  ⟨fun j => x.val (j - 1), (frame_iff _).mpr (by
    obtain ⟨h,e⟩ := (frame_iff x.val).mp x.prop
    refine ⟨fun j => h _,?_⟩
    rw [Fin.sum_univ_three] at e ⊢
    change ‖x.val 2‖ ^ 2 + ‖x.val 0‖ ^ 2 + ‖x.val 1‖ ^ 2 = 5
    linarith)⟩

def cycle : C(Plane,Plane) where
  toFun := Quotient.lift (fun v => q (perm v)) (by
    intro x y e
    obtain ⟨a,rfl⟩ := (qeq x y).mp (Quotient.sound e)
    exact (qeq _ _).mpr ⟨a,rfl⟩)
  continuous_toFun := by
    apply FreePlug.quotient.continuous_iff.mpr
    apply FreePlug.quotient.continuous.comp (f := perm)
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact (continuous_apply (i-1)).comp continuous_subtypeVal

theorem cycle_cube (x : Plane) : cycle (cycle (cycle x)) = x := by
  obtain ⟨v,rfl⟩ := FreePlug.quotient.surjective x
  apply congrArg q (show perm (perm (perm v)) = v from ?_)
  apply Subtype.ext
  funext j
  fin_cases j <;> rfl

theorem cycle_face (i : Fin 3) : cycle.comp (face i) = face (i+1) := by
  apply ContinuousMap.ext
  intro x
  apply congrArg q (show perm (faceRep i x) = faceRep (i+1) x from ?_)
  apply Subtype.ext
  funext j
  fin_cases i <;> fin_cases j <;> rfl

def action : H3 Plane ⟶ H3 Plane := homologyMap (singular.map (TopCat.ofHom cycle)) 3

def edge (i : Fin 3) : H3 S3 ⟶ H3 Plane := homologyMap (singular.map (TopCat.ofHom (face i))) 3

theorem step (i : Fin 3) : edge i ≫ action = edge (i+1) := by
  unfold edge action
  rw [← homologyMap_comp,← singular.map_comp]
  change homologyMap (singular.map (TopCat.ofHom (cycle.comp (face i)))) 3 = _
  rw [cycle_face]

theorem period (x : H3 Plane) : action (action (action x)) = x := by
  change (action ≫ action ≫ action) x = x
  unfold action
  rw [← homologyMap_comp,← homologyMap_comp,← singular.map_comp,← singular.map_comp]
  have e : TopCat.ofHom cycle ≫ TopCat.ofHom cycle ≫ TopCat.ofHom cycle = 𝟙 _ :=
    TopCat.hom_ext (ContinuousMap.ext cycle_cube)
  rw [e,singular.map_id,homologyMap_id]
  rfl

end FreePlug.Projective
