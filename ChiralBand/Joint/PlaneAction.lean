-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PlaneBound
public import ChiralBand.Joint.LensTowerPi

@[expose] public section

/-! The free diagonal rotations on the projective piece act trivially
on rational homology. Intermediate angles need only preserve the piece. -/
noncomputable section
namespace PlanePatch
open FreePlug Topology Metric LensTower
open scoped ComplexConjugate unitInterval

open CategoryTheory HomologicalComplex CapHomology

def turn (a : Circle) (v : Frame) : Frame :=
  ⟨fun i => (a : ℂ) ^ i.val * v.val i,(frame_iff _).mpr (by
    simp only [norm_mul,norm_pow,a.norm_coe,one_pow,one_mul]
    exact (frame_iff _).mp v.prop)⟩

def turnPlane (a : Circle) : Plane → Plane :=
  Quotient.lift (fun v => q (turn a v)) (by
    intro x y e
    obtain ⟨u,rfl⟩ := (qeq x y).mp (Quotient.sound e)
    refine (qeq _ _).mpr ⟨u,Subtype.ext ?_⟩
    funext i
    simp [phase,turn,mul_left_comm])

theorem turn_cont : Continuous (fun z : Circle × Plane => turnPlane z.1 z.2) := by
  have h : IsQuotientMap (Prod.map (id : Circle → Circle) q) :=
    .of_surjective_continuous (Function.surjective_id.prodMap FreePlug.quotient.surjective)
      (continuous_id.prodMap FreePlug.quotient.continuous)
  apply h.continuous_iff.mpr
  refine FreePlug.quotient.continuous.comp
    (show Continuous (fun z : Circle × Frame => turn z.1 z.2) from ?_)
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  exact ((continuous_subtypeVal.comp continuous_fst).pow i.val).mul
    ((continuous_apply i).comp (continuous_subtypeVal.comp continuous_snd))

def actionMap (h : H) : C(Plane,Plane) := ⟨fun x => h • x,continuous_const_smul h⟩

def actionHomotopy (h : H) : (actionMap h).Homotopy (ContinuousMap.id Plane) := by
  let p := PathConnectedSpace.somePath (rootCircle h) 1
  exact {
    toFun := fun z => turnPlane (p z.1) z.2
    continuous_toFun := turn_cont.comp ((p.continuous.comp continuous_fst).prodMk continuous_snd)
    map_zero_left := by
      intro x
      rw [p.source]
      obtain ⟨v,rfl⟩ := FreePlug.quotient.surjective x
      rfl
    map_one_left := by
      intro x
      rw [p.target]
      obtain ⟨v,rfl⟩ := FreePlug.quotient.surjective x
      exact congrArg q (show turn 1 v = v by
        apply Subtype.ext
        funext i
        simp [turn]) }

theorem plane_action_homology (h : H) (n : ℕ) :
    homologyMap (singular.map (TopCat.ofHom (actionMap h))) n = 𝟙 _ := by
  have H' : TopCat.Homotopy (TopCat.ofHom (actionMap h)) (𝟙 (TopCat.of Plane)) :=
    actionHomotopy h
  exact (TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor H' Q n).trans
    (by change homologyMap (singular.map (𝟙 (TopCat.of Plane))) n = _
        rw [singular.map_id,homologyMap_id])

theorem chart_simple (i : Bool) : IsSimplyConnected (patch i) :=
  (patchEquiv i).simplyConnectedSpace

theorem overlap_connected : IsPathConnected (patch false ∩ patch true) := by
  apply isPathConnected_iff_pathConnectedSpace.mpr
  let e := overlapEquiv.trans PiHandle.roundCircle.toHomotopyEquiv
  have sub (x : ↥(patch false ∩ patch true)) : Joined (e.invFun (e.toFun x)) x := by
    obtain ⟨D⟩ := e.left_inv
    exact ⟨⟨⟨fun t => D (t,x),D.continuous.comp (continuous_id.prodMk continuous_const)⟩,
      D.map_zero_left x,D.map_one_left x⟩⟩
  refine ⟨⟨e.invFun 1⟩,?_⟩
  intro x y
  exact (sub x).symm.trans
    (((PathConnectedSpace.joined (e.toFun x) (e.toFun y)).map e.invFun.continuous).trans (sub y))

theorem connected : PathConnectedSpace Plane := by
  apply pathConnectedSpace_iff_univ.mpr
  rw [← patch_cover]
  exact (chart_simple false).isPathConnected.union (chart_simple true).isPathConnected
    overlap_connected.nonempty

end PlanePatch
