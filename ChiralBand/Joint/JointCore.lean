-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.JointAtlas
public import ChiralBand.Joint.JointTrace

@[expose] public section

/-! Use the enlarged polar block to chart the handle, including the old attaching face. -/
noncomputable section
namespace Chiral.Joint
open Topology Set CapHomology CapHomology.RealHandle CapHomology.RealHandle.Ordinary
open scoped unitInterval

variable {W X : Type} [TopologicalSpace W] [TopologicalSpace X] {j : C(S1 × S1,X)}
  (B : Dual.Block j W)

def radii : C(Dual.Forward.Params,↥Core × ↥Core) :=
  ⟨fun z => (polar z.1 z.2.2.1,polar z.2.1 z.2.2.2),by unfold polar; fun_prop⟩

theorem radii_quot : IsQuotientMap radii := by
  apply IsQuotientMap.of_surjective_continuous _ radii.continuous
  rintro ⟨x,y⟩
  obtain ⟨s,a,rfl⟩ := polar_onto x
  obtain ⟨t,b,rfl⟩ := polar_onto y
  exact ⟨(s,t,a,b),rfl⟩

theorem same_point (u v : Dual.Forward.Params) : B.h u = B.h v ↔ radii u = radii v := by
  rcases u with ⟨s,t,a,b⟩
  rcases v with ⟨s',t',a',b'⟩
  change _ ↔ (polar s a,polar t b) = (polar s' a',polar t' b')
  rw [B.eq,Prod.mk.injEq,polar_eq,polar_eq]
  tauto

def blockMap : C(↥Core × ↥Core,W) :=
  radii_quot.lift B.h (fun _ _ => (same_point B _ _).mpr)

theorem on_radii (u : Dual.Forward.Params) : blockMap B (radii u) = B.h u :=
  DFunLike.congr_fun (radii_quot.lift_comp B.h (fun _ _ => (same_point B _ _).mpr)) u

theorem block_inj : Function.Injective (blockMap B) := by
  intro x y e
  obtain ⟨u,rfl⟩ := radii_quot.surjective x
  obtain ⟨v,rfl⟩ := radii_quot.surjective y
  rw [on_radii,on_radii] at e
  exact (same_point B u v).mp e

def inside : Set (↥Core × ↥Core) := {p | ‖p.1.val‖ < 1 ∧ ‖p.2.val‖ < 1}

theorem inside_open : IsOpen inside :=
  (isOpen_lt (continuous_subtypeVal.comp continuous_fst).norm continuous_const).inter
    (isOpen_lt (continuous_subtypeVal.comp continuous_snd).norm continuous_const)

theorem in_block (u : Dual.Forward.Params) :
    B.h u ∈ blockMap B '' inside ↔ u.2.2.1 < 1 ∧ u.2.2.2 < 1 := by
  rw [← on_radii,← mem_preimage,preimage_image_eq _ (block_inj B)]
  change ‖(polar u.1 u.2.2.1).val‖ < 1 ∧ ‖(polar u.2.1 u.2.2.2).val‖ < 1 ↔ _
  rw [norm_polar,norm_polar]
  rfl

theorem block_open [CompactSpace X] [T2Space W] : IsOpen (blockMap B '' inside) := by
  have hq : IsQuotientMap (Sum.elim B.p B.h) := by
    refine IsQuotientMap.of_surjective_continuous ?_ (B.p.continuous.sumElim B.h.continuous)
    intro w
    rcases B.cover w with ⟨v,rfl⟩|⟨v,rfl⟩
    · exact ⟨.inl v,rfl⟩
    · exact ⟨.inr v,rfl⟩
  rw [← hq.isOpen_preimage,isOpen_sum_iff]
  change IsOpen (B.p ⁻¹' (blockMap B '' inside)) ∧ IsOpen (B.h ⁻¹' (blockMap B '' inside))
  have h : B.p ⁻¹' (blockMap B '' inside) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro ⟨x,u⟩ ⟨p,hp,e⟩
    obtain ⟨⟨s,t,a,b⟩,rfl⟩ := radii_quot.surjective p
    rw [on_radii] at e
    have eq := ((B.seam x u s t a b).mp e.symm).2.1
    have lt : ‖(polar s a).val‖ < 1 := hp.1
    rw [norm_polar,eq] at lt
    exact lt_irrefl (1 : ℝ) lt
  rw [h,show B.h ⁻¹' (blockMap B '' inside) = radii ⁻¹' inside by
    rw [show (B.h : Dual.Forward.Params → W) = blockMap B ∘ radii from
      (funext (on_radii B)).symm]
    exact congrArg (fun s => radii ⁻¹' s) (preimage_image_eq inside (block_inj B))]
  exact ⟨isOpen_empty,inside_open.preimage radii.continuous⟩

abbrev BiPlane := SphereCuts.R 2 × SphereCuts.R 2

def coord (x : ↥inside) : BiPlane := (x.val.1.val,x.val.2.val)

theorem coord_open : IsOpenEmbedding coord := by
  have hc : IsEmbedding coord :=
    (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal).comp IsEmbedding.subtypeVal
  refine ⟨hc,?_⟩
  have eq : range coord = {z : BiPlane | ‖z.1‖ < 1 ∧ ‖z.2‖ < 1} := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact x.prop
    · rintro ⟨hx,hy⟩
      exact ⟨⟨(⟨z.1,mem_closedBall_zero_iff.mpr hx.le⟩,
        ⟨z.2,mem_closedBall_zero_iff.mpr hy.le⟩),hx,hy⟩,rfl⟩
  rw [eq]
  exact (isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const)

theorem block_chart [CompactSpace X] [T2Space W] (u : Dual.Forward.Params)
    (h : u.2.2.1 < 1 ∧ u.2.2.2 < 1) : HasChart (B.h u) := by
  let e : Cap.Model ≃L[ℝ] BiPlane := ContinuousLinearEquiv.ofFinrankEq
    (by simp [Cap.Model,BiPlane,SphereCuts.R,Module.finrank_prod])
  let model : ChartedSpace Cap.Model BiPlane := e.toHomeomorph.chartedSpace
  let charts := Cap.liftCharts coord_open.isLocalHomeomorph
  have he : IsOpenEmbedding (blockMap B ∘ (Subtype.val : ↥inside → _)) := by
    refine ⟨((blockMap B).continuous.isClosedEmbedding (block_inj B)).isEmbedding.comp
      IsEmbedding.subtypeVal,?_⟩
    rw [range_comp,Subtype.range_val]
    exact block_open B
  obtain ⟨p,hp,eq⟩ := (in_block B u).mpr h
  rw [← eq]
  exact chart_down he.isLocalHomeomorph (w := ⟨p,hp⟩) ⟨chartAt Cap.Model _,mem_chart_source _ _⟩

end Chiral.Joint
