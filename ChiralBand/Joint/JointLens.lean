-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.JointAtlas

@[expose] public section

/-! The sphere charts descend through the lens covering and work on each separate copy. -/
noncomputable section
namespace Chiral.Joint
open Topology Set LensTower FreePlug

theorem slice_open {A : Type} [TopologicalSpace A] {n : ℕ} (i : Fin n) :
    IsOpenEmbedding (fun x : A => (i,x)) := by
  refine ⟨IsEmbedding.of_comp (continuous_const.prodMk continuous_id) continuous_snd
    IsEmbedding.id,?_⟩
  rw [show range (fun x : A => (i,x)) = Prod.fst ⁻¹' ({i} : Set (Fin n)) by
    ext p
    exact ⟨fun ⟨x,h⟩ => congrArg Prod.fst h.symm,fun h => ⟨p.2,Prod.ext (Eq.symm h) rfl⟩⟩]
  exact (isOpen_discrete _).preimage continuous_fst

theorem copyCharts (n : ℕ) (A : Type) [TopologicalSpace A] [ChartedSpace Model3 A] :
    Nonempty (ChartedSpace Model3 (Fin n × A)) := by
  have h : IsLocalHomeomorph (Prod.snd : Fin n × A → A) := by
    rintro ⟨i,x⟩
    let j : A → Fin n × A := fun a => (i,a)
    have idloc : IsLocalHomeomorphOn (Prod.snd ∘ j) univ :=
      IsOpenEmbedding.id.isLocalHomeomorph.isLocalHomeomorphOn
    exact (idloc.of_comp_right (slice_open i).isLocalHomeomorph.isLocalHomeomorphOn)
      (i,x) ⟨x,mem_univ x,rfl⟩
  let via : ChartedSpace A (Fin n × A) :=
    { atlas := univ
      chartAt := fun x => (h.localInverseAt x).symm
      mem_chart_source := fun _ => h.self_mem_localInverseAt_target
      chart_mem_atlas := fun _ => Set.mem_univ _ }
  exact ⟨ChartedSpace.comp Model3 A _⟩

theorem sphereCharts : Nonempty (ChartedSpace Model3 S3) := by
  have : Fact (Module.finrank ℝ LensTower.V = 3 + 1) := ⟨dimV⟩
  exact ⟨EuclideanSpace.instChartedSpaceSphere⟩

theorem lens9Charts : Nonempty (ChartedSpace Model3 L9) := by
  obtain ⟨c⟩ := sphereCharts
  exact ⟨covering9.isCoveringMap.isLocalHomeomorph.chartedSpace
    covering9.toIsQuotientMap.surjective⟩

end Chiral.Joint
