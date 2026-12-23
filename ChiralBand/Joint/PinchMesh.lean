-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.RadialCover

@[expose] public section

/-! Relative refinement. The simplex sweep of Joint/RadialRefine.lean is applied
to a chain that need not be a cycle, and `relative_mesh` records the correction on
its boundary. `parts_scale` gives a mesh that is fine enough for a two-set open
cover. Joint/PinchMono.lean uses both to show that a small cycle bounding in the
full complex bounds in the pushout. -/
noncomputable section
namespace CapHomology.Mesh.Radial
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Simplicial Universal

theorem relative_mesh (n : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ u ∈ fine (Delta (n+1)) (n+1) ε, ∃ p : Q ⟶ (chains (simplex n)).X (n+1),
      ∀ (X : TopCat.{0}), (extend u X - 𝟙 _ - (chains X).d (n+1) n ≫ extend p X) ≫
        (chains X).d (n+1) n = 0 := by
  let X := simplex (n+1)
  let w := gen (universal (n+1))
  let b := w ≫ (chains X).d (n+1) n
  have hb : b ≫ (chains X).d n (n-1) = 0 := by
    unfold b
    rw [Category.assoc,d_comp_d,Limits.comp_zero]
  obtain ⟨δ,hd,hδ⟩ := shrink (X := Delta (n+1)) n ε he
  obtain ⟨η,hη,small⟩ := transfer (fine (Delta (n+1)) n δ) (fun z => by
    obtain ⟨r,hr,h⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous (realize z).hom.continuous) δ hd
    refine ⟨r,hr,fun y hy => ?_⟩
    apply Submodule.subset_span
    exact ⟨_,rfl,fun u v => h (hy u v)⟩) b
  obtain ⟨u,hu,p,hp⟩ := arbitrary_mesh n η hη
  have h : move ε (w + b ≫ extend p X) := by
    apply hδ
    change (w + b ≫ extend p X) ≫ (chains X).d (n+1) n ∈ fine (Delta (n+1)) n δ
    rw [Preadditive.add_comp,Category.assoc,← hp X b hb]
    change b + (b ≫ extend u X - b) ∈ fine (Delta (n+1)) n δ
    rw [add_comm b,sub_add_cancel]
    exact small u hu
  obtain ⟨u,hu,v,hv⟩ := h
  let A (X : TopCat.{0}) := extend u X - 𝟙 _ - (chains X).d (n+1) n ≫ extend p X
  have nat {X Y : TopCat.{0}} (f : X ⟶ Y) :
      A X ≫ (singular.map f).f (n+1) = (singular.map f).f (n+1) ≫ A Y := by
    unfold A
    rw [Preadditive.sub_comp,Preadditive.sub_comp,Preadditive.comp_sub,
      Preadditive.comp_sub,Category.id_comp,Category.comp_id,extend_nat,
      Category.assoc,extend_nat,← Category.assoc,← HomologicalComplex.Hom.comm,Category.assoc]
  have hh : v ≫ (chains (simplex (n+1))).d (n+2) (n+1) =
      gen (universal (n+1)) ≫ A (simplex (n+1)) := by
    unfold A
    rw [Preadditive.comp_sub,Preadditive.comp_sub,universal_eq,Category.comp_id,
      ← Category.assoc,sub_sub]
    exact hv.symm
  refine ⟨u,hu,p,fun Y => ?_⟩
  change A Y ≫ _ = _
  rw [← extend_boundary A nat v hh Y,Category.assoc,d_comp_d,Limits.comp_zero]

variable {X : Type} [TopologicalSpace X] (U V : Set X) (n : ℕ)

theorem parts_scale (hU : IsOpen U) (hV : IsOpen V) (cov : U ∪ V = Set.univ)
    (w : Q ⟶ Cn X n) :
    ∃ δ > 0, ∀ u ∈ fine (Delta n) n δ, w ≫ extend u (TopCat.of X) ∈ parts U V n := by
  have small (z : simplices (TopCat.of X) _⦋n⦌) : ∃ δ > 0,
      ∀ y : simplices (simplex n) _⦋n⦌,
        (∀ i j, dist (Cuts.value y i) (Cuts.value y j) < δ) →
          gen (post (realize z) y) ∈ parts U V n := by
    let F : Bool → Set (Delta n) := fun b => (realize z) ⁻¹' (if b then U else V)
    have op (b) : IsOpen (F b) := by
      apply IsOpen.preimage (realize z).hom.continuous
      cases b
      · exact hV
      · exact hU
    have cov' : Set.univ ⊆ ⋃ b, F b := by
      intro x _
      have h : realize z x ∈ U ∪ V := by rw [cov]; trivial
      rcases h with h|h
      · exact Set.mem_iUnion.mpr ⟨true,h⟩
      · exact Set.mem_iUnion.mpr ⟨false,h⟩
    obtain ⟨δ,hδ,hb⟩ := lebesgue_number_lemma_of_metric isCompact_univ op cov'
    refine ⟨δ,hδ,fun y hy => ?_⟩
    let a : Delta n := Classical.arbitrary _
    obtain ⟨b,h⟩ := hb (Cuts.value y a) (Set.mem_univ _)
    have hy' (i) : Cuts.value y i ∈ F b := h (hy i a)
    cases b
    · obtain ⟨v,hv⟩ := part V n (post (realize z) y) hy'
      exact ⟨0,v,by rw [Limits.zero_comp,zero_add,hv]⟩
    · obtain ⟨u,hu⟩ := part U n (post (realize z) y) hy'
      exact ⟨u,0,by rw [Limits.zero_comp,add_zero,hu]⟩
  exact transfer (parts U V n) small w

end CapHomology.Mesh.Radial
