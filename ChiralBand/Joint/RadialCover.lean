-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.RadialRefine
public import ChiralBand.Joint.CapMeshOpen

@[expose] public section

/-! Represent a given cycle by a sum of chains in the two open sets.
The two chains need not be individually closed. -/
noncomputable section
namespace CapHomology.Mesh.Radial
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Simplicial Universal

variable {X : Type} [TopologicalSpace X] (U V : Set X) (n : ℕ)

abbrev incl (U : Set X) := (singular.map (OpenCover.into U)).f n

def parts : Submodule ℚ (Q ⟶ Cn X n) where
  carrier := {w | ∃ (u : Q ⟶ Cn ↥U n) (v : Q ⟶ Cn ↥V n),
    w = u ≫ incl n U + v ≫ incl n V}
  zero_mem' := ⟨0,0,by simp⟩
  add_mem' := by
    rintro _ _ ⟨u,v,rfl⟩ ⟨x,y,rfl⟩
    exact ⟨u+x,v+y,by rw [Preadditive.add_comp,Preadditive.add_comp]; abel⟩
  smul_mem' := by
    rintro c _ ⟨u,v,rfl⟩
    exact ⟨c • u,c • v,by rw [Linear.smul_comp,Linear.smul_comp,smul_add]⟩

theorem part (z : simplices (TopCat.of X) _⦋n⦌)
    (h : ∀ x, Cuts.value z x ∈ U) :
    ∃ u : Q ⟶ Cn ↥U n, gen z = u ≫ incl n U := by
  let f : C(Delta n, ↥U) :=
    ⟨fun x => ⟨Cuts.value z x,h x⟩,(realize z).hom.continuous.subtype_mk _⟩
  refine ⟨gen (universal n) ≫ (singular.map (TopCat.ofHom f)).f n,?_⟩
  rw [incl,Category.assoc,← comp_f,← singular.map_comp]
  change gen z = gen (universal n) ≫ (singular.map (realize z)).f n
  rw [gen_map,post_universal]

theorem split (hU : IsOpen U) (hV : IsOpen V) (cov : U ∪ V = Set.univ)
    (w : Q ⟶ Cn X n) (hw : w ≫ (chains (TopCat.of X)).d n (n-1) = 0) :
    ∃ (u : Q ⟶ Cn ↥U n) (v : Q ⟶ Cn ↥V n) (p : Q ⟶ Cn X (n+1)),
      (u ≫ incl n U + v ≫ incl n V) - w = p ≫ d X n := by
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
  obtain ⟨δ,hd,h⟩ := transfer (parts U V n) small w
  obtain ⟨s,hs,p,hp⟩ := arbitrary_mesh n δ hd
  obtain ⟨u,v,he⟩ := h s hs
  refine ⟨u,v,w ≫ extend p (TopCat.of X),?_⟩
  rw [← he,Category.assoc]
  exact hp _ w hw

end CapHomology.Mesh.Radial
