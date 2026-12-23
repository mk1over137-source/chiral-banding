-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.DetectCaps
public import ChiralBand.Joint.DetectFilling

@[expose] public section

/-! Stop the angular motion uniformly just before it reaches the middle
of one of the two arcs. Compactness first gives a common stopping time
and then an open neighbourhood on which the stopped motion avoids the
middle disk and cylindrical side for the entire time interval. -/
noncomputable section
namespace DetectBoundary
open Set Topology MatchBoundary PiHandle
open scoped unitInterval

variable {W Z : Type} [TopologicalSpace W] [TopologicalSpace Z]

def Moves (U K : Set W) : Prop :=
  ∃ V : Set W, IsOpen V ∧ (∀ w, w ∈ U ∨ w ∈ V) ∧
    ∃ H : C(I × ↥V,W), (∀ x, H (0,x) ∈ K) ∧ (∀ x, H (1,x) = x.val) ∧
      ∀ t x, x.val ∈ U → H (t,x) ∈ U

theorem Moves.homotopy {U K : Set W} (ht : Moves U K) (m : C(Z,W)) (hs : K ⊆ range m) :
    ∃ V : Set W, IsOpen V ∧ (∀ w, w ∈ U ∨ w ∈ V) ∧
    ∃ r : C(↥(punctured U V), ↥(range (cut m U))),
    ((incl (range (cut m U))).comp r).Homotopic (incl (punctured U V)) := by
  obtain ⟨V,hv,hcov,H,h0,h1,hr⟩ := ht
  let A := ↥(punctured U V)
  let j : C(A,↥V) := ⟨fun x => ⟨x.val.val,x.prop⟩,
    (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _⟩
  let f : C(I × A,↥U) := ⟨fun z => ⟨H (z.1,j z.2),hr _ _ z.2.val.prop⟩,
    (H.continuous.comp (continuous_fst.prodMk (j.continuous.comp continuous_snd))).subtype_mk _⟩
  have hf (x : A) : f (0,x) ∈ range (cut m U) := by
    obtain ⟨z,hz⟩ := hs (h0 (j x))
    exact ⟨⟨z,show m z ∈ U by rw [hz]; exact (f (0,x)).prop⟩,Subtype.ext hz⟩
  let r : C(A,↥(range (cut m U))) := ⟨fun x => ⟨f (0,x),hf x⟩,
    (f.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  exact ⟨V,hv,hcov,r,⟨⟨f,fun _ => rfl,fun x => Subtype.ext (h1 (j x))⟩⟩⟩

theorem stop {D B : Set W} (hD : IsClosed D) (hB : IsOpen B)
    (T : Set Z) (ht : IsCompact T) (H : C(I × Z,W))
    (safe : ∀ t : I, t < 1 → ∀ z ∈ T, H (t,z) ∈ B)
    (land : ∀ z ∈ T, H (1,z) ∉ D) :
    ∃ (d : I) (O : Set Z), IsOpen O ∧ T ⊆ O ∧ (∀ z ∈ O, H (d,z) ∉ D) ∧
      ∀ t : I, ∀ z ∈ O, H (σ t * d,z) ∈ B := by
  have sub : ({1} : Set I) ×ˢ T ⊆ H ⁻¹' Dᶜ := by
    rintro ⟨u,z⟩ ⟨hu,hz⟩
    exact (show u = 1 from hu).symm ▸ (show H (1,z) ∈ Dᶜ from land z hz)
  obtain ⟨J,U,hJ,hU,h1,hT,hJU⟩ :=
    generalized_tube_lemma isCompact_singleton ht (hD.isOpen_compl.preimage H.continuous) sub
  have ex : ∃ d ∈ J, d < (1 : I) := by
    by_contra! hn
    have eq : J = {1} := Subset.antisymm
      (fun d hd => le_antisymm (unitInterval.le_one d) (hn d hd)) h1
    have hc : IsClopen J := ⟨eq.symm ▸ isClosed_singleton,hJ⟩
    have h0 : (0 : I) ∈ J := (hc.eq_univ ⟨_,h1 rfl⟩).symm ▸ mem_univ _
    exact zero_ne_one (le_antisymm zero_le_one (hn 0 h0))
  obtain ⟨d,hd,hd1⟩ := ex
  let G : C(I × Z,W) := ⟨fun p => H (σ p.1 * d,p.2),by fun_prop⟩
  have sub' : (univ : Set I) ×ˢ T ⊆ G ⁻¹' B := by
    rintro ⟨u,z⟩ ⟨-,hz⟩
    have h : σ u * d ≤ d :=
      show ((σ u).val * d.val) ≤ d.val from mul_le_of_le_one_left d.prop.1 (σ u).prop.2
    exact safe _ (lt_of_le_of_lt h hd1) z hz
  obtain ⟨_,V,-,hV,hu,ht',hUV⟩ :=
    generalized_tube_lemma isCompact_univ ht (hB.preimage G.continuous) sub'
  exact ⟨d,U ∩ V,hU.inter hV,subset_inter hT ht',fun _ h => hJU ⟨hd,h.1⟩,
    fun t z h => hUV (show (t,z) ∈ _ ×ˢ V from ⟨hu (mem_univ t),h.2⟩)⟩

end DetectBoundary
