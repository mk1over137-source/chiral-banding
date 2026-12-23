-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.RealHandleQuotient

@[expose] public section

/-!
# Compact Hausdorff handle traces

For compact Hausdorff L the equivalence relation on the unglued pieces
is closed. Its off-diagonal part consists of the attaching pairs and their
reverses, both parametrized by the compact disjoint union of solid tori.
-/
noncomputable section
open Topology unitInterval
namespace CapHomology.RealHandle

theorem hausdorffOfClosedKernel {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] {q : X → Y} (hq : IsQuotientMap q)
    (hk : IsClosed {p : X × X | q p.1 = q p.2}) : T2Space Y := by
  have hproper : IsProperMap q := by
    refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨hq.continuous,?_,?_⟩
    · intro s hs
      apply hq.isCoinducing.isClosed_preimage.mp
      have he : q ⁻¹' (q '' s) = Prod.snd '' ((Prod.fst ⁻¹' s) ∩
          {p : X × X | q p.1 = q p.2}) := by
        ext x
        constructor
        · rintro ⟨y,hy,e⟩
          exact ⟨(y,x),⟨hy,e⟩,rfl⟩
        · rintro ⟨⟨y,z⟩,⟨hy,e⟩,rfl⟩
          exact ⟨y,hy,e⟩
      rw [he]
      exact isClosedMap_snd_of_compactSpace _ ((hs.preimage continuous_fst).inter hk)
    · intro y
      obtain ⟨x,rfl⟩ := hq.surjective y
      exact (hk.preimage (continuous_id.prodMk (continuous_const (y := x)))).isCompact
  have hm := hproper.prodMap hproper
  have h := hm.isClosedMap.isQuotientMap hm.continuous (hq.surjective.prodMap hq.surjective)
  exact t2_iff_isClosed_diagonal.mpr (h.isCoinducing.isClosed_preimage.mp hk)

namespace Ordinary
variable {L : Type} [TopologicalSpace L] {k : ℕ} (a : C(Face k,L))

def pair : C(Face k,Pieces L k × Pieces L k) :=
  ⟨fun z => (.inl (a z,1),.inr (wrap k (z,1))),
    (continuous_inl.comp (a.continuous.prodMk continuous_const)).prodMk
      (continuous_inr.comp ((wrap k).continuous.comp (continuous_id.prodMk continuous_const)))⟩

theorem identifies (z : Face k) : project a (pair a z).1 = project a (pair a z).2 :=
  (project_eq a _ _).mpr (normal_wall a z).symm

theorem diagonal (ha : IsEmbedding a) :
    {p : Pieces L k × Pieces L k | project a p.1 = project a p.2} =
    Set.diagonal _ ∪ Set.range (pair a) ∪ Set.range (Prod.swap ∘ pair a) := by
  ext ⟨x,y⟩
  constructor
  · intro h
    have hxy := (project_eq a x y).mp h
    rcases x with x|x <;> rcases y with y|y
    · exact Or.inl (Or.inl (congrArg Sum.inl (Sum.inl.inj hxy)))
    · obtain ⟨⟨z,r⟩,rfl⟩ := wrapOnto k y
      obtain ⟨rfl,rfl⟩ := (normal_seam a x z r).mp hxy
      exact Or.inl (Or.inr ⟨z,rfl⟩)
    · obtain ⟨⟨z,r⟩,rfl⟩ := wrapOnto k x
      obtain ⟨rfl,rfl⟩ := (normal_seam a y z r).mp hxy.symm
      exact Or.inr ⟨z,rfl⟩
    · exact Or.inl (Or.inl (congrArg Sum.inr (normal_injective a ha.injective hxy)))
  · rintro ((h|⟨z,hz⟩)|⟨z,hz⟩)
    · exact congrArg (project a) (show x = y from h)
    · exact hz ▸ (show pair a z ∈ {p | project a p.1 = project a p.2} from identifies a z)
    · exact hz ▸ (show (Prod.swap ∘ pair a) z ∈ {p | project a p.1 = project a p.2}
        from (identifies a z).symm)

theorem hausdorff [CompactSpace L] [T2Space L] (ha : IsEmbedding a) : T2Space (Trace a) := by
  apply hausdorffOfClosedKernel (projectQuotient a)
  rw [diagonal a ha]
  exact (isClosed_diagonal.union (isCompact_range (pair a).continuous).isClosed).union
    (isCompact_range (continuous_swap.comp (pair a).continuous)).isClosed

theorem compact [CompactSpace L] : CompactSpace (Trace a) := inferInstance
end Ordinary
end CapHomology.RealHandle
