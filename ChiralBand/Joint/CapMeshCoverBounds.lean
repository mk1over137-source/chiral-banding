-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.CapMeshOpen

@[expose] public section

/-!
# Handle traces from an open cover

A `HandleCover` is a cover by two open sets with the homotopy types of a trace of k disjoint
two-handles. The first set has the type of the incoming lens end, the second has the type of k
points, and the overlap has the type of k circles. `handleRank` bounds the second Betti number
of such a space by k. The covers used in the proof are constructed in
Joint/RealHandleCover.lean and Joint/CharacterHandles.lean.
-/
namespace CapHomology
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology
open Topology

/-- A two-set open cover with the homotopy types of a k-handle trace. -/
def HandleCover (W L : Type) [TopologicalSpace W] [TopologicalSpace L] (k : ℕ) : Prop :=
  ∃ U V : Set W, IsOpen U ∧ IsOpen V ∧ U ∪ V = Set.univ ∧
    Nonempty (ContinuousMap.HomotopyEquiv ↥U L) ∧
    Nonempty (ContinuousMap.HomotopyEquiv ↥V (Fin k)) ∧
    Nonempty (ContinuousMap.HomotopyEquiv ↥(U ∩ V : Set W) (Fin k × S1))

namespace HandleCover
variable {W L A : Type} [TopologicalSpace W] [TopologicalSpace L] [TopologicalSpace A]
  {k : ℕ}

theorem ofEquiv (e : ContinuousMap.HomotopyEquiv W L)
    (v : EndVanishing (chains (TopCat.of L))) : EndVanishing (chains (TopCat.of W)) :=
  ⟨v.h₁.of_iso (homologyIso e 1), v.h₂.of_iso (homologyIso e 2)⟩

theorem disconnected (k : ℕ) : EndVanishing (chains (TopCat.of (Fin k))) :=
  ⟨isZero_singularHomologyFunctor_of_totallyDisconnectedSpace V 1 Q (TopCat.of (Fin k)) one_ne_zero,
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace V 2 Q (TopCat.of (Fin k)) (by decide)⟩

/-- The connecting morphism identifies H₂ of the algebraic pushout with
H₁ of the overlap. Only surjectivity towards H₂ of W is then needed. -/
theorem coverBound {B C D Z : TopCat.{0}} (i : B ⟶ C) (j : B ⟶ D)
    (mi : Mono i)
    (q : pushout (singular.map i) (singular.map j) ⟶ chains Z)
    (ep : Epi (homologyMap q 2))
    (c : EndVanishing (chains C)) (d : EndVanishing (chains D))
    (b : AtMost ((chains B).homology 1) k) : AtMost ((chains Z).homology 2) k := by
  have s := glueExact (singular.map i) (singular.map j)
  let δ := s.δIso 2 1 rfl (sumZero 2 c.h₂ d.h₂) (sumZero 1 c.h₁ d.h₁)
  have bm : AtMost ((pushout (singular.map i) (singular.map j)).homology 2) k := b.transport δ
  exact bm.quotient (homologyMap q 2)

theorem handleRank (h : HandleCover W L k) (v : EndVanishing (chains (TopCat.of L)))
    (circles : AtMost ((chains (TopCat.of (Fin k × S1))).homology 1) k) :
    AtMost ((chains (TopCat.of W)).homology 2) k := by
  obtain ⟨U,V,hU,hV,cov,⟨eu⟩,⟨ev⟩,⟨e⟩⟩ := h
  have m : Mono (OpenCover.left U V) :=
    (TopCat.mono_iff_injective _).mpr fun _ _ he => Subtype.ext (congrArg (fun z : ↥U => (z.val : W)) he)
  exact coverBound (OpenCover.left U V) (OpenCover.right U V) m
    (OpenCover.comparison U V) (OpenCover.epi U V hU hV cov)
    (ofEquiv eu v) (ofEquiv ev (disconnected k)) (circles.transport (homologyIso e 1))

end HandleCover
end CapHomology
