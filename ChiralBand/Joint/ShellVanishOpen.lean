-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.FreePlugShellHomology
public import ChiralBand.Joint.PinchComparison

@[expose] public section

/-! Vanishing for a pair of open sets by Mayer–Vietoris.
Use the open-cover comparison in every degree and the connecting
monomorphism from the rational chain pushout. -/
noncomputable section
namespace FreePlug.A2
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology

variable {W : Type} [TopologicalSpace W] (s t : Set W)

theorem zero_open_cover (hs : IsOpen s) (ht : IsOpen t) (hc : s ∪ t = Set.univ)
    (n : ℕ) (a : IsZero ((chains (TopCat.of ↥s)).homology (n+1)))
    (b : IsZero ((chains (TopCat.of ↥t)).homology (n+1)))
    (c : IsZero ((chains (TopCat.of ↥(s ∩ t))).homology n)) :
    IsZero ((chains (TopCat.of W)).homology (n+1)) := by
  have : Mono (OpenCover.left s t) :=
    (TopCat.mono_iff_injective _).mpr fun _ _ he =>
      Subtype.ext (congrArg (fun z : ↥s => (z.val : W)) he)
  let e := glueExact (singular.map (OpenCover.left s t)) (singular.map (OpenCover.right s t))
  have hi : Mono (e.δ (n+1) n rfl) := e.mono_δ (n+1) n rfl (sumZero (n+1) a b)
  have z := @IsZero.of_mono _ _ _ _ _ _ hi c
  have := OpenCover.epi_all s t hs ht hc (n+1)
  exact IsZero.of_epi (homologyMap (OpenCover.comparison s t) (n+1))
    z

theorem zero_union (hs : IsOpen s) (ht : IsOpen t)
    (n : ℕ) (a : IsZero ((chains (TopCat.of ↥s)).homology (n+1)))
    (b : IsZero ((chains (TopCat.of ↥t)).homology (n+1)))
    (c : IsZero ((chains (TopCat.of ↥(s ∩ t))).homology n)) :
    IsZero ((chains (TopCat.of ↥(s ∪ t))).homology (n+1)) := by
  let f := (Subtype.val : ↥(s ∪ t) → W)
  have e : f ⁻¹' s ∪ f ⁻¹' t = Set.univ := Set.eq_univ_of_forall (fun x => x.prop)
  exact zero_open_cover _ _ (hs.preimage continuous_subtypeVal)
    (ht.preimage continuous_subtypeVal) e n
    (a.of_iso (homologyIso (inside Set.subset_union_left).toHomotopyEquiv (n+1)))
    (b.of_iso (homologyIso (inside Set.subset_union_right).toHomotopyEquiv (n+1)))
    (c.of_iso (homologyIso (inside (Set.inter_subset_left.trans
      Set.subset_union_left)).toHomotopyEquiv n))

/-- Domination gives a split epimorphism in every degree. -/
theorem zero_dominated {B D : Type} [TopologicalSpace B] [TopologicalSpace D]
    (f : C(B,D)) (g : C(D,B)) (h : (g.comp f).Homotopic (ContinuousMap.id B))
    (n : ℕ) (a : IsZero ((chains (TopCat.of D)).homology n)) :
    IsZero ((chains (TopCat.of B)).homology n) := by
  have := epi_of_epi_fac (homology_comp f g h n)
  exact IsZero.of_epi (homologyMap (singular.map (TopCat.ofHom g)) n) a

end FreePlug.A2
