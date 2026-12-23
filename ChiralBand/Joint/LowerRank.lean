-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.ShellVanish

@[expose] public section

/-! Mayer–Vietoris bounds on the third homology of the punctured smoothing.
We keep the actual dimension of the sphere in the bound, even if it is zero.
Based on the open-cover argument of FreePlugShellRank. -/
noncomputable section
namespace FreePlug.A2
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology Chiral.Orient

private theorem three_open {W : Type} [TopologicalSpace W] (s t : Set W)
    (hs : IsOpen s) (ht : IsOpen t) (hc : s ∪ t = Set.univ)
    {m n : ℕ} (a : rankAt ↥s 3 m) (b : rankAt ↥t 3 n)
    (c : IsZero ((chains (TopCat.of ↥(s ∩ t))).homology 2)) :
    rankAt W 3 (m+n) := by
  have : Mono (OpenCover.left s t) :=
    (TopCat.mono_iff_injective _).mpr fun _ _ he =>
      Subtype.ext (congrArg (fun z : ↥s => (z.val : W)) he)
  have := preservesBinaryBiproducts_of_preservesBiproducts (homologyFunctor V (.down ℕ) 3)
  let e := (homologyFunctor V (.down ℕ) 3).mapBiprod
    (chains (TopCat.of ↥s)) (chains (TopCat.of ↥t))
  let p := glueExact (singular.map (OpenCover.left s t)) (singular.map (OpenCover.right s t))
  have := ModuleCat.isZero_iff_subsingleton.mp c
  have z : rankAt ↥(s ∩ t) 2 0 := ⟨inferInstance,Module.finrank_zero_of_subsingleton.le⟩
  have h := rankExact (p.homology_exact₃ 3 2 rfl) ((a.sum b).transport e) z
  exact @AtMost.quotient _ _ _ h (homologyMap (OpenCover.comparison s t) 3)
    (OpenCover.epi_all s t hs ht hc 3)

private theorem three_union {W : Type} [TopologicalSpace W] (s t : Set W)
    (hs : IsOpen s) (ht : IsOpen t)
    {m n : ℕ} (a : rankAt ↥s 3 m) (b : rankAt ↥t 3 n)
    (c : IsZero ((chains (TopCat.of ↥(s ∩ t))).homology 2)) :
    rankAt ↥(s ∪ t) 3 (m+n) := by
  let f := (Subtype.val : ↥(s ∪ t) → W)
  have e : f ⁻¹' s ∪ f ⁻¹' t = Set.univ := Set.eq_univ_of_forall (fun x => x.prop)
  exact three_open _ _ (hs.preimage continuous_subtypeVal) (ht.preimage continuous_subtypeVal)
    e (a.transport (homologyIso (inside Set.subset_union_left).toHomotopyEquiv 3))
      (b.transport (homologyIso (inside Set.subset_union_right).toHomotopyEquiv 3))
      (c.of_iso (homologyIso
        (inside (Set.inter_subset_left.trans Set.subset_union_left)).toHomotopyEquiv 2))

abbrev sphereDim := Module.finrank ℚ ((chains (TopCat.of LensTower.S3)).homology 3)

theorem affine_three : rankAt X 3 (sphereDim + sphereDim + sphereDim) := by
  have a (r : LensTower.H) : rankAt ↥(panel r) 3 sphereDim :=
    (show rankAt LensTower.S3 3 sphereDim from ⟨sphere_three.finite,le_rfl⟩).transport
      (homologyIso ((chart r).toHomotopyEquiv.trans (sphereP _)) 3)
  let e := ((commonHomeo.toHomotopyEquiv.trans (contractRight _ _)).trans
    punctureC.toHomotopyEquiv).trans (sphereP _)
  have c := (circle_high 1 one_ne_zero).of_iso (homologyIso e 2)
  have i01 := intersection (label.injective.ne (by decide : (0 : Fin 3) ≠ 1))
  have i02 := intersection (label.injective.ne (by decide : (0 : Fin 3) ≠ 2))
  have i12 := intersection (label.injective.ne (by decide : (1 : Fin 3) ≠ 2))
  have b := three_union _ _ (panel_open (label 0)) (panel_open (label 1))
    (a _) (a _) (by rw [i01]; exact c)
  exact three_open _ _ ((panel_open _).union (panel_open _)) (panel_open _)
    panels_cover b (a _)
    (by rw [Set.union_inter_distrib_right,i02,i12,Set.union_self]; exact c)

end FreePlug.A2
