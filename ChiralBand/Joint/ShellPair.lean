-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PinchComparison
public import ChiralBand.Joint.PinchIso

@[expose] public section

/-! Two affine charts see a single two-dimensional homology generator. -/
noncomputable section
namespace FreePlug.A2
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology
open Chiral Chiral.Calibration Chiral.Pinch DoubleCyl LensTower

theorem pair_rank {W : Type} [TopologicalSpace W] {s t : Set W}
    (hs : IsOpen s) (ht : IsOpen t) (hc : s ∪ t = Set.univ)
    (a : EndVanishing (chains (TopCat.of ↥s)))
    (b : EndVanishing (chains (TopCat.of ↥t))) :
    Module.finrank ℚ (H2 W) =
      Module.finrank ℚ ((chains (TopCat.of ↥(s ∩ t))).homology 1) := by
  have mi : Mono (OpenCover.left s t) :=
    (TopCat.mono_iff_injective _).mpr fun _ _ he =>
      Subtype.ext (congrArg (fun z : ↥s => (z.val : W)) he)
  let p := glueExact (singular.map (OpenCover.left s t)) (singular.map (OpenCover.right s t))
  have := OpenCover.quasi_comparison s t hs ht hc
  have hi := p.isIso_δ 2 1 rfl (sumZero 2 a.h₂ b.h₂) (sumZero 1 a.h₁ b.h₁)
  exact ((isoOfQuasiIsoAt (OpenCover.comparison s t) 2).symm.toLinearEquiv.finrank_eq).trans
    (asIso (p.δ 2 1 rfl)).toLinearEquiv.finrank_eq

open SphereCuts Cuts

theorem circle_rank (a : S1) :
    Module.finrank ℚ ((chains (TopCat.of S1)).homology 1) = 1 := by
  have : Fact (Module.finrank ℝ (R 2) = 1 + 1) := ⟨by simp [R]⟩
  have : PathConnectedSpace S1 :=
    isPathConnected_iff_pathConnectedSpace.mp
      (isPathConnected_sphere (Module.one_lt_rank_of_one_lt_finrank
        (show 1 < Module.finrank ℝ (R 2) by simp [R])) (0 : R 2) (zero_le_one))
  let s := ({a}ᶜ : Set S1)
  let t := ({-a}ᶜ : Set S1)
  have cv : s ∪ t = Set.univ := by
    ext x
    have ha := ne_neg_of_mem_unit_sphere ℝ a
    simp only [s,t,Set.mem_union,Set.mem_compl_iff,Set.mem_singleton_iff,Set.mem_univ,iff_true]
    exact or_iff_not_imp_left.mpr fun h => (not_not.mp h).symm ▸ ha
  have := OpenCover.quasi_comparison s t isOpen_compl_singleton isOpen_compl_singleton cv
  have mi : Mono (OpenCover.left s t) :=
    (TopCat.mono_iff_injective _).mpr fun _ _ he =>
      Subtype.ext (congrArg (fun z : ↥s => (z.val : S1)) he)
  have ha : ContractibleSpace ↥s := (SphereCuts.chart 1 a).contractibleSpace
  have hb : ContractibleSpace ↥t := (SphereCuts.chart 1 (-a)).contractibleSpace
  let i : ↥(s ∩ t) ≃ₜ overlap a (-a) :=
    ⟨⟨fun x => ⟨⟨x.val,x.prop.1⟩,x.prop.2⟩,fun x => ⟨x.val.val,x.val.prop,x.prop⟩,
      fun _ => rfl,fun _ => rfl⟩,by fun_prop,by fun_prop⟩
  let e := homologyIso (i.toHomotopyEquiv.trans
    ((overlapChart 1 a).toHomotopyEquiv.trans punctureToZeroSphere)) 0
  rw [← (isoOfQuasiIsoAt (OpenCover.comparison s t) 1).toLinearEquiv.finrank_eq]
  exact euler_one (glueExact (singular.map (OpenCover.left s t)) (singular.map (OpenCover.right s t)))
    (sumZero 1 (contractibleHomology ↥s 1 one_ne_zero) (contractibleHomology ↥t 1 one_ne_zero))
    (e ≪≫ zeroSphereIso) (zeroSum _ _) (isoOfQuasiIsoAt (OpenCover.comparison s t) 0 ≪≫ zeroIso _)

theorem common_rank :
    Module.finrank ℚ ((chains (TopCat.of ↥common)).homology 1) = 1 := by
  obtain ⟨a,_⟩ := Mesh.smallSpheres_proved
  let e := ((commonHomeo.toHomotopyEquiv.trans (contractRight _ _)).trans
    punctureC.toHomotopyEquiv).trans (sphereP _)
  exact (homologyIso e 1).toLinearEquiv.finrank_eq.trans (circle_rank a)

theorem two_charts {r s : H} (ne : r ≠ s) :
    Module.finrank ℚ (H2 ↥(panel r ∪ panel s)) = 1 := by
  let f := (Subtype.val : ↥(panel r ∪ panel s) → X)
  have h : f ⁻¹' panel r ∪ f ⁻¹' panel s = Set.univ := Set.eq_univ_of_forall (fun x => x.prop)
  rw [pair_rank ((panel_open r).preimage continuous_subtypeVal)
    ((panel_open s).preimage continuous_subtypeVal) h
    (HandleCover.ofEquiv (inside Set.subset_union_left).toHomotopyEquiv (panelVanishing r))
    (HandleCover.ofEquiv (inside Set.subset_union_right).toHomotopyEquiv (panelVanishing s))]
  let e := inside (Set.inter_subset_left.trans
    (show panel r ⊆ panel r ∪ panel s from Set.subset_union_left) :
      panel r ∩ panel s ⊆ panel r ∪ panel s)
  refine (homologyIso e.toHomotopyEquiv 1).toLinearEquiv.finrank_eq.trans ?_
  rw [intersection ne]
  exact common_rank

end FreePlug.A2
