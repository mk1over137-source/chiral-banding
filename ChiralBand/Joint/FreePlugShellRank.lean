-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.FreePlugShellPanels

@[expose] public section

/-! A two-stage Mayer–Vietoris upper bound for the actual rational
singular homology of the punctured affine smoothing. -/
noncomputable section
namespace FreePlug.A2
open CapHomology CategoryTheory CategoryTheory.Limits HomologicalComplex

theorem rankExact {S : ShortComplex V} {m n : ℕ} (ex : S.Exact)
    (a : AtMost S.X₁ m) (b : AtMost S.X₃ n) : AtMost S.X₂ (m+n) := by
  have h := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp ex
  have := a.finite
  have := b.finite
  have e : Function.Exact S.f.hom S.g.hom.rangeRestrict :=
    LinearMap.exact_iff.mpr (S.g.hom.ker_rangeRestrict.trans h.symm)
  have : Module.Finite ℚ S.X₂ := Module.Finite.of_exact e (by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩)
  refine ⟨this,?_⟩
  rw [← S.g.hom.finrank_range_add_finrank_ker,← h,add_comm]
  exact Nat.add_le_add (S.f.hom.finrank_range_le.trans a.rank)
    (S.g.hom.range.finrank_le.trans b.rank)

abbrev rankAt (W : Type) [TopologicalSpace W] (n k : ℕ) :=
  AtMost ((chains (TopCat.of W)).homology n) k

theorem rankOpen {W : Type} [TopologicalSpace W] (s t : Set W)
    (hs : IsOpen s) (ht : IsOpen t) (hc : s ∪ t = Set.univ)
    {m n k : ℕ} (a : rankAt ↥s 2 m) (b : rankAt ↥t 2 n) (c : rankAt ↥(s ∩ t) 1 k) :
    rankAt W 2 (m+n+k) := by
  have mi : Mono (OpenCover.left s t) :=
    (TopCat.mono_iff_injective _).mpr fun _ _ he =>
      Subtype.ext (congrArg (fun z : ↥s => (z.val : W)) he)
  have := preservesBinaryBiproducts_of_preservesBiproducts (homologyFunctor V (.down ℕ) 2)
  let e := (homologyFunctor V (.down ℕ) 2).mapBiprod
    (chains (TopCat.of ↥s)) (chains (TopCat.of ↥t))
  let p := glueExact (singular.map (OpenCover.left s t)) (singular.map (OpenCover.right s t))
  have ep := OpenCover.epi s t hs ht hc
  have r := rankExact (p.homology_exact₃ 2 1 rfl) ((a.sum b).transport e) c
  exact @AtMost.quotient _ _ _ r (homologyMap (OpenCover.comparison s t) 2) ep

def inside {W : Type} [TopologicalSpace W] {s t : Set W} (h : s ⊆ t) :
    ↥((Subtype.val : ↥t → W) ⁻¹' s) ≃ₜ ↥s where
  toFun x := ⟨x.val.val,x.prop⟩
  invFun x := ⟨⟨x.val,h x.prop⟩,x.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem rankUnion {W : Type} [TopologicalSpace W] (s t : Set W)
    (hs : IsOpen s) (ht : IsOpen t)
    {m n k : ℕ} (a : rankAt ↥s 2 m) (b : rankAt ↥t 2 n) (c : rankAt ↥(s ∩ t) 1 k) :
    rankAt ↥(s ∪ t) 2 (m+n+k) := by
  let f := (Subtype.val : ↥(s ∪ t) → W)
  have e : f ⁻¹' s ∪ f ⁻¹' t = Set.univ := Set.eq_univ_of_forall (fun x => x.prop)
  exact rankOpen _ _ (hs.preimage continuous_subtypeVal) (ht.preimage continuous_subtypeVal)
    e (a.transport (homologyIso (inside Set.subset_union_left).toHomotopyEquiv 2))
      (b.transport (homologyIso (inside Set.subset_union_right).toHomotopyEquiv 2))
      (c.transport (homologyIso
        (inside (Set.inter_subset_left.trans Set.subset_union_left)).toHomotopyEquiv 1))

theorem panelBound (r : LensTower.H) : rankAt ↥(panel r) 2 0 := by
  have := ModuleCat.isZero_iff_subsingleton.mp (panelVanishing r).h₂
  exact ⟨inferInstance,Module.finrank_zero_of_subsingleton.le⟩

theorem affineBound : rankAt X 2 2 := by
  have i01 := intersection (label.injective.ne (by decide : (0 : Fin 3) ≠ 1))
  have i02 := intersection (label.injective.ne (by decide : (0 : Fin 3) ≠ 2))
  have i12 := intersection (label.injective.ne (by decide : (1 : Fin 3) ≠ 2))
  have a := rankUnion _ _ (panel_open (label 0)) (panel_open (label 1))
    (panelBound _) (panelBound _) (k := 1) (by rw [i01]; exact commonBound)
  exact rankOpen _ _ ((panel_open _).union (panel_open _)) (panel_open _)
    panels_cover a (panelBound _) (k := 1)
    (by rw [Set.union_inter_distrib_right,i02,i12,Set.union_self]; exact commonBound)

end FreePlug.A2
