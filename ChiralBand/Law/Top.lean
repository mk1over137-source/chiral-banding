-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import Mathlib
public import ChiralBand.Law.CubeRoot
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Degree
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.TopHomology

@[expose] public section

/-! A nonzero rational class in the top degree of a closed connected manifold is
a positive multiple of the fundamental class of an orientation, and a triple
cover maps the fundamental class to three times the fundamental class. -/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology Module TopologicalSpace Topology

namespace Chiral.Carrier

section Exist

variable {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  {n : ℕ} (hn : finrank ℝ E = n)

include hn in
/-- A nonzero rational top class gives an orientation. -/
theorem orientable {u : Hom ℚ (TopCat.of M) n} (hu : u ≠ 0) :
    Nonempty (TauCeti.HomologicalOrientation M E n) := by
  by_contra k
  rw [not_nonempty_iff] at k
  have s := TauCeti.subsingleton_singularHomology_of_isEmpty_homologicalOrientation (M := M) hn
  let F : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℚ := ModuleCat.extendScalars (Int.castRingHom ℚ)
  have z : IsZero ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of ℤ (ULift.{0} ℤ)) n) :=
    ModuleCat.isZero_of_subsingleton _
  have : F.Additive := Functor.additive_of_preserves_binary_products F
  have z' := (F.map_isZero z).of_iso
    ((TopCat.toSSet.obj (TopCat.of M)).homologyExtendScalarsIso (Int.castRingHom ℚ) n).symm
  exact hu ((ModuleCat.subsingleton_of_isZero z').elim u 0)

include hn in
/-- Every rational top class is a multiple of the fundamental class. -/
theorem multiple (o : TauCeti.HomologicalOrientation M E n) (u : Hom ℚ (TopCat.of M) n) :
    ∃ c : ℚ, u = c • o.fundamentalClassOver hn ℚ := by
  have h0 : o.fundamentalClassOver hn ℚ ≠ 0 := o.fundamentalClassOver_ne_zero hn ℚ
  let e := o.rationalFundamentalClassEquiv hn
  have ha := e.apply_symm_apply (o.fundamentalClassOver hn ℚ)
  have hb := e.apply_symm_apply u
  set a := e.symm (o.fundamentalClassOver hn ℚ)
  set b := e.symm u
  have a0 : a ≠ 0 := by rintro h; rw [h, map_zero] at ha; exact h0 ha.symm
  refine ⟨b / a, Eq.trans ?_ ((map_smul e (b / a) a).trans (congrArg ((b / a) • ·) ha))⟩
  rw [smul_eq_mul, div_mul_cancel₀ _ a0, hb]

include hn in
/-- A nonzero rational top class is a positive multiple of a fundamental class. -/
theorem oriented {u : Hom ℚ (TopCat.of M) n} (hu : u ≠ 0) :
    ∃ (o : TauCeti.HomologicalOrientation M E n) (c : ℚ), 0 < c ∧
      u = c • o.fundamentalClassOver hn ℚ := by
  obtain ⟨o⟩ := orientable (E := E) hn hu
  obtain ⟨c, k⟩ := multiple hn o u
  have c0 : c ≠ 0 := by rintro h; rw [h, zero_smul] at k; exact hu k
  rcases lt_or_gt_of_ne c0 with h | h
  · refine ⟨-o, -c, neg_pos.2 h, ?_⟩
    rw [o.fundamentalClassOver_neg hn ℚ, smul_neg, neg_smul, neg_neg]
    exact k
  · exact ⟨o, c, h, k⟩

end Exist

section Three

variable {M N E : Type} [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
  [CompactSpace M] [CompactSpace N] [ConnectedSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [ChartedSpace E N] {n : ℕ} (hn : finrank ℝ E = n)

omit [CompactSpace M] in
/-- The degree of a cover whose fibre at one point has three elements is three. -/
theorem triple_degree (π : C(N, M)) (hπ : IsLocalHomeomorph π)
    (o : TauCeti.HomologicalOrientation M E n) (x : M) (s : Fin 3 → N)
    (hs : Function.Injective s) (h : π ⁻¹' {x} = Set.range s) :
    (raise hπ o).degree o hn π = 3 := by
  rw [← (raise hπ o).localDegree_eq_degree o hn hn (f := π) π.continuous.isProperMap x]
  -- disjoint neighbourhoods of the three points on which `π` is injective
  obtain ⟨W, hW, hd⟩ := (Set.finite_range s).t2_separation
  have a (i : Fin 3) : ∃ U : Opens N, s i ∈ U ∧ (U : Set N) ⊆ W (s i) ∧ Set.InjOn π U := by
    obtain ⟨e, he, k⟩ := hπ (s i)
    exact ⟨⟨e.source ∩ W (s i), e.open_source.inter (hW _).2⟩, ⟨he, (hW _).1⟩,
      Set.inter_subset_right, k ▸ e.injOn.mono Set.inter_subset_left⟩
  choose U hU hUW hUi using a
  have m (i : Fin 3) : s i ∈ π ⁻¹' {x} := h ▸ ⟨i, rfl⟩
  have b (i : Fin 3) : π ⁻¹' {x} ∩ U i ⊆ {s i} := fun y hy ↦
    hUi i hy.2 (hU i) (hy.1.trans (m i).symm)
  rw [(raise hπ o).localDegree_eq_sum o hn hn π (π.continuous.isProperMap.isCompact_preimage
    isCompact_singleton) (U := U) (fun i j hij ↦ ?_) (fun y hy ↦ ?_)]
  · have c (i : Fin 3) : ((raise hπ o).comap (U i).isOpenEmbedding').localDegree o hn
        (π.comp ⟨Subtype.val, continuous_subtypeVal⟩) x = 1 := by
      have g : IsOpenEmbedding (π.comp ⟨((↑) : U i → N), continuous_subtypeVal⟩) :=
        (hπ.comp (U i).isOpenEmbedding'.isLocalHomeomorph).isOpenEmbedding_of_injective
          fun p q hpq ↦ Subtype.ext (hUi i p.2 q.2 hpq)
      rw [raise_comap hπ o (U i).isOpenEmbedding' g]
      have := o.localDegree_comap_comp o hn hn g (ContinuousMap.id M) (y := x) (by
        rintro _ rfl; exact ⟨⟨s i, hU i⟩, m i⟩)
      rwa [ContinuousMap.id_comp, o.localDegree_id] at this
    simp [c]
  · exact ((Set.disjoint_singleton.2 fun q ↦ hij (hs q)).mono (b i) (b j))
  · obtain ⟨i, rfl⟩ := h ▸ hy
    exact Set.mem_iUnion.2 ⟨i, hU i⟩

/-- A triple cover maps the fundamental class to three times the fundamental class. -/
theorem triple_push (π : C(N, M)) (hπ : IsLocalHomeomorph π)
    (o : TauCeti.HomologicalOrientation M E n) (x : M) (s : Fin 3 → N)
    (hs : Function.Injective s) (h : π ⁻¹' {x} = Set.range s) :
    (push ℚ (TopCat.ofHom π) n).hom ((raise hπ o).fundamentalClassOver hn ℚ) =
      (3 : ℚ) • o.fundamentalClassOver hn ℚ := by
  refine ((raise hπ o).map_fundamentalClassOver_eq_degree_smul o hn hn ℚ π).trans ?_
  rw [triple_degree hn π hπ o x s hs h, ← Int.cast_smul_eq_zsmul ℚ]
  norm_num

end Three

end Chiral.Carrier
