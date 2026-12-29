module

public import ChiralBand.Statement

@[expose] public section
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
/-
No single band move takes the torus knot T(2,9) to its mirror T(2,-9).

Read the final contradiction first. A band would give a four-dimensional trace between two
copies of the lens space L(9,1). Chiral.Links.forced_gap constructs classes u on the capped
trace and v on its triple cover. Their signatures satisfy

    8 ≤ 3σ(u) - σ(v) ≤ 16.

Chiral.Fit.capped_law proves σ(v) = 3σ(u) for this cover. The comparison uses the same
classes throughout. In particular, their relative signs are fixed by the pushforward of v.

The first sections develop small chains, the sphere calculations and the trace. Chiral.Level
splits signatures at a common height. Germ builds the rational middle pairing from cochains
with compact support measured by germs. Germ.index_as identifies its signature with the
one used for the caps. Chiral.Carrier proves the covering law by cutting and gluing. The
last sections construct the required local data on the capped trace.

The underlying library material is adapted from Tau Ceti (https://github.com/TauCetiProject/TauCeti, commit 8da081f,
Copyright (c) 2026 The Tau Ceti contributors; some files also Copyright (c) 2026 Lean FRO, LLC and Copyright (c)
2024 Chris Birkbeck; authors named there: Chris Birkbeck, Codex, Kim Morrison, Wentao Li) and from Mathlib
(Copyright the Mathlib authors), all released under the Apache License 2.0. It was changed here: cut down, renamed
and adapted to Lean 4.33.1 and then ported to Lean 4.37.1.
-/
section

noncomputable section

end
section
open CategoryTheory Limits
universe w v u
namespace HomologicalComplex
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {ι : Type*}
  {c : ComplexShape ι} {K : HomologicalComplex C c} {s : K ⟶ K}
lemma pow_f_succ (m : ℕ) (i : ι) :
    (End.of s ^ (m + 1)).asHom.f i = (End.of s ^ m).asHom.f i ≫ s.f i := by
  rw [pow_succ', End.mul_asHom, comp_f]
end HomologicalComplex
universe u₁ v₁ u₂ v₂ u₃ v₃
end
section
open CategoryTheory
lemma Function.bij_of_subsingleton' {α β : Sort*} [Nonempty α] [Subsingleton α] [Subsingleton β]
    (f : α → β) : Function.Bijective f :=
  ⟨Function.injective_of_subsingleton f, fun _ ↦ ⟨Classical.arbitrary α, Subsingleton.elim _ _⟩⟩

end

namespace Convexity.StdSimplex
def coordinateSet (M : Type*) [Fintype M] : Set (M → ℝ) :=
  { f | (∀ x, 0 ≤ f x) ∧ ∑ x, f x = 1 }

lemma coordinateSet_convex (M : Type*) [Fintype M] : Convex ℝ (coordinateSet M) := by
  intro f hf g hg a b ha hb hab
  constructor
  · intro x
    exact add_nonneg (mul_nonneg ha (hf.1 x)) (mul_nonneg hb (hg.1 x))
  · simp_rw [Pi.add_apply, Pi.smul_apply]
    rwa [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, hf.2, hg.2, smul_eq_mul,
      smul_eq_mul, mul_one, mul_one]

noncomputable def toOld (M : Type*) [Fintype M] : StdSimplex ℝ M ≃ₜ coordinateSet M where
  toFun s := ⟨fun i ↦ s.weights i, fun i ↦ s.weights_nonneg i, by
    have h := s.total
    rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h⟩
  invFun f := ⟨Finsupp.equivFunOnFinite.symm f.1, fun i ↦ f.2.1 i, by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; exact f.2.2⟩
  left_inv s := by ext i; rfl
  right_inv f := by ext i; rfl
  continuous_toFun := (isEmbedding_toFun_comp_weights ℝ M).continuous.subtype_mk _
  continuous_invFun := (isEmbedding_toFun_comp_weights ℝ M).continuous_iff.2 continuous_subtypeVal
end Convexity.StdSimplex

namespace Convexity.StdSimplex
variable {R : Type*} [PartialOrder R] {M N : Type*}
section Semiring
variable [Semiring R] [IsStrictOrderedRing R]
@[simp] lemma weights_affineMapMk_apply [Fintype M] (v : M → StdSimplex R N) (w : StdSimplex R M)
    (n : N) :
    (affineMapMk v w).weights n = ∑ m, w.weights m * (v m).weights n := by
  simp [affineMapMk_apply, iConvexComb, Finsupp.sum_mapDomain_index, add_smul,
    Finsupp.sum_fintype]
end Semiring
variable [Ring R] [IsStrictOrderedRing R] [TopologicalSpace R] [IsTopologicalRing R]
lemma cont_affineMapMk (v : M → StdSimplex R N) :
    Continuous (affineMapMk (R := R) v) := by
  classical
  rw [continuous_iff]
  intro ι _ g
  have := Fintype.ofFinite ι
  let S : Finset N := Finset.univ.biUnion fun i ↦ (v (g i)).weights.support
  have hS (i : ι) : v (g i) ∈ Set.range (map ((↑) : S → N)) := by
    refine (mem_range_map_iff _ _).2 fun n hn ↦ by_contra fun h ↦ hn ⟨⟨n, ?_⟩, rfl⟩
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finsupp.mem_support_iff.2 h⟩
  choose u hu using hS
  have hcomp : ⇑(affineMapMk (R := R) v) ∘ map g = map (↑) ∘ affineMapMk u := by
    funext w
    simp [affineMapMk_apply, map_iConvexComb, hu]
  rw [hcomp]
  refine (continuous_map R _).comp ?_
  rw [(isEmbedding_toFun_comp_weights R S).continuous_iff, continuous_pi_iff]
  intro n
  simp only [Function.comp_def, weights_affineMapMk_apply]
  exact continuous_finsetSum _ fun i _ ↦ (continuous_weights_apply R i).mul continuous_const
noncomputable def contAffineMapMk (v : M → StdSimplex R N) :
    C(StdSimplex R M, StdSimplex R N) :=
  ⟨affineMapMk v, cont_affineMapMk v⟩
@[simp] lemma contAffineMapMk_apply (v : M → StdSimplex R N) (w : StdSimplex R M) :
    contAffineMapMk v w = affineMapMk v w := (rfl)
end Convexity.StdSimplex
section
open CategoryTheory Simplicial Convexity
universe u
namespace TauCeti.TopCat
@[simp] lemma toSSetObjEquiv_toSSet_map_app {X Y : TopCat.{u}} (f : X ⟶ Y) {n : SimplexCategoryᵒᵖ}
    (σ : (TopCat.toSSet.obj X).obj n) :
    Y.toSSetObjEquiv n ((TopCat.toSSet.map f).app n σ) =
      (ConcreteCategory.hom f).comp (X.toSSetObjEquiv n σ) := rfl
@[simp] lemma toSSet_map_app_toSSetObjEquiv_symm {X Y : TopCat.{u}} (f : X ⟶ Y) {n : SimplexCategoryᵒᵖ}
    (g : C(StdSimplex ℝ (Fin (n.unop.len + 1)), X)) :
    (TopCat.toSSet.map f).app n ((X.toSSetObjEquiv n).symm g) =
      (Y.toSSetObjEquiv n).symm ((ConcreteCategory.hom f).comp g) := rfl
@[simp] lemma δ_toSSetObjEquiv_symm_comp_affineMapMk {X : TopCat.{u}} {m n : ℕ}
    (σ : C(StdSimplex ℝ (Fin (m + 1)), X)) (v : Fin (n + 2) → StdSimplex ℝ (Fin (m + 1)))
    (k : Fin (n + 2)) :
    (TopCat.toSSet.obj X).δ k ((X.toSSetObjEquiv _).symm
        (σ.comp (StdSimplex.contAffineMapMk v))) =
      (X.toSSetObjEquiv _).symm (σ.comp
        (StdSimplex.contAffineMapMk (v ∘ k.succAbove))) := by
  apply (X.toSSetObjEquiv _).injective
  ext z
  simp [StdSimplex.affineMapMk_apply]
@[simp] lemma toSSetObjEquiv_symm_comp_affineMapMk_δ {X : TopCat.{u}} {m n : ℕ}
    (σ : TopCat.toSSet.obj X _⦋m + 1⦌)
    (v : Fin (n + 1) → StdSimplex ℝ (Fin (m + 1))) (j : Fin (m + 2)) :
    (X.toSSetObjEquiv (.op ⦋n⦌)).symm ((X.toSSetObjEquiv _ ((TopCat.toSSet.obj X).δ j σ)).comp
        (StdSimplex.contAffineMapMk v)) =
      (X.toSSetObjEquiv (.op ⦋n⦌)).symm ((X.toSSetObjEquiv _ σ).comp
        (StdSimplex.contAffineMapMk (StdSimplex.map j.succAbove ∘ v))) := by
  apply (X.toSSetObjEquiv _).injective
  ext z
  have h := congr($(StdSimplex.comp_affineMapMk (R := ℝ) (StdSimplex.affineMap j.succAbove) v) z)
  simp only [ConvexSpace.AffineMap.coe_comp, Function.comp_apply,
    StdSimplex.coe_affineMap] at h
  simp [h]
end TauCeti.TopCat
namespace Topology.IsInducing
open TauCeti.TopCat in
lemma mem_range_toSSet_map_app_iff {X Y : TopCat.{u}} {f : Y ⟶ X} (hf : IsInducing f)
    (n : SimplexCategoryᵒᵖ) (σ : (TopCat.toSSet.obj X).obj n) :
    σ ∈ Set.range ((TopCat.toSSet.map f).app n) ↔
      Set.range (X.toSSetObjEquiv n σ) ⊆ Set.range f := by
  constructor
  · rintro ⟨τ, rfl⟩
    rw [toSSetObjEquiv_toSSet_map_app, ContinuousMap.coe_comp, Set.range_comp]
    exact Set.image_subset_range _ _
  · intro h
    choose g hg using fun t ↦ h (Set.mem_range_self t)
    have hgc : Continuous g := hf.continuous_iff.mpr (by
      convert (X.toSSetObjEquiv n σ).continuous using 1
      exact funext hg)
    refine ⟨(Y.toSSetObjEquiv n).symm ⟨g, hgc⟩, ?_⟩
    rw [toSSet_map_app_toSSetObjEquiv_symm, Equiv.symm_apply_eq]
    ext t
    exact hg t
end Topology.IsInducing
end
section
open CategoryTheory Topology
universe u
namespace TopCat
variable {α : Type u} [TopologicalSpace α]
instance mono_ofHom_subtypeVal (S : Set α) : Mono (ofHom (ContinuousMap.subtypeVal S)) :=
  (TopCat.mono_iff_injective _).mpr Subtype.val_injective
variable (U V : Set α)
end TopCat
end
noncomputable section
open CategoryTheory Limits
universe w v u
section Pow
variable {C : Type u} [Category.{v} C] {ι : Type*} {c : ComplexShape ι}
namespace Homotopy
variable [Preadditive C] {K : HomologicalComplex C c} {s : K ⟶ K}
def idPow (h : Homotopy (𝟙 K) s) (m : ℕ) : Homotopy (𝟙 K) (End.of s ^ m).asHom where
  hom i j := ∑ k ∈ Finset.range m, (End.of s ^ k).asHom.f i ≫ h.hom i j
  zero i j hij := by simp [h.zero i j hij]
  comm i := by
    have hdn : dNext i (fun a b ↦ ∑ k ∈ Finset.range m, (End.of s ^ k).asHom.f a ≫ h.hom a b) =
        ∑ k ∈ Finset.range m, (End.of s ^ k).asHom.f i ≫ dNext i h.hom := by
      simpa only [Finset.sum_fn, dNext_comp_left] using
        map_sum (dNext i) (fun k a b ↦ (End.of s ^ k).asHom.f a ≫ h.hom a b) (Finset.range m)
    have hpv : prevD i (fun a b ↦ ∑ k ∈ Finset.range m, (End.of s ^ k).asHom.f a ≫ h.hom a b) =
        ∑ k ∈ Finset.range m, (End.of s ^ k).asHom.f i ≫ prevD i h.hom := by
      simpa only [Finset.sum_fn, prevD_comp_left] using
        map_sum (prevD i) (fun k a b ↦ (End.of s ^ k).asHom.f a ≫ h.hom a b) (Finset.range m)
    have hstep : ∀ k ∈ Finset.range m, (End.of s ^ k).asHom.f i ≫ dNext i h.hom +
        (End.of s ^ k).asHom.f i ≫ prevD i h.hom =
        (End.of s ^ k).asHom.f i - (End.of s ^ (k + 1)).asHom.f i := fun k _ ↦ by
      have hsum : dNext i h.hom + prevD i h.hom = 𝟙 (K.X i) - s.f i := by
        have hc := h.comm i
        rw [HomologicalComplex.id_f] at hc
        rw [hc]
        abel
      rw [← Preadditive.comp_add, hsum, Preadditive.comp_sub, Category.comp_id,
        HomologicalComplex.pow_f_succ]
    rw [hdn, hpv, ← Finset.sum_add_distrib, Finset.sum_congr rfl hstep,
      Finset.sum_range_sub' (fun k ↦ (End.of s ^ k).asHom.f i) m, pow_zero, End.one_asHom,
      HomologicalComplex.id_f]
    abel
@[simp] lemma idPow_hom (h : Homotopy (𝟙 K) s) (m : ℕ) (i j : ι) :
    (h.idPow m).hom i j = ∑ k ∈ Finset.range m, (End.of s ^ k).asHom.f i ≫ h.hom i j := (rfl)
end Homotopy
end Pow
section MkChainComplex
variable {C : Type u} [Category.{v} C] [Preadditive C] {P Q : ChainComplex C ℕ}
namespace Homotopy
def mkChains (e : P ⟶ Q) (h : ∀ n, P.X n ⟶ Q.X (n + 1)) (comm_zero : e.f 0 = h 0 ≫ Q.d 1 0)
    (comm_succ : ∀ n, e.f (n + 1) = P.d (n + 1) n ≫ h n + h (n + 1) ≫ Q.d (n + 2) (n + 1)) :
    Homotopy e 0 where
  hom i j := if hij : i + 1 = j then h i ≫ eqToHom (congrArg Q.X hij) else 0
  zero i j hij := dite_eq_right (by simpa [ComplexShape.down_Rel] using hij)
  comm i := by
    cases i with
    | zero =>
        rw [dNext_zero_chainComplex, prevD_chainComplex]
        simpa using comm_zero
    | succ i =>
        rw [dNext_succ_chainComplex, prevD_chainComplex]
        simpa using comm_succ i
end Homotopy
end MkChainComplex
end
noncomputable section
open CategoryTheory Limits
open scoped Simplicial
universe w v u v' u'
namespace TauCeti
variable (C : Type u) [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C] (R : C)
variable {J : Type u'} [Category.{v'} J] [HasColimitsOfShape J (Type w)]
instance : PreservesColimitsOfShape J ((SSet.chainComplexFunctor.{w} C).obj R) :=
  HomologicalComplex.preservesColimitsOfShape_of_eval _ fun n ↦
    inferInstanceAs (PreservesColimitsOfShape J
      ((evaluation SimplexCategoryᵒᵖ (Type w)).obj (Opposite.op ⦋n⦌) ⋙ sigmaConst.obj R))
end TauCeti
namespace SSet
variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]
  {X Y : SSet.{w}} (f : X ⟶ Y) (R : C)
instance mono_chainComplexMap_f [Mono f] (n : ℕ) : Mono ((chainComplexMap f R).f n) :=
  inferInstanceAs (Mono ((sigmaConst.obj R).map (f.app (Opposite.op ⦋n⦌))))
instance mono_chainComplexMap [Mono f] : Mono (chainComplexMap f R) :=
  HomologicalComplex.mono_of_mono_f _ inferInstance
end SSet
end
noncomputable section
open CategoryTheory Limits Simplicial
universe w v u
namespace TauCeti
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] (R : C)
  {K L : SSet.{w}} (i : L ⟶ K)
def chainRange (n : ℕ) : AddSubgroup (R ⟶ (K.chainComplex R).X n) :=
  (Preadditive.rightComp R ((SSet.chainComplexMap i R).f n)).range
variable {R i}
lemma mem_chainRange_iff {n : ℕ} (f : R ⟶ (K.chainComplex R).X n) :
    f ∈ chainRange R i n ↔
      ∃ g : R ⟶ (L.chainComplex R).X n, g ≫ (SSet.chainComplexMap i R).f n = f :=
  AddMonoidHom.mem_range
lemma ιChains_app_mem_chainRange {n : ℕ} (τ : L _⦋n⦌) :
    K.ιChainComplex (i.app _ τ) ∈ chainRange R i n :=
  (mem_chainRange_iff _).2 ⟨L.ιChainComplex τ, by simp⟩
variable {s : K.chainComplex R ⟶ K.chainComplex R}
lemma comp_pow_f_mem_chainRange_of_le
    (hs : ∀ n, ∀ f ∈ chainRange R i n, f ≫ s.f n ∈ chainRange R i n) {n m m' : ℕ} (hm : m ≤ m')
    {f : R ⟶ (K.chainComplex R).X n}
    (hf : f ≫ (End.of s ^ m).asHom.f n ∈ chainRange R i n) :
    f ≫ (End.of s ^ m').asHom.f n ∈ chainRange R i n := by
  induction m', hm using Nat.le_induction with
  | base => exact hf
  | succ m' _ ih =>
    rw [HomologicalComplex.pow_f_succ, ← Category.assoc]
    exact hs n _ ih
variable (R i s)
def subdivOrder {n : ℕ} (σ : K _⦋n⦌) : ℕ :=
  sInf {m | K.ιChainComplex σ ≫ (End.of s ^ m).asHom.f n ∈ chainRange R i n}
lemma ιChains_comp_pow_f_mem_chainRange
    (hs : ∀ n, ∀ f ∈ chainRange R i n, f ≫ s.f n ∈ chainRange R i n)
    (hfin : ∀ n (σ : K _⦋n⦌), ∃ m, K.ιChainComplex σ ≫ (End.of s ^ m).asHom.f n ∈
      chainRange R i n)
    {n : ℕ} (σ : K _⦋n⦌) {m : ℕ} (hm : subdivOrder R i s σ ≤ m) :
    K.ιChainComplex σ ≫ (End.of s ^ m).asHom.f n ∈ chainRange R i n :=
  comp_pow_f_mem_chainRange_of_le hs hm
    (Nat.sInf_mem (s := {m | K.ιChainComplex σ ≫ (End.of s ^ m).asHom.f n ∈ chainRange R i n})
      (hfin n σ))
@[simp] lemma subdivOrder_app_eq_zero {n : ℕ} (τ : L _⦋n⦌) :
    subdivOrder R i s (i.app _ τ) = 0 :=
  Nat.le_zero.1 (Nat.sInf_le (by simpa using ιChains_app_mem_chainRange (R := R) (i := i) τ))
def subdivDepth (n : ℕ) (σ : K _⦋n⦌) : ℕ :=
  match n, σ with
  | 0, σ => subdivOrder R i s σ
  | n + 1, σ => max (subdivOrder R i s σ)
      (Finset.univ.sup fun j : Fin (n + 2) ↦ subdivDepth n (K.δ j σ))
lemma subdivOrder_le_subdivDepth (n : ℕ) (σ : K _⦋n⦌) :
    subdivOrder R i s σ ≤ subdivDepth R i s n σ := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_left _ _
lemma subdivDepth_δ_le (n : ℕ) (σ : K _⦋n + 1⦌) (j : Fin (n + 2)) :
    subdivDepth R i s n (K.δ j σ) ≤ subdivDepth R i s (n + 1) σ := by
  rw [subdivDepth]
  exact le_max_of_le_right (Finset.le_sup (f := fun j : Fin (n + 2) ↦
    subdivDepth R i s n (K.δ j σ)) (Finset.mem_univ j))
@[simp] lemma subdivDepth_app_eq_zero : ∀ (n : ℕ) (τ : L _⦋n⦌),
    subdivDepth R i s n (i.app _ τ) = 0 := by
  intro n
  induction n with
  | zero => exact fun τ ↦ subdivOrder_app_eq_zero R i s τ
  | succ n ih =>
    intro τ
    rw [subdivDepth, subdivOrder_app_eq_zero, Nat.max_eq_right (Nat.zero_le _)]
    exact Nat.le_zero.1 (Finset.sup_le fun j _ ↦ by rw [← SSet.δ_naturality_apply, ih])
variable {s} (h : Homotopy (𝟙 _) s)
def subdivApproxHom (a b : ℕ) : (K.chainComplex R).X a ⟶ (K.chainComplex R).X b :=
  Cofan.IsColimit.desc (K.isColimitChainComplexXCofan R a) fun σ ↦
    K.ιChainComplex σ ≫ (h.idPow (subdivDepth R i s a σ)).hom a b
@[simp] lemma ιChains_subdivApproxHom {a b : ℕ} (σ : K _⦋a⦌) :
    K.ιChainComplex σ ≫ subdivApproxHom R i h a b =
      K.ιChainComplex σ ≫ (h.idPow (subdivDepth R i s a σ)).hom a b :=
  Cofan.IsColimit.fac _ _ σ
lemma subdivApproxHom_eq_zero (a b : ℕ) (hab : ¬ (ComplexShape.down ℕ).Rel b a) :
    subdivApproxHom R i h a b = 0 := by
  ext σ
  rw [ιChains_subdivApproxHom, (h.idPow (subdivDepth R i s a σ)).zero a b hab]
def subdivApprox : K.chainComplex R ⟶ K.chainComplex R :=
  𝟙 _ - Homotopy.nullHomotopicMap (subdivApproxHom R i h)
lemma subdivApprox_f (n : ℕ) :
    (subdivApprox R i h).f n = 𝟙 _ -
      (dNext n (subdivApproxHom R i h) + prevD n (subdivApproxHom R i h)) := by
  rw [subdivApprox, HomologicalComplex.sub_f_apply, HomologicalComplex.id_f,
    (Homotopy.nullHomotopy _ (subdivApproxHom_eq_zero R i h)).comm n]
  simp [Homotopy.nullHomotopy]
def subdivApproxHtpy : Homotopy (𝟙 _) (subdivApprox R i h) where
  hom := subdivApproxHom R i h
  zero := subdivApproxHom_eq_zero R i h
  comm n := by
    rw [subdivApprox_f]
    abel
lemma chainsMap_f_comp_subdivApproxHom (a b : ℕ) :
    (SSet.chainComplexMap i R).f a ≫ subdivApproxHom R i h a b = 0 := by
  ext τ
  rw [← Category.assoc, SSet.ι_chainComplexMap_f]
  simp
@[simp] lemma chainsMap_comp_subdivApprox :
    SSet.chainComplexMap i R ≫ subdivApprox R i h = SSet.chainComplexMap i R := by
  ext n : 1
  have hd : (SSet.chainComplexMap i R).f n ≫ dNext n (subdivApproxHom R i h) = 0 := by
    rw [dNext, AddMonoidHom.mk'_apply, ← Category.assoc, HomologicalComplex.Hom.comm,
      Category.assoc, chainsMap_f_comp_subdivApproxHom, comp_zero]
  have hp : (SSet.chainComplexMap i R).f n ≫ prevD n (subdivApproxHom R i h) = 0 := by
    rw [prevD, AddMonoidHom.mk'_apply, ← Category.assoc,
      chainsMap_f_comp_subdivApproxHom, zero_comp]
  rw [HomologicalComplex.comp_f, subdivApprox_f, Preadditive.comp_sub, Category.comp_id,
    Preadditive.comp_add, hd, hp, add_zero, sub_zero]
variable {R i h}
variable (hs : ∀ n, ∀ f ∈ chainRange R i n, f ≫ s.f n ∈ chainRange R i n)
  (hh : ∀ n, ∀ f ∈ chainRange R i n, f ≫ h.hom n (n + 1) ∈ chainRange R i (n + 1))
  (hfin : ∀ n (σ : K _⦋n⦌), ∃ m, K.ιChainComplex σ ≫ (End.of s ^ m).asHom.f n ∈
    chainRange R i n)
include hs hh hfin
lemma ιChains_comp_idPow_hom_sub_mem_chainRange {n : ℕ} (σ : K _⦋n⦌) {m m' : ℕ}
    (hm' : subdivOrder R i s σ ≤ m') (hmm : m' ≤ m) :
    K.ιChainComplex σ ≫ ((h.idPow m).hom n (n + 1) - (h.idPow m').hom n (n + 1)) ∈
      chainRange R i (n + 1) := by
  have hsum : (h.idPow m).hom n (n + 1) - (h.idPow m').hom n (n + 1) =
      ∑ k ∈ Finset.Ico m' m, (End.of s ^ k).asHom.f n ≫ h.hom n (n + 1) := by
    rw [Homotopy.idPow_hom, Homotopy.idPow_hom, Finset.sum_Ico_eq_sub _ hmm]
  rw [hsum, Preadditive.comp_sum]
  refine AddSubgroup.sum_mem _ fun k hk ↦ ?_
  rw [← Category.assoc]
  exact hh n _ (ιChains_comp_pow_f_mem_chainRange R i s hs hfin σ
    (hm'.trans (Finset.mem_Ico.1 hk).1))
lemma ιChains_comp_subdivApprox_mem_chainRange {n : ℕ} (σ : K _⦋n⦌) :
    K.ιChainComplex σ ≫ (subdivApprox R i h).f n ∈ chainRange R i n := by
  set m := subdivDepth R i s n σ
  have hprev : K.ιChainComplex σ ≫
      (prevD n (h.idPow m).hom - prevD n (subdivApproxHom R i h)) = 0 := by
    rw [Preadditive.comp_sub, Homotopy.prevD_chainComplex, Homotopy.prevD_chainComplex,
      ← Category.assoc, ← Category.assoc, ιChains_subdivApproxHom, sub_self]
  have hdnext : K.ιChainComplex σ ≫
      (dNext n (h.idPow m).hom - dNext n (subdivApproxHom R i h)) ∈ chainRange R i n := by
    cases n with
    | zero => simp
    | succ k =>
      rw [Preadditive.comp_sub, Homotopy.dNext_succ_chainComplex,
        Homotopy.dNext_succ_chainComplex, ← Category.assoc, ← Category.assoc,
        SSet.ιChainComplex_d, Preadditive.sum_comp, Preadditive.sum_comp,
        ← Finset.sum_sub_distrib]
      refine AddSubgroup.sum_mem _ fun j _ ↦ ?_
      rw [Preadditive.zsmul_comp, Preadditive.zsmul_comp, ← smul_sub, ← Preadditive.comp_sub,
        Preadditive.comp_sub, ιChains_subdivApproxHom, ← Preadditive.comp_sub]
      exact AddSubgroup.zsmul_mem _
        (ιChains_comp_idPow_hom_sub_mem_chainRange hs hh hfin _
          (subdivOrder_le_subdivDepth R i s k _)
          (subdivDepth_δ_le R i s k σ j)) _
  have hf : K.ιChainComplex σ ≫ (subdivApprox R i h).f n =
      K.ιChainComplex σ ≫ (End.of s ^ m).asHom.f n +
        K.ιChainComplex σ ≫
          (dNext n (h.idPow m).hom - dNext n (subdivApproxHom R i h)) := by
    have hsplit : (subdivApprox R i h).f n =
        (End.of s ^ m).asHom.f n +
          (dNext n (h.idPow m).hom - dNext n (subdivApproxHom R i h)) +
          (prevD n (h.idPow m).hom - prevD n (subdivApproxHom R i h)) := by
      rw [subdivApprox_f, ← HomologicalComplex.id_f, (h.idPow m).comm n]
      abel
    rw [hsplit, Preadditive.comp_add, Preadditive.comp_add, hprev, add_zero]
  rw [hf]
  exact AddSubgroup.add_mem _ (ιChains_comp_pow_f_mem_chainRange R i s hs hfin σ
    (subdivOrder_le_subdivDepth R i s n σ)) hdnext
lemma exists_comp_eq_ιChains_comp_subdivApprox {n : ℕ} (σ : K _⦋n⦌) :
    ∃ g : R ⟶ (L.chainComplex R).X n,
      g ≫ (SSet.chainComplexMap i R).f n = K.ιChainComplex σ ≫ (subdivApprox R i h).f n :=
  (mem_chainRange_iff _).1 (ιChains_comp_subdivApprox_mem_chainRange hs hh hfin σ)
def subdivRetractionX (n : ℕ) : (K.chainComplex R).X n ⟶ (L.chainComplex R).X n :=
  Cofan.IsColimit.desc (K.isColimitChainComplexXCofan R n) fun σ ↦
    (exists_comp_eq_ιChains_comp_subdivApprox hs hh hfin σ).choose
private lemma ιChains_subdivRetractionX {n : ℕ} (σ : K _⦋n⦌) :
    K.ιChainComplex σ ≫ subdivRetractionX hs hh hfin n =
      (exists_comp_eq_ιChains_comp_subdivApprox hs hh hfin σ).choose :=
  Cofan.IsColimit.fac _ _ σ
@[simp] private lemma subdivRetractionX_comp_chainsMap_f (n : ℕ) :
    subdivRetractionX hs hh hfin n ≫ (SSet.chainComplexMap i R).f n =
      (subdivApprox R i h).f n := by
  ext σ
  rw [← Category.assoc, ιChains_subdivRetractionX]
  exact (exists_comp_eq_ιChains_comp_subdivApprox hs hh hfin σ).choose_spec
variable [Mono i]
def subdivRetraction : K.chainComplex R ⟶ L.chainComplex R where
  f := subdivRetractionX hs hh hfin
  comm' a b _ := by
    apply (cancel_mono ((SSet.chainComplexMap i R).f b)).1
    rw [Category.assoc, ← HomologicalComplex.Hom.comm, ← Category.assoc,
      subdivRetractionX_comp_chainsMap_f, Category.assoc,
      subdivRetractionX_comp_chainsMap_f, HomologicalComplex.Hom.comm]
@[simp] lemma subdivRetraction_comp_chainsMap :
    subdivRetraction hs hh hfin ≫ SSet.chainComplexMap i R = subdivApprox R i h := by
  ext n : 1
  exact subdivRetractionX_comp_chainsMap_f hs hh hfin n
@[simp] lemma chainsMap_comp_subdivRetraction :
    SSet.chainComplexMap i R ≫ subdivRetraction hs hh hfin = 𝟙 _ := by
  apply (cancel_mono (SSet.chainComplexMap i R)).1
  rw [Category.assoc, subdivRetraction_comp_chainsMap,
    chainsMap_comp_subdivApprox, Category.id_comp]
def chainsMapHtpyEquivOfSubdiv :
    HomotopyEquiv (L.chainComplex R) (K.chainComplex R) where
  hom := SSet.chainComplexMap i R
  inv := subdivRetraction hs hh hfin
  homotopyHomInvId := Homotopy.ofEq (chainsMap_comp_subdivRetraction hs hh hfin)
  homotopyInvHomId := (Homotopy.ofEq (subdivRetraction_comp_chainsMap hs hh hfin)).trans
    (subdivApproxHtpy R i h).symm
@[simp] lemma chainsMapHtpyEquivOfSubdiv_hom :
    (chainsMapHtpyEquivOfSubdiv hs hh hfin).hom = SSet.chainComplexMap i R :=
  (rfl)
end TauCeti
end
namespace TauCeti
open Equiv Equiv.Perm
variable {α σ : Type*}
variable {α : Type*} [Fintype α] [DecidableEq α]
lemma sum_sign_smul_eq_zero_of_mul_swap {M : Type*} [AddCommGroup M]
    (F : Perm α → M) (i j : α) (hij : i ≠ j)
    (hF : ∀ σ, F (σ * swap i j) = F σ) : ∑ σ : Perm α, σ.sign • F σ = 0 := by
  refine Finset.sum_involution (fun σ _ ↦ σ * swap i j) (fun σ _ ↦ ?_)
    (fun σ _ _ ↦ ?_) (fun _ _ ↦ Finset.mem_univ _) (fun σ _ ↦ by simp [mul_assoc])
  · rw [hF, Perm.sign_mul, Perm.sign_swap hij]
    simp [Units.smul_def]
  · rw [Ne, mul_eq_left, swap_eq_one_iff]
    exact hij
end TauCeti
noncomputable section
namespace Equiv.Perm
def consFin : {n : ℕ} → Fin (n + 1) → Perm (Fin n) → Perm (Fin (n + 1))
  | 0, _, _ => 1
  | _ + 1, j, π => decomposeFin'Symm j π
lemma consFin_eq_decomposeFin'Symm {n : ℕ} (j : Fin (n + 2)) (π : Perm (Fin (n + 1))) :
    consFin j π = decomposeFin'Symm j π := by
  rfl
@[simp] lemma sign_consFin {n : ℕ} (j : Fin (n + 1)) (π : Perm (Fin n)) :
    (consFin j π).sign = (-1) ^ (j : ℕ) * π.sign := by
  cases n with
  | zero =>
    have hj : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    have hπ : π = 1 := Subsingleton.elim _ _
    subst j
    subst π
    simp [consFin]
  | succ n => exact sign_decomposeFin'Symm j π
def consFinEquiv : (n : ℕ) → Fin (n + 1) × Perm (Fin n) ≃ Perm (Fin (n + 1))
  | 0 => Equiv.ofBijective (fun p : Fin 1 × Perm (Fin 0) ↦
      (consFin p.1 p.2 : Perm (Fin 1)))
      (Function.bij_of_subsingleton' (α := Fin 1 × Perm (Fin 0))
        (β := Perm (Fin 1)) _)
  | _ + 1 => decomposeFin'.symm
@[simp] lemma consFinEquiv_apply {n : ℕ} (j : Fin (n + 1)) (π : Perm (Fin n)) :
    consFinEquiv n (j, π) = consFin j π := by
  cases n with
  | zero => exact Subsingleton.elim (α := Perm (Fin 1)) _ _
  | succ n => exact decomposeFin'_symm j π
end Equiv.Perm
end
namespace TauCeti
open Equiv
lemma sum_sign_smul_eq_sum_consFin {A : Type*} [AddCommGroup A] (n : ℕ)
    (F : Perm (Fin (n + 1)) → A) :
    ∑ π : Perm (Fin (n + 1)), π.sign • F π =
      ∑ j : Fin (n + 1), ((-1 : ℤ) ^ (j : ℕ)) •
        ∑ π : Perm (Fin n), π.sign • F (Perm.consFin j π) := by
  rw [← (Perm.consFinEquiv n).sum_comp, Fintype.sum_prod_type]
  simp only [Perm.consFinEquiv_apply, Perm.sign_consFin, mul_smul, Finset.smul_sum,
    Units.smul_def, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
end TauCeti
namespace Convexity.StdSimplex
variable {K M N : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
lemma map_subBarycenter_of_injOn [DecidableEq N] {f : M → N} {S : Finset M}
    (hf : Set.InjOn f S) (hS : S.Nonempty) :
    (subBarycenter (K := K) S hS).map f = subBarycenter (S.image f) (hS.image f) := by
  ext n
  simp [weights_subBarycenter, Finsupp.mapDomain_finsetSum, Finset.sum_image hf,
    Finset.card_image_of_injOn hf]
@[simp] lemma map_subBarycenter (f : M ↪ N) (S : Finset M) (hS : S.Nonempty) :
    (subBarycenter (K := K) S hS).map f = subBarycenter (S.map f) hS.map := by
  classical
  simp_rw [Finset.map_eq_image]
  exact map_subBarycenter_of_injOn f.injective.injOn hS
end Convexity.StdSimplex
noncomputable section
open CategoryTheory Limits Convexity Simplicial Equiv AlgebraicTopology
universe w v u
namespace TauCeti
namespace BarycentricSubdivision
variable {n : ℕ}
def vertex (π : Perm (Fin (n + 1))) (k : Fin (n + 1)) : StdSimplex ℝ (Fin (n + 1)) :=
  StdSimplex.subBarycenter ((Finset.Ici k).map π.toEmbedding) Finset.nonempty_Ici.map
lemma vertex_def (π : Perm (Fin (n + 1))) (k : Fin (n + 1)) :
    vertex π k =
      StdSimplex.subBarycenter ((Finset.Ici k).map π.toEmbedding) Finset.nonempty_Ici.map :=
  (rfl)
lemma vertex_decomposeFin'Symm_succ (j : Fin (n + 2)) (π : Perm (Fin (n + 1)))
    (k : Fin (n + 1)) :
    vertex (Perm.decomposeFin'Symm j π) k.succ = (vertex π k).map j.succAbove := by
  rw [vertex, vertex, ← Fin.coe_succAboveEmb, StdSimplex.map_subBarycenter]
  congr 1
  rw [← Fin.map_succEmb_Ici, Finset.map_map, Finset.map_map]
  congr 1
lemma vertex_mul_swap (π : Perm (Fin (n + 2))) (k : Fin (n + 1)) {t : Fin (n + 2)}
    (ht : t ≠ k.succ) :
    vertex (π * swap k.castSucc k.succ) t = vertex π t := by
  rw [vertex, vertex]
  congr 1
  rw [Perm.mul_def, Equiv.trans_toEmbedding, ← Finset.map_map]
  congr 1
  ext i
  simp only [Finset.mem_map_equiv, Finset.mem_Ici, symm_swap]
  rcases eq_or_ne i k.castSucc with rfl | h₁
  · rw [swap_apply_left]
    simp only [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
    have := Fin.val_ne_of_ne ht
    simp only [Fin.val_succ] at this
    omega
  rcases eq_or_ne i k.succ with rfl | h₂
  · rw [swap_apply_right]
    simp only [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
    have := Fin.val_ne_of_ne ht
    simp only [Fin.val_succ] at this
    omega
  · rw [swap_apply_of_ne_of_ne h₁ h₂]
variable {A : Type*} [AddCommGroup A]
lemma sum_sign_face_succ_eq_zero (F : (Fin (n + 1) → StdSimplex ℝ (Fin (n + 2))) → A)
    (k : Fin (n + 1)) :
    ∑ π : Perm (Fin (n + 2)), π.sign • F (vertex π ∘ k.succ.succAbove) = 0 := by
  apply TauCeti.sum_sign_smul_eq_zero_of_mul_swap _ k.castSucc k.succ k.castSucc_lt_succ.ne
  intro π
  apply congrArg F
  funext i
  exact vertex_mul_swap π k (Fin.succAbove_ne _ _)
lemma sum_sign_face_zero (F : (Fin (n + 1) → StdSimplex ℝ (Fin (n + 2))) → A) :
    ∑ π : Perm (Fin (n + 2)), π.sign • F (vertex π ∘ Fin.succ) =
      ∑ j : Fin (n + 2), ((-1 : ℤ) ^ (j : ℕ)) •
        ∑ π : Perm (Fin (n + 1)), π.sign • F (StdSimplex.map j.succAbove ∘ vertex π) := by
  rw [TauCeti.sum_sign_smul_eq_sum_consFin (n + 1)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  apply congrArg (((-1 : ℤ) ^ (j : ℕ)) • ·)
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [Perm.consFin_eq_decomposeFin'Symm]
  apply congrArg (π.sign • ·)
  exact congrArg F (funext (vertex_decomposeFin'Symm_succ j π))
lemma sum_sign_boundary (F : (Fin (n + 1) → StdSimplex ℝ (Fin (n + 2))) → A) :
    ∑ π : Perm (Fin (n + 2)), π.sign •
        ∑ k : Fin (n + 2), ((-1 : ℤ) ^ (k : ℕ)) • F (vertex π ∘ k.succAbove) =
      ∑ j : Fin (n + 2), ((-1 : ℤ) ^ (j : ℕ)) •
        ∑ π : Perm (Fin (n + 1)), π.sign • F (StdSimplex.map j.succAbove ∘ vertex π) := by
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm, Fin.sum_univ_succ]
  have h (k : Fin (n + 1)) : ∑ π : Perm (Fin (n + 2)),
      π.sign • ((-1 : ℤ) ^ (k.succ : ℕ)) • F (vertex π ∘ k.succ.succAbove) = 0 := by
    simp_rw [smul_comm (Perm.sign _) ((-1 : ℤ) ^ (k.succ : ℕ))]
    rw [← Finset.smul_sum, sum_sign_face_succ_eq_zero, smul_zero]
  simp only [h, Finset.sum_const_zero, add_zero, Fin.succAbove_zero, Fin.val_zero, pow_zero,
    one_smul]
  rw [sum_sign_face_zero]
  simp_rw [Finset.smul_sum]
end BarycentricSubdivision
open BarycentricSubdivision
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
variable (R : C) (X : TopCat.{w})
def singSubdivX (n : ℕ) :
    ((TopCat.toSSet.obj X).chainComplex R).X n ⟶ ((TopCat.toSSet.obj X).chainComplex R).X n :=
  Cofan.IsColimit.desc ((TopCat.toSSet.obj X).isColimitChainComplexXCofan R n) fun σ ↦
    ∑ π : Perm (Fin (n + 1)), π.sign • (TopCat.toSSet.obj X).ιChainComplex
      ((X.toSSetObjEquiv _).symm
        ((X.toSSetObjEquiv _ σ).comp (StdSimplex.contAffineMapMk (vertex π))))
variable {R X} in
@[simp] lemma ιChains_singSubdivX {n : ℕ} (σ : TopCat.toSSet.obj X _⦋n⦌) :
    (TopCat.toSSet.obj X).ιChainComplex σ ≫ singSubdivX R X n =
      ∑ π : Perm (Fin (n + 1)), π.sign • (TopCat.toSSet.obj X).ιChainComplex
        ((X.toSSetObjEquiv _).symm
          ((X.toSSetObjEquiv _ σ).comp (StdSimplex.contAffineMapMk (vertex π)))) :=
  Cofan.IsColimit.fac _ _ σ
@[simp] lemma ιChains_singSubdivX_assoc : type_of% (reassoc_of% @ιChains_singSubdivX) := @(reassoc_of% @ιChains_singSubdivX)
@[simp] lemma singSubdivX_zero : singSubdivX R X 0 = 𝟙 _ := by
  ext σ
  have : Subsingleton (Perm (Fin (0 + 1))) :=
    ⟨fun _ _ ↦ Equiv.ext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _⟩
  rw [ιChains_singSubdivX, Fintype.sum_subsingleton _ 1, Category.comp_id,
    Perm.sign_one, one_smul]
  congr 1
  apply (X.toSSetObjEquiv _).injective
  ext z
  simp only [Equiv.apply_symm_apply, ContinuousMap.comp_apply]
  congr 1
  have key (s : StdSimplex ℝ (Fin (0 + 1))) (m) : s.weights m = 1 := by
    rw [← s.total, Finsupp.sum_eq_single m (fun _ _ h ↦ (h (Subsingleton.elim (α := Fin 1) _ _)).elim) (by simp)]
  exact StdSimplex.ext (Finsupp.ext fun m ↦ (key _ m).trans (key _ m).symm)
def singSubdivChainMap :
    (TopCat.toSSet.obj X).chainComplex R ⟶ (TopCat.toSSet.obj X).chainComplex R where
  f n := singSubdivX R X n
  comm' := by
    rintro _ n rfl
    ext σ
    simp only [ιChains_singSubdivX_assoc, SSet.ιChainComplex_d_assoc,
      SSet.ιChainComplex_d, Preadditive.sum_comp, Units.smul_def, Preadditive.zsmul_comp,
      ιChains_singSubdivX, TopCat.δ_toSSetObjEquiv_symm_comp_affineMapMk,
      TopCat.toSSetObjEquiv_symm_comp_affineMapMk_δ]
    simp only [← Units.smul_def]
    exact sum_sign_boundary fun v ↦ (TopCat.toSSet.obj X).ιChainComplex
      ((X.toSSetObjEquiv _).symm
        ((X.toSSetObjEquiv _ σ).comp (StdSimplex.contAffineMapMk v)))
@[simp] lemma singSubdivChainMap_f (n : ℕ) :
    (singSubdivChainMap R X).f n = singSubdivX R X n := (rfl)
end TauCeti
end
namespace TauCeti
variable {G : Type*} [AddCommGroup G]
lemma sum_neg_one_pow_smul_sum_neg_one_pow_smul_eq_zero {G : Type*} [AddCommGroup G] {n : ℕ}
    (F : Fin (n + 2) → Fin (n + 1) → G)
    (hF : ∀ i j : Fin (n + 1), i ≤ j → F j.succ i = F i.castSucc j) :
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) • F i j = 0 := by
  simp only [Finset.smul_sum, smul_smul, ← pow_add, ← Finset.sum_product']
  let S : Finset (Fin (n + 2) × Fin (n + 1)) := {ij | (ij.1 : ℕ) ≤ ij.2}
  rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun ij hij ↦ (ij.2.succ, ij.1.castLT
      (lt_of_le_of_lt (Finset.mem_filter.1 hij).2 ij.2.is_lt))) ?_ ?_ ?_ ?_
  · intro ij hij
    simp only [S, Finset.compl_filter, Finset.mem_filter_univ, Fin.val_succ,
      Fin.val_castLT] at hij ⊢
    omega
  · rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' h
    simp only [Prod.mk.injEq, Fin.succ_inj] at h
    ext
    · simpa using congrArg Fin.val h.2
    · exact congrArg Fin.val h.1
  · rintro ⟨i', j'⟩ hij'
    simp only [S, Finset.compl_filter, Finset.mem_filter_univ, not_le] at hij'
    refine ⟨(Fin.castSucc j', i'.pred fun h ↦ by simp [h] at hij'), ?_, ?_⟩
    · simp only [S, Finset.mem_filter_univ, Fin.val_castSucc, Fin.val_pred]
      omega
    · simp
  · rintro ⟨i, j⟩ hij
    have hij : (i : ℕ) ≤ j := (Finset.mem_filter.1 hij).2
    dsimp only
    rw [hF _ _ (by simpa [Fin.le_def] using hij), Fin.castSucc_castLT, Fin.val_succ,
      Fin.val_castLT, ← neg_smul]
    congr 1
    ring
end TauCeti
noncomputable section
open CategoryTheory Limits Convexity Simplicial Equiv AlgebraicTopology Finsupp
universe w v u
instance StdSimplex_subsingleton {X : Type*} [Subsingleton X] : Subsingleton (StdSimplex ℝ X) where
  allEq s t := by
    have key (s : StdSimplex ℝ X) (m) : s.weights m = 1 := by
      rw [← s.total, Finsupp.sum_eq_single m (fun _ _ h ↦ (h (Subsingleton.elim _ _)).elim) (by simp [-Finsupp.single_mul])]
    exact StdSimplex.ext (Finsupp.ext fun m ↦ (key s m).trans (key t m).symm)
instance StdSimplex_subsingleton' : Subsingleton (StdSimplex ℝ (Fin (0 + 1))) :=
  StdSimplex_subsingleton (X := Fin 1)
namespace TauCeti
namespace AffineChain
variable {E F G : Type*}
variable (E) in
def boundary (k : ℕ) : ((Fin (k + 2) → E) →₀ ℤ) →ₗ[ℤ] ((Fin (k + 1) → E) →₀ ℤ) :=
  linearCombination ℤ fun v ↦ ∑ i : Fin (k + 2), single (v ∘ i.succAbove) ((-1 : ℤ) ^ (i : ℕ))
@[simp] lemma boundary_single {k : ℕ} (v : Fin (k + 2) → E) (a : ℤ) :
    boundary E k (single v a) =
      ∑ i : Fin (k + 2), single (v ∘ i.succAbove) (a * (-1 : ℤ) ^ (i : ℕ)) := by
  simp [-Finsupp.single_mul, boundary, Finset.smul_sum, smul_single]
private lemma succ_succAbove_comp_succAbove {k : ℕ} {i j : Fin (k + 2)} (h : i ≤ j) :
    j.succ.succAbove ∘ i.succAbove = i.castSucc.succAbove ∘ j.succAbove :=
  congrArg (fun f ↦ ⇑(SimplexCategory.Hom.toOrderHom f))
    (SimplexCategory.δ_comp_δ h)
lemma boundary_boundary (k : ℕ) : boundary E k ∘ₗ boundary E (k + 1) = 0 := by
  refine lhom_ext' fun v ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, lsingle_apply, boundary_single, map_sum,
    LinearMap.zero_apply, one_mul, Function.comp_assoc]
  simpa only [Finset.smul_sum, smul_single, zsmul_eq_mul, Int.cast_id, id_eq, mul_one] using
    sum_neg_one_pow_smul_sum_neg_one_pow_smul_eq_zero
      (fun i j ↦ single (v ∘ i.succAbove ∘ j.succAbove) (1 : ℤ))
      fun i j hij ↦ by rw [succ_succAbove_comp_succAbove hij]
def map (f : E → F) (k : ℕ) : ((Fin (k + 1) → E) →₀ ℤ) →ₗ[ℤ] ((Fin (k + 1) → F) →₀ ℤ) :=
  lmapDomain ℤ ℤ (f ∘ ·)
@[simp] lemma map_single (f : E → F) {k : ℕ} (v : Fin (k + 1) → E) (a : ℤ) :
    map f k (single v a) = single (f ∘ v) a := by
  simp [-Finsupp.single_mul, map]
lemma map_comp (g : F → G) (f : E → F) (k : ℕ) : map (g ∘ f) k = map g k ∘ₗ map f k := by
  ext v
  simp [-Finsupp.single_mul, Function.comp_assoc]
@[simp] lemma map_id (k : ℕ) : map (id : E → E) k = LinearMap.id := by
  ext v
  simp [-Finsupp.single_mul]
lemma map_boundary (f : E → F) {k : ℕ} (c : (Fin (k + 2) → E) →₀ ℤ) :
    map f k (boundary E k c) = boundary F k (map f (k + 1) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp [-Finsupp.single_mul]
  | add c d hc hd => simp only [map_add, hc, hd]
  | single v a => simp [-Finsupp.single_mul, Function.comp_assoc]
def cone (b : E) (k : ℕ) : ((Fin (k + 1) → E) →₀ ℤ) →ₗ[ℤ] ((Fin (k + 2) → E) →₀ ℤ) :=
  lmapDomain ℤ ℤ fun v : Fin (k + 1) → E ↦ (Fin.cons b v : Fin (k + 2) → E)
@[simp] lemma cone_single (b : E) {k : ℕ} (v : Fin (k + 1) → E) (a : ℤ) :
    cone b k (single v a) = single (Fin.cons b v) a := by
  simp [-Finsupp.single_mul, cone]
lemma boundary_cone (b : E) (k : ℕ) (c : (Fin (k + 2) → E) →₀ ℤ) :
    boundary E (k + 1) (cone b (k + 1) c) = c - cone b k (boundary E k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp [-Finsupp.single_mul]
  | add c d hc hd => simp only [map_add, hc, hd]; abel
  | single v a =>
    have h (j : Fin (k + 2)) : j.removeNth v = v ∘ j.succAbove := funext (j.removeNth_apply v)
    rw [cone_single, boundary_single, Fin.sum_univ_succ, boundary_single]
    simp [-Finsupp.single_mul, pow_succ, sub_eq_add_neg, mul_comm, h]
section Subdivision
variable [ConvexSpace ℝ E] [ConvexSpace ℝ F]
variable (E) in
def subdivision (k : ℕ) : ((Fin (k + 1) → E) →₀ ℤ) →ₗ[ℤ] ((Fin (k + 1) → E) →₀ ℤ) :=
  linearCombination ℤ fun v ↦ ∑ π : Perm (Fin (k + 1)),
    single (StdSimplex.affineMapMk (R := ℝ) v ∘ BarycentricSubdivision.vertex π) (π.sign : ℤ)
@[simp] lemma subdiv_single {k : ℕ} (v : Fin (k + 1) → E) (a : ℤ) :
    subdivision E k (single v a) = ∑ π : Perm (Fin (k + 1)),
      single (StdSimplex.affineMapMk (R := ℝ) v ∘ BarycentricSubdivision.vertex π)
        (a * π.sign) := by
  simp [-Finsupp.single_mul, subdivision, Finset.smul_sum, smul_single]
@[simp] lemma subdiv_zero : subdivision E 0 = LinearMap.id := by
  have : Subsingleton (Perm (Fin (0 + 1))) :=
    ⟨fun _ _ ↦ Equiv.ext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _⟩
  ext v
  simp only [LinearMap.coe_comp, Function.comp_apply, lsingle_apply, subdiv_single,
    LinearMap.id_comp]
  rw [Fintype.sum_subsingleton _ 1, Perm.sign_one, Units.val_one, mul_one]
  have hv : ⇑(StdSimplex.affineMapMk (R := ℝ) v) ∘ BarycentricSubdivision.vertex 1 = v := by
    funext i
    rw [Function.comp_apply, Subsingleton.elim (BarycentricSubdivision.vertex 1 i) (.single i),
      StdSimplex.affineMapMk_single]
  rw [hv]
lemma boundary_subdiv (k : ℕ) :
    boundary E k ∘ₗ subdivision E (k + 1) = subdivision E k ∘ₗ boundary E k := by
  refine lhom_ext' fun v ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, lsingle_apply, subdiv_single,
    boundary_single, map_sum, one_mul]
  have h := BarycentricSubdivision.sum_sign_boundary
    (fun w ↦ single (⇑(StdSimplex.affineMapMk (R := ℝ) v) ∘ w) (1 : ℤ))
  have hv (j : Fin (k + 2)) : ⇑(StdSimplex.affineMapMk (R := ℝ) (v ∘ j.succAbove)) =
      ⇑(StdSimplex.affineMapMk (R := ℝ) v) ∘ StdSimplex.map j.succAbove := by
    funext x
    simp [-Finsupp.single_mul, StdSimplex.affineMapMk_apply]
  simp only [Finset.smul_sum, Units.smul_def, smul_single, smul_eq_mul, mul_one] at h
  simp only [hv, Function.comp_assoc]
  exact h
lemma map_subdiv (f : ConvexSpace.AffineMap ℝ E F) {k : ℕ} (c : (Fin (k + 1) → E) →₀ ℤ) :
    map f k (subdivision E k c) = subdivision F k (map f k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp [-Finsupp.single_mul]
  | add c d hc hd => simp only [map_add, hc, hd]
  | single v a => simp [-Finsupp.single_mul, ← Function.comp_assoc, ← StdSimplex.comp_affineMapMk]
def simplex (k : ℕ) : (Fin (k + 1) → StdSimplex ℝ (Fin (k + 1))) →₀ ℤ :=
  single StdSimplex.single 1
lemma simplex_def (k : ℕ) : simplex k = single StdSimplex.single 1 := (rfl)
lemma map_affineMapMk_simplex {k : ℕ} (v : Fin (k + 1) → E) :
    map (StdSimplex.affineMapMk (R := ℝ) v) k (simplex k) = single v 1 := by
  rw [simplex, map_single]
  congr 1
  funext i
  simp [-Finsupp.single_mul]
end Subdivision
section Singular
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] (R : C)
  {X Y : TopCat.{w}}
def singChain {m : ℕ} (σ : C(StdSimplex ℝ (Fin (m + 1)), X)) (k : ℕ) :
    ((Fin (k + 1) → StdSimplex ℝ (Fin (m + 1))) →₀ ℤ) →ₗ[ℤ]
      (R ⟶ ((TopCat.toSSet.obj X).chainComplex R).X k) :=
  linearCombination ℤ fun v ↦ (TopCat.toSSet.obj X).ιChainComplex
    ((X.toSSetObjEquiv _).symm (σ.comp (StdSimplex.contAffineMapMk v)))
variable {R}
@[simp] lemma singChain_single {m : ℕ} (σ : C(StdSimplex ℝ (Fin (m + 1)), X)) {k : ℕ}
    (v : Fin (k + 1) → StdSimplex ℝ (Fin (m + 1))) (a : ℤ) :
    singChain R σ k (single v a) = a • (TopCat.toSSet.obj X).ιChainComplex
      ((X.toSSetObjEquiv _).symm (σ.comp (StdSimplex.contAffineMapMk v))) := by
  simp [-Finsupp.single_mul, singChain]
lemma singChain_boundary {m : ℕ} (σ : C(StdSimplex ℝ (Fin (m + 1)), X)) {k : ℕ}
    (c : (Fin (k + 2) → StdSimplex ℝ (Fin (m + 1))) →₀ ℤ) :
    singChain R σ k (boundary _ k c) =
      singChain R σ (k + 1) c ≫ ((TopCat.toSSet.obj X).chainComplex R).d (k + 1) k := by
  induction c using Finsupp.induction_linear with
  | zero => simp [-Finsupp.single_mul]
  | add c d hc hd => simp only [map_add, hc, hd, Preadditive.add_comp]
  | single v a =>
    simp [-Finsupp.single_mul, Finset.smul_sum, mul_smul, SSet.ιChainComplex_d]
lemma singChain_δ {m : ℕ} (σ : TopCat.toSSet.obj X _⦋m + 1⦌) (j : Fin (m + 2)) {k : ℕ}
    (c : (Fin (k + 1) → StdSimplex ℝ (Fin (m + 1))) →₀ ℤ) :
    singChain R (X.toSSetObjEquiv _ ((TopCat.toSSet.obj X).δ j σ)) k c =
      singChain R (X.toSSetObjEquiv _ σ) k (map (StdSimplex.map j.succAbove) k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp [-Finsupp.single_mul]
  | add c d hc hd => simp only [map_add, hc, hd]
  | single v a =>
    simp only [singChain_single, map_single]
    congr 1
    exact congrArg (TopCat.toSSet.obj X).ιChainComplex
      (TopCat.toSSetObjEquiv_symm_comp_affineMapMk_δ σ v j)
lemma singChain_simplex {n : ℕ} (σ : TopCat.toSSet.obj X _⦋n⦌) :
    singChain R (X.toSSetObjEquiv _ σ) n (simplex n) =
      (TopCat.toSSet.obj X).ιChainComplex σ := by
  rw [simplex, singChain_single, one_smul]
  congr 1
  apply (X.toSSetObjEquiv _).injective
  ext z
  simp [-Finsupp.single_mul, StdSimplex.affineMapMk_apply]
lemma singChain_subdiv {m : ℕ} (σ : C(StdSimplex ℝ (Fin (m + 1)), X)) {k : ℕ}
    (c : (Fin (k + 1) → StdSimplex ℝ (Fin (m + 1))) →₀ ℤ) :
    singChain R σ k (subdivision _ k c) =
      singChain R σ k c ≫ singSubdivX R X k := by
  induction c using Finsupp.induction_linear with
  | zero => simp [-Finsupp.single_mul]
  | add c d hc hd => simp only [map_add, hc, hd, Preadditive.add_comp]
  | single v a =>
    have hv (π : Perm (Fin (k + 1))) :
        StdSimplex.contAffineMapMk (R := ℝ)
            (StdSimplex.affineMapMk (R := ℝ) v ∘ BarycentricSubdivision.vertex π) =
          (StdSimplex.contAffineMapMk v).comp
            (StdSimplex.contAffineMapMk (BarycentricSubdivision.vertex π)) := by
      ext x : 1
      simp [-Finsupp.single_mul, ← StdSimplex.comp_affineMapMk]
    simp [-Finsupp.single_mul, hv, Finset.smul_sum, mul_smul, Units.smul_def, ContinuousMap.comp_assoc]
lemma singChain_subdiv_iterate {m k n : ℕ}
    (σ : C(StdSimplex ℝ (Fin (m + 1)), X))
    (c : (Fin (k + 1) → StdSimplex ℝ (Fin (m + 1))) →₀ ℤ) :
    singChain R σ k ((subdivision _ k)^[n] c) =
      singChain R σ k c ≫
        ((CategoryTheory.End.of (singSubdivChainMap R X)) ^ n).asHom.f k := by
  induction n with
  | zero => simp [-Finsupp.single_mul]
  | succ n ih =>
    rw [Function.iterate_succ_apply', singChain_subdiv, ih, pow_succ']
    simp [-Finsupp.single_mul, Category.assoc]
lemma singChain_subdiv_simplex {n : ℕ} (σ : TopCat.toSSet.obj X _⦋n⦌) :
    singChain R (X.toSSetObjEquiv _ σ) n (subdivision _ n (simplex n)) =
      (TopCat.toSSet.obj X).ιChainComplex σ ≫ singSubdivX R X n := by
  rw [singChain_subdiv, singChain_simplex]
end Singular
end AffineChain
end TauCeti
end
namespace Finset
variable (k : Type*) {V P ι : Type*} [DivisionRing k] [CharZero k] [AddCommGroup V] [Module k V]
  [AddTorsor V P] {s : Finset ι} {p : ι → P}
lemma centroid_vsub_eq_smul_sum_vsub (hs : s.Nonempty) (q : P) :
    s.centroid k p -ᵥ q = (#s : k)⁻¹ • ∑ i ∈ s, (p i -ᵥ q) := by
  rw [s.centroid_vsub_const k hs, centroid_def,
    affineCombination_eq_linear_combination (hw := s.sum_centroidWeights_eq_one_of_nonempty k hs)]
  simp [smul_sum]
end Finset
section
open Finset Metric
namespace Finset
variable {ι : Type*} {s t : Finset ι}
variable {V P : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V] [PseudoMetricSpace P]
  [NormedAddTorsor V P] {p : ι → P}
lemma dist_centroid_le_sum_dist (hs : s.Nonempty) (q : P) :
    dist (s.centroid ℝ p) q ≤ (#s : ℝ)⁻¹ * ∑ i ∈ s, dist (p i) q := by
  rw [dist_eq_norm_vsub V, centroid_vsub_eq_smul_sum_vsub ℝ hs, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  gcongr
  exact (norm_sum_le _ _).trans_eq (by simp [dist_eq_norm_vsub V])
lemma dist_centroid_le (hs : s.Nonempty) {q : P} {r : ℝ} (h : ∀ i ∈ s, dist (p i) q ≤ r) :
    dist (s.centroid ℝ p) q ≤ r := by
  refine (dist_centroid_le_sum_dist hs q).trans ?_
  rw [inv_mul_le_iff₀ (by simpa using hs.card_pos)]
  simpa using sum_le_card_nsmul s _ r h
lemma dist_centroid_centroid_le_of_subset [DecidableEq ι] {d : ℝ}
    (hd : ∀ i ∈ s \ t, ∀ j ∈ t, dist (p i) (p j) ≤ d) (hts : t ⊆ s) (ht : t.Nonempty) :
    dist (t.centroid ℝ p) (s.centroid ℝ p) ≤ (1 - (#t : ℝ) / #s) * d := by
  have hs := ht.mono hts
  have hcard : (#s : ℝ) ≠ 0 := by simpa using hs.ne_empty
  have htzero : ∑ i ∈ t, (p i -ᵥ t.centroid ℝ p) = 0 := by
    simpa [eq_comm (a := (0 : V)), ht.ne_empty] using
      centroid_vsub_eq_smul_sum_vsub ℝ (p := p) ht (t.centroid ℝ p)
  calc
    dist (t.centroid ℝ p) (s.centroid ℝ p)
        = ‖(#s : ℝ)⁻¹ • ∑ i ∈ s \ t, (p i -ᵥ t.centroid ℝ p)‖ := by
      rw [dist_comm, dist_eq_norm_vsub V, centroid_vsub_eq_smul_sum_vsub ℝ hs, ← sum_sdiff hts,
        htzero, add_zero]
    _ ≤ (#s : ℝ)⁻¹ * (#(s \ t) * d) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      gcongr
      have hle (i) (hi : i ∈ s \ t) : ‖p i -ᵥ t.centroid ℝ p‖ ≤ d := by
        rw [← dist_eq_norm_vsub V, dist_comm]
        exact dist_centroid_le ht fun j hj => by simpa [dist_comm] using hd i hi j hj
      simpa using norm_sum_le_of_le _ hle
    _ = (1 - (#t : ℝ) / #s) * d := by
      rw [card_sdiff_of_subset hts, Nat.cast_sub (card_le_card hts)]
      field_simp
end Finset
end
namespace Convexity.StdSimplex
variable {M N : Type*} [Finite M]
lemma weights_affineMapMk_subBarycenter (v : M → StdSimplex ℝ N) (S : Finset M)
    (hS : S.Nonempty) :
    ⇑(affineMapMk (R := ℝ) v (subBarycenter S hS)).weights =
      S.centroid ℝ fun m ↦ ⇑(v m).weights := by
  classical
  have := Fintype.ofFinite M
  rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
    (S.sum_centroidWeights_eq_one_of_nonempty ℝ hS)]
  ext n
  simp [weights_affineMapMk_apply, weights_subBarycenter, Finsupp.single_apply,
    Finset.sum_apply, Finset.centroidWeights_apply]
lemma dist_weights_affineMapMk_le [Fintype N] (v : M → StdSimplex ℝ N) {q : N → ℝ} {r : ℝ}
    (h : ∀ m, dist ⇑(v m).weights q ≤ r) (w : StdSimplex ℝ M) :
    dist ⇑(affineMapMk (R := ℝ) v w).weights q ≤ r := by
  have := Fintype.ofFinite M
  have hw : ⇑(affineMapMk (R := ℝ) v w).weights = ∑ m, w.weights m • ⇑(v m).weights := by
    ext n
    simp [weights_affineMapMk_apply, Finset.sum_apply]
  rw [hw, ← Metric.mem_closedBall]
  exact (convex_closedBall q r).sum_mem (fun m _ ↦ w.weights_nonneg m) w.total_of_fintype
    fun m _ ↦ h m
end Convexity.StdSimplex
noncomputable section
open Convexity Equiv Finset Metric
namespace TauCeti
variable {N : Type*} [Fintype N]
namespace BarycentricSubdivision
lemma dist_weights_affineMapMk_vertex_le_of_le {k : ℕ}
    (v : Fin (k + 1) → StdSimplex ℝ N) {d : ℝ}
    (hd : ∀ i j, dist ⇑(v i).weights ⇑(v j).weights ≤ d) (π : Perm (Fin (k + 1)))
    {i j : Fin (k + 1)} (hij : i ≤ j) :
    dist ⇑(StdSimplex.affineMapMk (R := ℝ) v (vertex π j)).weights
        ⇑(StdSimplex.affineMapMk (R := ℝ) v (vertex π i)).weights ≤
      ((j : ℝ) - i) / (k + 1 - i) * d := by
  rw [vertex_def, vertex_def, StdSimplex.weights_affineMapMk_subBarycenter,
    StdSimplex.weights_affineMapMk_subBarycenter]
  have h := dist_centroid_centroid_le_of_subset (fun a _ b _ ↦ hd a b)
    (map_subset_map.2 (Ici_subset_Ici.2 hij)) (nonempty_Ici.map (f := π.toEmbedding))
  simp only [card_map, Fin.card_Ici, Nat.cast_sub (Nat.le_of_lt i.is_lt),
    Nat.cast_sub (Nat.le_of_lt j.is_lt), Nat.cast_add, Nat.cast_one] at h
  have hpos : (0 : ℝ) < k + 1 - i := sub_pos.mpr (by exact_mod_cast i.is_lt)
  have heq : (1 : ℝ) - (k + 1 - j) / (k + 1 - i) = (j - i) / (k + 1 - i) := by
    field_simp
    ring
  rwa [heq] at h
lemma dist_weights_affineMapMk_vertex_le {k : ℕ} (v : Fin (k + 1) → StdSimplex ℝ N) {d : ℝ}
    (hd : ∀ i j, dist ⇑(v i).weights ⇑(v j).weights ≤ d) (π : Perm (Fin (k + 1)))
    (i j : Fin (k + 1)) :
    dist ⇑(StdSimplex.affineMapMk (R := ℝ) v (vertex π i)).weights
        ⇑(StdSimplex.affineMapMk (R := ℝ) v (vertex π j)).weights ≤ k / (k + 1) * d := by
  have hd₀ : 0 ≤ d := (dist_nonneg).trans (hd 0 0)
  have key {i j : Fin (k + 1)} (hij : i ≤ j) :
      dist ⇑(StdSimplex.affineMapMk (R := ℝ) v (vertex π j)).weights
          ⇑(StdSimplex.affineMapMk (R := ℝ) v (vertex π i)).weights ≤ k / (k + 1) * d := by
    refine (dist_weights_affineMapMk_vertex_le_of_le v hd π hij).trans ?_
    apply mul_le_mul_of_nonneg_right _ hd₀
    have hi : (i : ℝ) < k + 1 := by exact_mod_cast i.is_lt
    have hj : (j : ℝ) ≤ k := by exact_mod_cast j.is_le
    apply (div_le_div_iff₀ (sub_pos.mpr hi) (by positivity)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hj) (show (0 : ℝ) ≤ k + 1 by positivity)]
  rcases le_total i j with h | h
  · rw [dist_comm]
    exact key h
  · exact key h
end BarycentricSubdivision
namespace AffineChain
lemma dist_weights_le_of_mem_support_subdiv {k : ℕ}
    {c : (Fin (k + 1) → StdSimplex ℝ N) →₀ ℤ} {d : ℝ}
    (hc : ∀ v ∈ c.support, ∀ i j, dist ⇑(v i).weights ⇑(v j).weights ≤ d)
    {u : Fin (k + 1) → StdSimplex ℝ N} (hu : u ∈ (subdivision _ k c).support) (i j : Fin (k + 1)) :
    dist ⇑(u i).weights ⇑(u j).weights ≤ k / (k + 1) * d := by
  classical
  rw [← c.sum_single, map_finsuppSum] at hu
  obtain ⟨v, hv, hu⟩ := mem_biUnion.1 (Finsupp.support_sum hu)
  rw [subdiv_single] at hu
  obtain ⟨π, -, hπ⟩ := mem_biUnion.1 (Finsupp.support_finsetSum hu)
  obtain rfl := mem_singleton.1 (Finsupp.support_single_subset hπ)
  exact BarycentricSubdivision.dist_weights_affineMapMk_vertex_le v (hc v hv) π i j
lemma dist_weights_le_of_mem_support_subdiv_iterate {k n : ℕ}
    {c : (Fin (k + 1) → StdSimplex ℝ N) →₀ ℤ} {u : Fin (k + 1) → StdSimplex ℝ N}
    (hu : u ∈ ((subdivision _ k)^[n] c).support) (i j : Fin (k + 1)) :
    dist ⇑(u i).weights ⇑(u j).weights ≤ ((k : ℝ) / (k + 1)) ^ n := by
  induction n generalizing u i j with
  | zero =>
    rw [pow_zero]
    exact (dist_le_diam_of_mem (StdSimplex.isBounded_range_toFun_comp_weights N)
      ⟨u i, rfl⟩ ⟨u j, rfl⟩).trans (StdSimplex.diam_range_toFun_comp_weights_subset_closedBall N)
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at hu
    rw [pow_succ']
    exact dist_weights_le_of_mem_support_subdiv (fun v hv ↦ ih hv) hu i j
end AffineChain
end TauCeti
namespace ContinuousMap
variable {N : Type*} [Fintype N] {X : Type*} [TopologicalSpace X]
lemma exists_pos_forall_range_subset_of_dist_weights_lt (σ : C(StdSimplex ℝ N, X))
    {ι : Type*} {U : ι → Set X} (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = Set.univ) :
    ∃ δ > 0, ∀ {k : ℕ} (v : Fin (k + 1) → StdSimplex ℝ N),
      (∀ i j, dist ⇑(v i).weights ⇑(v j).weights < δ) →
        ∃ i, Set.range (σ.comp (StdSimplex.contAffineMapMk v)) ⊆ U i := by
  have hemb := StdSimplex.isEmbedding_toFun_comp_weights ℝ N
  choose V hV hσV using fun i ↦ hemb.isInducing.isOpen_iff.1 ((hU i).preimage σ.continuous)
  have hcover : Set.range (fun w : StdSimplex ℝ N ↦ ⇑w.weights) ⊆ ⋃ i, V i := by
    rintro _ ⟨w, rfl⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov.symm ▸ Set.mem_univ (σ w))
    have hw : w ∈ (fun t : StdSimplex ℝ N ↦ ⇑t.weights) ⁻¹' V i := by
      rw [hσV i]
      exact hi
    exact Set.mem_iUnion.2 ⟨i, hw⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (isCompact_range hemb.continuous) hV
    hcover
  refine ⟨δ, hδ, fun {k} v hv ↦ ?_⟩
  obtain ⟨i, hi⟩ := hball _ ⟨v 0, rfl⟩
  refine ⟨i, ?_⟩
  rintro _ ⟨w, rfl⟩
  have hr : univ.sup' univ_nonempty (fun m ↦ dist ⇑(v m).weights ⇑(v 0).weights) < δ :=
    (sup'_lt_iff _).2 fun m _ ↦ hv m 0
  have hw : StdSimplex.affineMapMk (R := ℝ) v w ∈ σ ⁻¹' U i := by
    rw [← hσV i]
    exact hi (mem_ball.2 ((StdSimplex.dist_weights_affineMapMk_le v
      (fun m ↦ le_sup' (fun m ↦ dist ⇑(v m).weights ⇑(v 0).weights) (mem_univ m)) w).trans_lt hr))
  simpa using hw
end ContinuousMap
namespace ContinuousMap
open TauCeti.AffineChain
variable {N : Type*} [Finite N] {X : Type*} [TopologicalSpace X]
lemma exists_forall_mem_support_subdiv_iterate_range_subset (σ : C(StdSimplex ℝ N, X))
    {ι : Type*} {U : ι → Set X} (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = Set.univ) (k : ℕ) :
    ∃ n₀, ∀ n ≥ n₀, ∀ (c : (Fin (k + 1) → StdSimplex ℝ N) →₀ ℤ),
      ∀ u ∈ ((subdivision _ k)^[n] c).support,
        ∃ i, Set.range (σ.comp (StdSimplex.contAffineMapMk u)) ⊆ U i := by
  have := Fintype.ofFinite N
  obtain ⟨δ, hδ, hsmall⟩ := σ.exists_pos_forall_range_subset_of_dist_weights_lt hU hcov
  have hq₀ : (0 : ℝ) ≤ k / (k + 1) := by positivity
  have hq₁ : (k : ℝ) / (k + 1) < 1 := (div_lt_one (by positivity)).2 (lt_add_one _)
  obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one hδ hq₁
  refine ⟨n₀, fun n hn c u hu ↦ hsmall u fun i j ↦ ?_⟩
  exact ((dist_weights_le_of_mem_support_subdiv_iterate hu i j).trans
    (pow_le_pow_of_le_one hq₀ hq₁.le hn)).trans_lt hn₀
end ContinuousMap
end
noncomputable section
open CategoryTheory Limits Convexity Simplicial Equiv AlgebraicTopology Finsupp
universe w v u
namespace TauCeti
namespace AffineChain
variable {E F : Type*}
section Prism
variable [ConvexSpace ℝ E] [ConvexSpace ℝ F]
def prismModel (k : ℕ) : (Fin (k + 2) → StdSimplex ℝ (Fin (k + 1))) →₀ ℤ :=
  match k with
  | 0 => 0
  | k + 1 => cone StdSimplex.barycenter (k + 1) (simplex (k + 1) -
      subdivision _ (k + 1) (simplex (k + 1)) -
      ∑ j : Fin (k + 2), ((-1 : ℤ) ^ (j : ℕ)) • map (StdSimplex.map j.succAbove) (k + 1)
        (prismModel k))
variable (E) in
def prism (k : ℕ) : ((Fin (k + 1) → E) →₀ ℤ) →ₗ[ℤ] ((Fin (k + 2) → E) →₀ ℤ) :=
  linearCombination ℤ fun v ↦ map (StdSimplex.affineMapMk (R := ℝ) v) (k + 1) (prismModel k)
@[simp] lemma prism_single {k : ℕ} (v : Fin (k + 1) → E) (a : ℤ) :
    prism E k (single v a) =
      a • map (StdSimplex.affineMapMk (R := ℝ) v) (k + 1) (prismModel k) := by
  simp [prism]
lemma prism_simplex (k : ℕ) : prism _ k (simplex k) = prismModel k := by
  have : ⇑(StdSimplex.affineMapMk (R := ℝ) (StdSimplex.single : Fin (k + 1) → _)) = id := by
    funext x
    simp [StdSimplex.affineMapMk_apply]
  rw [simplex_def, prism_single, this, map_id, one_smul, LinearMap.id_apply]
lemma prism_boundary_simplex (k : ℕ) :
    prism _ k (boundary _ k (simplex (k + 1))) = ∑ j : Fin (k + 2),
      ((-1 : ℤ) ^ (j : ℕ)) • map (StdSimplex.map j.succAbove) (k + 1) (prismModel k) := by
  rw [simplex_def, boundary_single, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have : ⇑(StdSimplex.affineMapMk (R := ℝ)
      ((StdSimplex.single : Fin (k + 2) → _) ∘ j.succAbove)) = StdSimplex.map j.succAbove := by
    funext x
    rw [StdSimplex.affineMapMk_apply, ← StdSimplex.iConvexComb_single (StdSimplex.map _ x),
      iConvexComb_map]
    rfl
  rw [one_mul, prism_single, this]
lemma map_prism (f : ConvexSpace.AffineMap ℝ E F) {k : ℕ} (c : (Fin (k + 1) → E) →₀ ℤ) :
    map f (k + 1) (prism E k c) = prism F k (map f k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd]
  | single v a =>
    simp only [prism_single, map_single, map_zsmul, ← LinearMap.comp_apply, ← map_comp,
      ← StdSimplex.comp_affineMapMk]
    rfl
@[simp] lemma prism_zero : prism E 0 = 0 := by
  refine lhom_ext' fun v ↦ LinearMap.ext_ring ?_
  simp [prismModel]
lemma prismModel_succ (k : ℕ) : prismModel (k + 1) = cone StdSimplex.barycenter (k + 1)
    (simplex (k + 1) - subdivision _ (k + 1) (simplex (k + 1)) -
      prism _ k (boundary _ k (simplex (k + 1)))) := by
  rw [prism_boundary_simplex, prismModel]
private lemma boundary_prism_add_prism_boundary_simplex_of (k : ℕ)
    (hk : boundary _ k (prism _ k (boundary _ k (simplex (k + 1)))) =
      boundary _ k (simplex (k + 1)) - subdivision _ k (boundary _ k (simplex (k + 1)))) :
    boundary _ (k + 1) (prism _ (k + 1) (simplex (k + 1))) +
        prism _ k (boundary _ k (simplex (k + 1))) =
      simplex (k + 1) - subdivision _ (k + 1) (simplex (k + 1)) := by
  have hc : boundary _ k (simplex (k + 1) - subdivision _ (k + 1) (simplex (k + 1)) -
      prism _ k (boundary _ k (simplex (k + 1)))) = 0 := by
    rw [map_sub, map_sub, hk, ← LinearMap.comp_apply (boundary _ k) (subdivision _ (k + 1)),
      boundary_subdiv, LinearMap.comp_apply, sub_self]
  rw [prism_simplex, prismModel_succ, boundary_cone, hc, map_zero, sub_zero, sub_add_cancel]
private lemma boundary_prism_add_prism_boundary_of (k : ℕ)
    (h : boundary _ (k + 1) (prism _ (k + 1) (simplex (k + 1))) +
        prism _ k (boundary _ k (simplex (k + 1))) =
      simplex (k + 1) - subdivision _ (k + 1) (simplex (k + 1)))
    (c : (Fin (k + 2) → E) →₀ ℤ) :
    boundary E (k + 1) (prism E (k + 1) c) + prism E k (boundary E k c) =
      c - subdivision E (k + 1) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add]; rw [← sub_add_sub_comm, ← hc, ← hd]; abel
  | single v a =>
    rw [← smul_single_one, map_zsmul, map_zsmul, map_zsmul, map_zsmul, map_zsmul, ← smul_add,
      ← smul_sub, ← map_affineMapMk_simplex, ← map_prism, ← map_boundary,
      ← map_boundary, ← map_prism, ← map_subdiv, ← map_add, ← map_sub, h]
private lemma boundary_prism_add_prism_boundary_simplex (k : ℕ) :
    boundary _ (k + 1) (prism _ (k + 1) (simplex (k + 1))) +
        prism _ k (boundary _ k (simplex (k + 1))) =
      simplex (k + 1) - subdivision _ (k + 1) (simplex (k + 1)) := by
  induction k with
  | zero =>
    refine boundary_prism_add_prism_boundary_simplex_of 0 ?_
    simp [prism_zero]
  | succ k ih =>
    refine boundary_prism_add_prism_boundary_simplex_of (k + 1) ?_
    have := boundary_prism_add_prism_boundary_of k ih (boundary _ (k + 1) (simplex (k + 2)))
    rw [← LinearMap.comp_apply (boundary _ k) (boundary _ (k + 1)), boundary_boundary,
      LinearMap.zero_apply, map_zero, add_zero] at this
    exact this
lemma boundary_prism_add_prism_boundary (k : ℕ) (c : (Fin (k + 2) → E) →₀ ℤ) :
    boundary E (k + 1) (prism E (k + 1) c) + prism E k (boundary E k c) =
      c - subdivision E (k + 1) c :=
  boundary_prism_add_prism_boundary_of k (boundary_prism_add_prism_boundary_simplex k) c
end Prism
end AffineChain
open AffineChain
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] (R : C)
  (X : TopCat.{w})
def singPrismX (n : ℕ) :
    ((TopCat.toSSet.obj X).chainComplex R).X n ⟶ ((TopCat.toSSet.obj X).chainComplex R).X (n + 1) :=
  Cofan.IsColimit.desc ((TopCat.toSSet.obj X).isColimitChainComplexXCofan R n) fun σ ↦
    singChain R (X.toSSetObjEquiv _ σ) (n + 1) (prismModel n)
variable {R X} in
@[simp] lemma ιChains_singPrismX {n : ℕ} (σ : TopCat.toSSet.obj X _⦋n⦌) :
    (TopCat.toSSet.obj X).ιChainComplex σ ≫ singPrismX R X n =
      singChain R (X.toSSetObjEquiv _ σ) (n + 1) (prismModel n) :=
  Cofan.IsColimit.fac _ _ σ
@[simp] lemma ιChains_singPrismX_assoc : type_of% (reassoc_of% @ιChains_singPrismX) := @(reassoc_of% @ιChains_singPrismX)
@[simp] lemma singPrismX_zero : singPrismX R X 0 = 0 := by
  ext σ
  simp [prismModel]
lemma singPrismX_boundary_add_boundary_singPrismX (n : ℕ) :
    ((TopCat.toSSet.obj X).chainComplex R).d (n + 1) n ≫ singPrismX R X n +
        singPrismX R X (n + 1) ≫ ((TopCat.toSSet.obj X).chainComplex R).d (n + 2) (n + 1) =
      𝟙 _ - singSubdivX R X (n + 1) := by
  ext σ
  have h := congrArg (singChain R (X.toSSetObjEquiv _ σ) (n + 1))
    (boundary_prism_add_prism_boundary (E := StdSimplex ℝ (Fin (n + 2))) n (simplex (n + 1)))
  rw [map_add, map_sub, singChain_boundary, prism_simplex, singChain_simplex,
    singChain_subdiv_simplex, prism_boundary_simplex] at h
  simp only [Preadditive.comp_add, Preadditive.comp_sub, Category.comp_id,
    ιChains_singPrismX_assoc, SSet.ιChainComplex_d_assoc, Preadditive.sum_comp,
    Preadditive.zsmul_comp, ιChains_singPrismX, singChain_δ]
  rw [← h, map_sum]
  simp only [map_zsmul]
  exact add_comm _ _
def singSubdivHtpy : Homotopy (𝟙 _) (singSubdivChainMap R X) :=
  Homotopy.equivSubZero.symm <| Homotopy.mkChains _ (singPrismX R X) (by simp)
    fun n ↦ by simp [singPrismX_boundary_add_boundary_singPrismX]
@[simp] lemma singSubdivHtpy_hom (n : ℕ) :
    (singSubdivHtpy R X).hom n (n + 1) = singPrismX R X n := by
  unfold singSubdivHtpy
  simp [Homotopy.equivSubZero, Homotopy.mkChains]
end TauCeti
end
noncomputable section
open CategoryTheory Limits Convexity Simplicial AlgebraicTopology Opposite
universe w v u
namespace SSet.Subcomplex
variable {X : TopCat.{w}}
class IsAffineStable (S : (TopCat.toSSet.obj X).Subcomplex) : Prop where
  comp_affineMapMk_mem {m k : ℕ} {σ : TopCat.toSSet.obj X _⦋m⦌} (hσ : σ ∈ S.obj (op ⦋m⦌))
    (v : Fin (k + 1) → StdSimplex ℝ (Fin (m + 1))) :
    (X.toSSetObjEquiv _).symm ((X.toSSetObjEquiv _ σ).comp (StdSimplex.contAffineMapMk v)) ∈
      S.obj (op ⦋k⦌)
end SSet.Subcomplex
namespace TauCeti
open AffineChain SSet.Subcomplex
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] (R : C)
  {X : TopCat.{w}} (S : (TopCat.toSSet.obj X).Subcomplex) [S.IsAffineStable]
namespace AffineChain
def subcxChain {m : ℕ} (σ : (S : SSet) _⦋m⦌) (k : ℕ) :
    ((Fin (k + 1) → StdSimplex ℝ (Fin (m + 1))) →₀ ℤ) →ₗ[ℤ]
      (R ⟶ ((S : SSet).chainComplex R).X k) :=
  Finsupp.linearCombination ℤ fun v ↦ (S : SSet).ιChainComplex
    ⟨(X.toSSetObjEquiv _).symm
      ((X.toSSetObjEquiv _ σ.val).comp (StdSimplex.contAffineMapMk v)),
      IsAffineStable.comp_affineMapMk_mem σ.property v⟩
@[simp] lemma subcxChain_single {m k : ℕ} (σ : (S : SSet) _⦋m⦌)
    (v : Fin (k + 1) → StdSimplex ℝ (Fin (m + 1))) (a : ℤ) :
    subcxChain R S σ k (Finsupp.single v a) = a • (S : SSet).ιChainComplex
      ⟨(X.toSSetObjEquiv _).symm
        ((X.toSSetObjEquiv _ σ.val).comp (StdSimplex.contAffineMapMk v)),
        IsAffineStable.comp_affineMapMk_mem σ.property v⟩ := by
  simp [subcxChain]
@[simp] lemma subcxChain_ι {m k : ℕ} (σ : (S : SSet) _⦋m⦌)
    (c : (Fin (k + 1) → StdSimplex ℝ (Fin (m + 1))) →₀ ℤ) :
    subcxChain R S σ k c ≫ (SSet.chainComplexMap S.ι R).f k =
      singChain R (X.toSSetObjEquiv _ σ.val) k c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, Preadditive.add_comp, hc, hd]
  | single v a =>
    simp only [subcxChain_single, singChain_single, Preadditive.zsmul_comp]
    exact congrArg (a • ·) (SSet.ι_chainComplexMap_f ..)
end AffineChain
def subcxSubdivX (n : ℕ) :
    ((S : SSet).chainComplex R).X n ⟶ ((S : SSet).chainComplex R).X n :=
  Cofan.IsColimit.desc ((S : SSet).isColimitChainComplexXCofan R n)
    fun σ ↦ subcxChain R S σ n (subdivision _ n (simplex n))
@[simp] lemma ιChains_subcxSubdivX {n : ℕ} (σ : (S : SSet) _⦋n⦌) :
    (S : SSet).ιChainComplex σ ≫ subcxSubdivX R S n =
      subcxChain R S σ n (subdivision _ n (simplex n)) :=
  Cofan.IsColimit.fac _ _ σ
@[simp] lemma ιChains_subcxSubdivX_assoc : type_of% (reassoc_of% @ιChains_subcxSubdivX) := @(reassoc_of% @ιChains_subcxSubdivX)
@[simp] lemma subcxSubdivX_ι (n : ℕ) :
    subcxSubdivX R S n ≫ (SSet.chainComplexMap S.ι R).f n =
      (SSet.chainComplexMap S.ι R).f n ≫ singSubdivX R X n := by
  ext σ
  simp [singChain_subdiv_simplex, SSet.ι_chainComplexMap_f_assoc]
def subcxPrismX (n : ℕ) :
    ((S : SSet).chainComplex R).X n ⟶ ((S : SSet).chainComplex R).X (n + 1) :=
  Cofan.IsColimit.desc ((S : SSet).isColimitChainComplexXCofan R n)
    fun σ ↦ subcxChain R S σ (n + 1) (prismModel n)
@[simp] lemma ιChains_subcxPrismX {n : ℕ} (σ : (S : SSet) _⦋n⦌) :
    (S : SSet).ιChainComplex σ ≫ subcxPrismX R S n =
      subcxChain R S σ (n + 1) (prismModel n) :=
  Cofan.IsColimit.fac _ _ σ
@[simp] lemma ιChains_subcxPrismX_assoc : type_of% (reassoc_of% @ιChains_subcxPrismX) := @(reassoc_of% @ιChains_subcxPrismX)
@[simp] lemma subcxPrismX_ι (n : ℕ) :
    subcxPrismX R S n ≫ (SSet.chainComplexMap S.ι R).f (n + 1) =
      (SSet.chainComplexMap S.ι R).f n ≫ singPrismX R X n := by
  ext σ
  simp [SSet.ι_chainComplexMap_f_assoc]
variable {Y : TopCat.{w}} (T : (TopCat.toSSet.obj Y).Subcomplex) [T.IsAffineStable]
  (f : X ⟶ Y) (g : (S : SSet) ⟶ (T : SSet)) (hg : g ≫ T.ι = S.ι ≫ TopCat.toSSet.map f)
include hg
end TauCeti
end
section
open Simplicial CategoryTheory Limits Topology TopologicalSpace
universe u
namespace TopCat
variable {X : TopCat.{u}}
lemma mem_range_toSSet_subtypeVal_iff (S : Set X) (n : SimplexCategoryᵒᵖ)
    (σ : (toSSet.obj X).obj n) :
    σ ∈ (SSet.Subcomplex.range
      (toSSet.map (ofHom (ContinuousMap.subtypeVal S)))).obj n ↔
      Set.range (X.toSSetObjEquiv n σ) ⊆ S := by
  rw [Subfunctor.range_obj,
    (IsInducing.subtypeVal : IsInducing
      (ofHom (ContinuousMap.subtypeVal S))).mem_range_toSSet_map_app_iff n σ]
  rw [ConcreteCategory.hom_ofHom,
    show Set.range (⇑(ContinuousMap.subtypeVal S)) = S from Subtype.range_coe]
end TopCat
end
noncomputable section
open CategoryTheory Limits Convexity Simplicial AlgebraicTopology Finsupp
universe w v u
namespace TopCat
variable (X : TopCat.{w}) {ι : Type*}
def smallSingSubcx (U : ι → Set X) : (toSSet.obj X).Subcomplex where
  obj n := {σ | ∃ i, Set.range (X.toSSetObjEquiv n σ) ⊆ U i}
  map f σ := by
    rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hi ⟨StdSimplex.map f.unop z,
      (toSSetObjEquiv_naturality_apply f.unop σ z).symm⟩
@[simp] lemma mem_smallSingSubcx_iff (U : ι → Set X) {n : SimplexCategoryᵒᵖ}
    (σ : (toSSet.obj X).obj n) :
    σ ∈ (X.smallSingSubcx U).obj n ↔
      ∃ i, Set.range (X.toSSetObjEquiv n σ) ⊆ U i :=
  Iff.rfl
lemma exists_range_comp_affineMapMk_subset_of_mem_smallSingSubcx
    (U : ι → Set X) {m k : ℕ} {σ : (toSSet.obj X) _⦋m⦌}
    (hσ : σ ∈ (X.smallSingSubcx U).obj _)
    (a : Fin (k + 1) → StdSimplex ℝ (Fin (m + 1))) :
    ∃ i, Set.range ((X.toSSetObjEquiv _ σ).comp (StdSimplex.contAffineMapMk a)) ⊆ U i := by
  obtain ⟨i, hi⟩ := (mem_smallSingSubcx_iff X U σ).1 hσ
  refine ⟨i, ?_⟩
  rw [ContinuousMap.coe_comp]
  exact (Set.range_comp_subset_range _ _).trans hi
instance (U : ι → Set X) : (X.smallSingSubcx U).IsAffineStable where
  comp_affineMapMk_mem hσ v := by
    rw [mem_smallSingSubcx_iff, Equiv.apply_symm_apply]
    exact X.exists_range_comp_affineMapMk_subset_of_mem_smallSingSubcx U hσ v
variable {X} (U : ι → Set X)
def toSmallSingSubcx {S : Set X} {i : ι} (h : S ⊆ U i) :
    toSSet.obj (of S) ⟶ (X.smallSingSubcx U : SSet) :=
  SSet.Subcomplex.lift (toSSet.map (ofHom (ContinuousMap.subtypeVal S))) (by
    rintro n _ ⟨σ, rfl⟩
    rw [mem_smallSingSubcx_iff, TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app,
      ContinuousMap.coe_comp, Set.range_comp]
    exact ⟨i, (Set.image_subset_range _ _).trans fun _ ⟨x, hx⟩ ↦ hx ▸ h x.property⟩)
@[simp] lemma toSmallSingSubcx_ι {S : Set X} {i : ι} (h : S ⊆ U i) :
    toSmallSingSubcx U h ≫ (X.smallSingSubcx U).ι =
      toSSet.map (ofHom (ContinuousMap.subtypeVal S)) :=
  SSet.Subcomplex.lift_ι _ _
end TopCat
namespace TauCeti
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] (R : C)
  {X : TopCat.{w}} {ι : Type*} (U : ι → Set X)
namespace AffineChain
lemma exists_singChain_small_factor {m k : ℕ}
    (σ : C(StdSimplex ℝ (Fin (m + 1)), X))
    (c : (Fin (k + 1) → StdSimplex ℝ (Fin (m + 1))) →₀ ℤ)
    (hc : ∀ v ∈ c.support, ∃ i,
      Set.range (σ.comp (StdSimplex.contAffineMapMk v)) ⊆ U i) :
    ∃ f : R ⟶ ((X.smallSingSubcx U : SSet).chainComplex R).X k,
      f ≫ (SSet.chainComplexMap (X.smallSingSubcx U).ι R).f k =
        singChain R σ k c := by
  classical
  have hsing : singChain R σ k c =
      ∑ v : {v // v ∈ c.support}, c v • (TopCat.toSSet.obj X).ιChainComplex
        ((X.toSSetObjEquiv _).symm (σ.comp (StdSimplex.contAffineMapMk v))) := by
    calc
      _ = singChain R σ k (c.sum fun v a ↦ single v a) := by rw [c.sum_single]
      _ = c.sum fun v a ↦ a • (TopCat.toSSet.obj X).ιChainComplex
          ((X.toSSetObjEquiv _).symm (σ.comp (StdSimplex.contAffineMapMk v))) := by
        rw [map_finsuppSum]
        simp only [singChain_single]
      _ = _ := by
        rw [Finsupp.sum, ← Finset.sum_attach, Finset.attach_eq_univ]
  let smallSimplex (v : Fin (k + 1) → StdSimplex ℝ (Fin (m + 1))) (hv : v ∈ c.support) :
      (X.smallSingSubcx U : SSet) _⦋k⦌ :=
    ⟨(X.toSSetObjEquiv _).symm (σ.comp (StdSimplex.contAffineMapMk v)), by
      rw [TopCat.mem_smallSingSubcx_iff, Equiv.apply_symm_apply]
      exact hc v hv⟩
  let f : R ⟶ ((X.smallSingSubcx U : SSet).chainComplex R).X k :=
    ∑ v : {v // v ∈ c.support}, c v •
      (X.smallSingSubcx U : SSet).ιChainComplex (smallSimplex v v.property)
  refine ⟨f, ?_⟩
  rw [hsing]
  simp only [f, Preadditive.sum_comp, Preadditive.zsmul_comp,
    SSet.ι_chainComplexMap_f]
  rfl
end AffineChain
open AffineChain
lemma exists_iterate_singSubdiv_factor_small (hU : ∀ i, IsOpen (U i))
    (hcov : ⋃ i, U i = Set.univ) {k : ℕ} (σ : TopCat.toSSet.obj X _⦋k⦌) :
    ∃ n₀, ∀ n ≥ n₀,
      ∃ f : R ⟶ ((X.smallSingSubcx U : SSet).chainComplex R).X k,
        f ≫ (SSet.chainComplexMap (X.smallSingSubcx U).ι R).f k =
          (TopCat.toSSet.obj X).ιChainComplex σ ≫
            ((CategoryTheory.End.of (singSubdivChainMap R X)) ^ n).asHom.f k := by
  obtain ⟨n₀, hn₀⟩ := ContinuousMap.exists_forall_mem_support_subdiv_iterate_range_subset
    (X.toSSetObjEquiv _ σ) hU hcov k
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨f, hf⟩ := exists_singChain_small_factor R U (X.toSSetObjEquiv _ σ)
    ((subdivision _ k)^[n] (simplex k)) (hn₀ n hn (simplex k))
  refine ⟨f, hf.trans ?_⟩
  rw [singChain_subdiv_iterate, singChain_simplex]
end TauCeti
end
noncomputable section
open CategoryTheory Limits Convexity Simplicial AlgebraicTopology
universe w v u
namespace TauCeti
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] (R : C)
  {X : TopCat.{w}} {ι : Type*} (U : ι → Set X)
variable {R} in
lemma comp_singSubdivX_mem_chainRange {T : (TopCat.toSSet.obj X).Subcomplex}
    [T.IsAffineStable] {n : ℕ} {f : R ⟶ ((TopCat.toSSet.obj X).chainComplex R).X n}
    (hf : f ∈ chainRange R T.ι n) :
    f ≫ singSubdivX R X n ∈ chainRange R T.ι n := by
  obtain ⟨g, rfl⟩ := (mem_chainRange_iff _).1 hf
  exact (mem_chainRange_iff _).2 ⟨g ≫ subcxSubdivX R T n, by simp⟩
variable {R} in
lemma comp_singPrismX_mem_chainRange {T : (TopCat.toSSet.obj X).Subcomplex}
    [T.IsAffineStable] {n : ℕ} {f : R ⟶ ((TopCat.toSSet.obj X).chainComplex R).X n}
    (hf : f ∈ chainRange R T.ι n) :
    f ≫ singPrismX R X n ∈ chainRange R T.ι (n + 1) := by
  obtain ⟨g, rfl⟩ := (mem_chainRange_iff _).1 hf
  exact (mem_chainRange_iff _).2 ⟨g ≫ subcxPrismX R T n, by simp⟩
variable (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = Set.univ)
include hU hcov
def smallSingChainHtpyEquiv :
    HomotopyEquiv ((X.smallSingSubcx U : SSet).chainComplex R)
      ((TopCat.toSSet.obj X).chainComplex R) :=
  chainsMapHtpyEquivOfSubdiv (R := R) (i := (X.smallSingSubcx U).ι)
    (h := singSubdivHtpy R X)
    (fun _ _ hf ↦ by
      simpa only [singSubdivChainMap_f] using comp_singSubdivX_mem_chainRange hf)
    (fun _ _ hf ↦ by
      simpa only [singSubdivHtpy_hom] using comp_singPrismX_mem_chainRange hf)
    (fun _ σ ↦ by
      obtain ⟨m, hm⟩ := exists_iterate_singSubdiv_factor_small R U hU hcov σ
      exact ⟨m, (mem_chainRange_iff _).2 (hm m le_rfl)⟩)
@[simp] lemma smallSingChainHtpyEquiv_hom :
    (smallSingChainHtpyEquiv R U hU hcov).hom =
      SSet.chainComplexMap (X.smallSingSubcx U).ι R :=
  chainsMapHtpyEquivOfSubdiv_hom _ _ _
def smallSingHomolIso [CategoryWithHomology C] (n : ℕ) :
    ((X.smallSingSubcx U : SSet).chainComplex R).homology n ≅
      ((TopCat.toSSet.obj X).chainComplex R).homology n :=
  (smallSingChainHtpyEquiv R U hU hcov).toHomologyIso n
@[simp] lemma smallSingHomolIso_hom [CategoryWithHomology C] (n : ℕ) :
    (smallSingHomolIso R U hU hcov n).hom = HomologicalComplex.homologyMap
      (SSet.chainComplexMap (X.smallSingSubcx U).ι R) n := by
  rw [← smallSingChainHtpyEquiv_hom R U hU hcov]
  rfl
lemma isIso_homolMap_smallSingChainι [CategoryWithHomology C] (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap
      (SSet.chainComplexMap (X.smallSingSubcx U).ι R) n) := by
  rw [← smallSingHomolIso_hom R U hU hcov n]
  infer_instance
end TauCeti
end
section
open Function Set
@[simp] lemma Set.iUnion_vecCons_pair {X : Type*} (U V : Set X) : ⋃ i, ![U, V] i = U ∪ V := by
  simp only [Matrix.vecCons, Set.iUnion_cons, Set.iUnion_of_empty, Set.union_empty]
end
section
variable {X : Type*} [TopologicalSpace X] {U V : Set X}
lemma IsOpen.vecCons (hU : IsOpen U) (hV : IsOpen V) : ∀ i, IsOpen (![U, V] i) := by
  simp [Fin.forall_fin_two, hU, hV]
end
noncomputable section
open CategoryTheory Limits Topology
universe w v u
namespace TopCat
variable {X : TopCat.{w}}
variable (U V : Set X)
lemma bicartSq_range_toSSet_subtypeVal :
    SSet.Subcomplex.BicartSq
      (SSet.Subcomplex.range (toSSet.map (ofHom (ContinuousMap.subtypeVal (U ∩ V)))))
      (SSet.Subcomplex.range (toSSet.map (ofHom (ContinuousMap.subtypeVal U))))
      (SSet.Subcomplex.range (toSSet.map (ofHom (ContinuousMap.subtypeVal V))))
      (X.smallSingSubcx ![U, V]) where
  sup_eq := by
    ext n σ
    simp only [Subfunctor.max_obj, Set.mem_union, mem_range_toSSet_subtypeVal_iff,
      mem_smallSingSubcx_iff, Fin.exists_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  inf_eq := by
    ext n σ
    simp only [Subfunctor.min_obj, Set.mem_inter_iff, mem_range_toSSet_subtypeVal_iff]
    exact Set.subset_inter_iff.symm
lemma isPushout_toSSet_inter_smallSingSubcx :
    IsPushout (toSSet.map (ofHom (ContinuousMap.inclusion (Set.inter_subset_left (t := V)))))
      (toSSet.map (ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := U)))))
      (toSmallSingSubcx ![U, V] (Matrix.cons_val_zero U ![V]).superset)
      (toSmallSingSubcx ![U, V]
        ((Matrix.cons_val_one U ![V]).trans (Matrix.cons_val_zero V ![])).superset) := by
  let fI := toSSet.map (ofHom (ContinuousMap.subtypeVal (U ∩ V)))
  let fU := toSSet.map (ofHom (ContinuousMap.subtypeVal U))
  let fV := toSSet.map (ofHom (ContinuousMap.subtypeVal V))
  let A := SSet.Subcomplex.range fI
  let B := SSet.Subcomplex.range fU
  let C := SSet.Subcomplex.range fV
  let D := X.smallSingSubcx ![U, V]
  have sq : SSet.Subcomplex.BicartSq A B C D := bicartSq_range_toSSet_subtypeVal U V
  have hi : Mono fI := Functor.map_mono _ _
  have hu : Mono fU := Functor.map_mono _ _
  have hv : Mono fV := Functor.map_mono _ _
  refine sq.isPushout.of_iso'
    (asIso (SSet.Subcomplex.toRange fI))
    (asIso (SSet.Subcomplex.toRange fU))
    (asIso (SSet.Subcomplex.toRange fV)) (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [← cancel_mono B.ι]
    change fI = toSSet.map (ofHom (ContinuousMap.inclusion (Set.inter_subset_left (t := V)))) ≫ fU
    rw [← Functor.map_comp]
    rfl
  · rw [← cancel_mono C.ι]
    change fI = toSSet.map (ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := U)))) ≫ fV
    rw [← Functor.map_comp]
    rfl
  · rw [← cancel_mono D.ι]
    change fU = toSmallSingSubcx ![U, V]
      (Matrix.cons_val_zero U ![V]).superset ≫ D.ι
    exact (toSmallSingSubcx_ι _ _).symm
  · rw [← cancel_mono D.ι]
    change fV = toSmallSingSubcx ![U, V]
      ((Matrix.cons_val_one U ![V]).trans (Matrix.cons_val_zero V ![])).superset ≫ D.ι
    exact (toSmallSingSubcx_ι _ _).symm
variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
  {U V} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
variable {Y : TopCat.{w}} {U' V' : Set Y} (hU' : IsOpen U') (hV' : IsOpen V')
  (hUV' : U' ∪ V' = Set.univ) (f : X ⟶ Y) (hfU : Set.MapsTo f U U') (hfV : Set.MapsTo f V V')
end TopCat
end
namespace CategoryTheory.Limits
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {D : Type u'} [Category.{w'} D] [HasZeroMorphisms D]
  {E : Type*} [Category* E] [HasZeroMorphisms E]
instance (priority := 100) preservesBiproductsOfShape_of_preservesLimits_and_colimits
    (J : Type w) (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [PreservesLimitsOfShape (Discrete J) F] [PreservesColimitsOfShape (Discrete J) F] :
    PreservesBiproductsOfShape J F where
  preserves := fun {f} => { preserves := fun {b} hb => ⟨{
    isLimit := IsLimit.ofIsoLimit
      ((IsLimit.postcomposeHomEquiv (Discrete.compNatIsoDiscrete _ _) _).symm
        (isLimitOfPreserves F hb.isLimit))
      (Cone.ext (Iso.refl (F.obj b.pt)) (by
        rintro ⟨j⟩
        change F.map (b.π j) ≫ 𝟙 (F.obj (f j)) = 𝟙 (F.obj b.pt) ≫ F.map (b.π j)
        simp))
    isColimit := IsColimit.ofIsoColimit
      ((IsColimit.precomposeInvEquiv (Discrete.compNatIsoDiscrete _ _) _).symm
        (isColimitOfPreserves F hb.isColimit))
      (Cocone.ext (Iso.refl (F.obj b.pt)) (by
        rintro ⟨j⟩
        change (𝟙 (F.obj (f j)) ≫ F.map (b.ι j)) ≫ 𝟙 (F.obj b.pt) = F.map (b.ι j)
        simp)) }⟩ }
end CategoryTheory.Limits
section
open CategoryTheory Limits
universe w w' v u
namespace TauCeti
instance moduleCat_ab5OfSize (R : Type u) [Ring R] [UnivLE.{w, v}] [UnivLE.{w', v}] :
    AB5OfSize.{w, w'} (ModuleCat.{v} R) where
  ofShape J _ _ := by
    have : AB5OfSize.{v, v} (ModuleCat.{v} R) := ⟨fun J _ _ ↦
      HasExactColimitsOfShape.domain_of_functor J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})⟩
    have : AB5OfSize.{w, w'} (ModuleCat.{v} R) := AB5OfSize_of_univLE.{w, w', v, v} _
    exact AB5OfSize.ofShape J
instance moduleCat_ab4OfSize (R : Type u) [Ring R] [UnivLE.{w, v}] :
    AB4OfSize.{w} (ModuleCat.{v} R) := by
  have : HasFiniteBiproducts (ModuleCat.{v} R) := Abelian.hasFiniteBiproducts
  exact AB4.of_AB5 _
instance moduleCat_hasExactColimitsOfShape_discrete (R : Type u) [Ring R]
    (ι : Type w) [Small.{v} ι] : HasExactColimitsOfShape (Discrete ι) (ModuleCat.{v} R) :=
  HasExactColimitsOfShape.of_domain_equivalence _ (Discrete.equivalence (equivShrink.{v} ι)).symm
end TauCeti
end
section
open CategoryTheory

namespace CategoryTheory.ObjectProperty
open Limits
variable {J C : Type*} (K K' : Type*)
  [Category* K] [Category* K'] [Category* J] [Category* C]
instance [HasColimitsOfShape K' C] [HasLimitsOfShape K C]
    [PreservesLimitsOfShape K (colim (J := K') (C := C))] :
    ObjectProperty.IsClosedUnderLimitsOfShape
      (preservesColimitsOfShape K' : ObjectProperty (J ⥤ C)) K where
  limitsOfShape_le := by
    have : PreservesColimitsOfShape K' (lim (J := K) (C := C)) := by
      rwa [preservesColimitsOfShape_lim_iff_preservesLimitsOfShape_colim]
    intro G ⟨p⟩
    have := p.prop_diag_obj
    have : PreservesColimitsOfShape K' p.diag.flip := ⟨fun {F} ↦ ⟨fun {c} hc ↦
      ⟨evaluationJointlyReflectsColimits _
        (fun k ↦ isColimitOfPreserves (p.diag.obj k) hc)⟩⟩⟩
    let e : G ≅ p.diag.flip ⋙ lim :=
      NatIso.ofComponents
        (fun j ↦ (isLimitOfPreserves ((evaluation _ _).obj j) p.isLimit).conePointUniqueUpToIso
          (limit.isLimit (p.diag.flip.obj j))) (fun {j₁ j₂} f ↦ by
            dsimp
            ext
            simp [IsLimit.conePointUniqueUpToIso])
    exact preservesColimitsOfShape_of_natIso e.symm
instance [HasColimitsOfShape K' C] :
    ObjectProperty.IsClosedUnderColimitsOfShape
      (preservesColimitsOfShape K : ObjectProperty (J ⥤ C)) K' where
  colimitsOfShape_le := by
    rintro G ⟨h⟩
    have := h.prop_diag_obj
    have : PreservesColimitsOfShape K h.diag.flip := ⟨fun {F} ↦ ⟨fun {c} hc ↦
      ⟨evaluationJointlyReflectsColimits _
        (fun k' ↦ isColimitOfPreserves (h.diag.obj k') hc)⟩⟩⟩
    let e : h.diag.flip ⋙ colim ≅ G :=
      NatIso.ofComponents
        (fun j ↦ (colimit.isColimit (h.diag.flip.obj j)).coconePointUniqueUpToIso
          (isColimitOfPreserves ((evaluation _ _).obj j) h.isColimit))
    exact preservesColimitsOfShape_of_natIso e
end CategoryTheory.ObjectProperty
namespace CategoryTheory.ShortComplex
open Limits
variable {C : Type*} [Category* C] [HasZeroMorphisms C] [HasKernels C] [HasCokernels C]
variable (C) in
noncomputable def homolπNatTrans [CategoryWithHomology C] :
    cyclesFunctor C ⟶ homologyFunctor C where
  app S := S.homologyπ
  naturality _ _ f := (homologyπ_naturality f).symm
end CategoryTheory.ShortComplex
namespace CategoryTheory
open Limits
variable (C : Type*) [Category* C]
namespace ShortComplex
section
variable [HasZeroMorphisms C] [HasKernels C] [HasCokernels C]
noncomputable def cyclesFctFork :
    KernelFork (ShortComplex.π₂Toπ₃ (C := C)) :=
  KernelFork.ofι (iCyclesNatTrans C) (NatTrans.ext (funext fun S ↦ S.iCycles_g))
noncomputable def isLimitCyclesFctFork :
    IsLimit (cyclesFctFork C) :=
  evaluationJointlyReflectsLimits _
    (fun S ↦ (KernelFork.isLimitMapConeEquiv _ _).symm S.cyclesIsKernel)
end
section
variable [HasZeroMorphisms C] [HasKernels C] [HasCokernels C] [CategoryWithHomology C]
noncomputable def homolFctCofork : CokernelCofork (toCyclesNatTrans C) :=
  CokernelCofork.ofπ (homolπNatTrans C) (NatTrans.ext (funext fun S ↦ S.toCycles_comp_homologyπ))
noncomputable def isColimitHomolFctCofork :
    IsColimit (homolFctCofork C) :=
  evaluationJointlyReflectsColimits _
    (fun S ↦ (CokernelCofork.isColimitMapCoconeEquiv _ _).symm S.homologyIsCokernel)
end
end ShortComplex
end CategoryTheory
namespace CategoryTheory.ShortComplex
open Limits
variable {C : Type*} [Category* C] [Abelian C]
section
variable {J : Type*} [Category* J]
  [HasColimitsOfShape J C] [HasExactColimitsOfShape J C]
open ObjectProperty
instance : PreservesColimitsOfShape J (ShortComplex.cyclesFunctor C) :=
  (preservesColimitsOfShape J).prop_of_isLimit
    (ShortComplex.isLimitCyclesFctFork C) (by
      rintro (_ | _)
      all_goals
        dsimp
        infer_instance)
instance : PreservesColimitsOfShape J (ShortComplex.homologyFunctor C) :=
  (preservesColimitsOfShape J).prop_of_isColimit
    (ShortComplex.isColimitHomolFctCofork C) (by
      rintro (_ | _)
      all_goals
        dsimp
        infer_instance)
end
end CategoryTheory.ShortComplex
namespace HomologicalComplex
open CategoryTheory Limits
variable (C : Type*) [Category* C] [HasZeroMorphisms C] {ι : Type*} (c : ComplexShape ι)
instance shortComplexFunctor'_preservesColimitsOfShape (J : Type*) [Category* J]
    [HasColimitsOfShape J C] (i j k : ι) :
    PreservesColimitsOfShape J (shortComplexFunctor' C c i j k) where
  preservesColimit {F} := ⟨fun h ↦ ⟨by
    apply ShortComplex.isColimitOfIsColimitπ
    all_goals exact isColimitOfPreserves (HomologicalComplex.eval C _ _) h⟩⟩
instance shortComplexFunctor_preservesColimitsOfShape (J : Type*) [Category* J]
    [HasColimitsOfShape J C] (i : ι) :
    PreservesColimitsOfShape J (shortComplexFunctor C c i) :=
  inferInstanceAs (PreservesColimitsOfShape J (shortComplexFunctor' C c _ i _))
end HomologicalComplex
end
namespace TauCeti
open CategoryTheory CategoryTheory.Limits
universe w w' u' v'
variable {C : Type u'} [Category.{v'} C] [Abelian C]
variable {J : Type w} [Category.{w'} J] [HasColimitsOfShape J C] [HasExactColimitsOfShape J C]
variable {I : Type*} (c : ComplexShape I) (q : I)
instance homologicalComplexHomologyFunctor_preservesColimitsOfShape :
    PreservesColimitsOfShape J
      (HomologicalComplex.homologyFunctor C c q) := by
  exact preservesColimitsOfShape_of_natIso
    (HomologicalComplex.homologyFunctorIso C c q).symm
end TauCeti
namespace QuadraticMap
variable {ι : Type*} [Fintype ι]
lemma posDef_restr_span_singleton {R M : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] [AddCommGroup M] [Module R M] {Q : QuadraticForm R M} {y : M}
    (hy : 0 < Q y) : (Q.restrict (R ∙ y)).PosDef := by
  rintro ⟨w, hw⟩ hw0
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  have hc : c ≠ 0 := by
    rintro rfl
    exact hw0 (by simp)
  rw [restrict_apply, QuadraticMap.map_smul, smul_eq_mul]
  exact mul_pos (mul_self_pos.mpr hc) hy
end QuadraticMap
namespace QuadraticMap
variable {R M P : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup P]
  [Module R M] [Module R P]
lemma mem_radical_iff {Q : QuadraticMap R M P} {x : M} :
    x ∈ Q.radical ↔ Q x = 0 ∧ Q.polarBilin x = 0 := (Iff.rfl)
variable {M' : Type*} [AddCommGroup M'] [Module R M']
lemma radical_prod_radical_le_radical_prod (Q : QuadraticMap R M P)
    (Q' : QuadraticMap R M' P) : Q.radical.prod Q'.radical ≤ (Q.prod Q').radical := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  rw [SetLike.mem_coe, mem_radical_iff'] at hx hy
  rw [mem_radical_iff']
  exact ⟨by simp [hx.1, hy.1], fun n ↦ by simp [hx.2, hy.2]⟩
lemma radical_prod_of_ker_polarBilin_le_radical (Q : QuadraticMap R M P)
    (S : QuadraticMap R M' P) (hQ : Q.polarBilin.ker ≤ Q.radical) :
    (Q.prod S).radical = Q.radical.prod S.radical := by
  refine le_antisymm ?_ (Q.radical_prod_radical_le_radical_prod S)
  rintro ⟨x, y⟩ h
  obtain ⟨hval, hpol⟩ := mem_radical_iff.mp h
  have hpair (v : M × M') := DFunLike.congr_fun hpol v
  have hx : x ∈ Q.radical := hQ <| LinearMap.ext fun z ↦ by
    simpa [polarBilin_apply_apply] using hpair (z, 0)
  refine ⟨hx, mem_radical_iff.mpr ⟨?_, LinearMap.ext fun z ↦ ?_⟩⟩
  · simpa [hx.1] using hval
  · simpa [polarBilin_apply_apply] using hpair (0, z)
@[simp] lemma radical_prod [Invertible (2 : R)] (Q : QuadraticMap R M P) (Q' : QuadraticMap R M' P) :
    (Q.prod Q').radical = Q.radical.prod Q'.radical :=
  radical_prod_of_ker_polarBilin_le_radical Q Q' radical_eq_ker_polarBilin.ge
lemma radical_lift (Q : QuadraticMap R M P) {N : Submodule R M} (hN : N ≤ Q.radical) :
    (Q.lift N hN).radical = Q.radical.map N.mkQ := by
  ext x
  induction x using Submodule.Quotient.induction_on with
  | H m =>
    refine ⟨fun hx => ⟨m, ?_, rfl⟩, ?_⟩
    · obtain ⟨h0, hadd⟩ := mem_radical_iff'.mp hx
      exact mem_radical_iff'.mpr ⟨h0, fun n => by
        simpa only [← Submodule.Quotient.mk_add, lift_mk] using hadd (Submodule.Quotient.mk n)⟩
    · rintro ⟨m', hm', hmm'⟩
      rw [← hmm']
      obtain ⟨h0, hadd⟩ := mem_radical_iff'.mp hm'
      refine mem_radical_iff'.mpr ⟨h0, fun n => ?_⟩
      induction n using Submodule.Quotient.induction_on with
      | H n => simpa only [Submodule.mkQ_apply, ← Submodule.Quotient.mk_add, lift_mk] using hadd n
section QuotientByRadical
variable {N : Type*} [AddCommGroup N] [Module R N]
noncomputable def IsometryEquiv.restrComplementLiftRadical (Q : QuadraticMap R M P)
    (W : Submodule R M) (hW : IsCompl Q.radical W) :
    (Q.restrict W).IsometryEquiv (Q.lift Q.radical le_rfl) where
  toLinearEquiv := (Q.radical.quotientEquivOfIsCompl W hW).symm
  map_app' x := by
    change Q.lift Q.radical le_rfl ((Q.radical.quotientEquivOfIsCompl W hW).symm x) = _
    have hx : (Q.radical.quotientEquivOfIsCompl W hW).symm x =
        (Submodule.Quotient.mk (x : M) : M ⧸ Q.radical) :=
      LinearMap.congr_fun (Submodule.toLinearMap_symm_quotientEquivOfIsCompl hW) x
    rw [hx, QuadraticMap.lift_mk, QuadraticMap.restrict_apply]
noncomputable def IsometryEquiv.restrProdRadicalOfIsCompl (Q : QuadraticMap R M P)
    (W : Submodule R M) (hW : IsCompl Q.radical W) :
    ((Q.restrict W).prod (0 : QuadraticMap R Q.radical P)).IsometryEquiv Q where
  toLinearEquiv := W.prodEquivOfIsCompl Q.radical hW.symm
  map_app' x := by
    change Q (W.prodEquivOfIsCompl Q.radical hW.symm x) = _
    rw [Submodule.coe_prodEquivOfIsCompl', QuadraticMap.prod_apply,
      QuadraticMap.restrict_apply, add_comm,
      (QuadraticMap.mem_radical_iff'.mp x.2.property).2]
    simp
noncomputable def IsometryEquiv.prodRadicalLiftOfIsCompl (Q : QuadraticMap R M P)
    (W : Submodule R M) (hW : IsCompl Q.radical W) :
    ((0 : QuadraticMap R Q.radical P).prod (Q.lift Q.radical le_rfl)).IsometryEquiv Q :=
  ((QuadraticMap.IsometryEquiv.prodComm (0 : QuadraticMap R Q.radical P)
      (Q.lift Q.radical le_rfl)).trans
    ((IsometryEquiv.restrComplementLiftRadical Q W hW).symm.prod
      (QuadraticMap.IsometryEquiv.refl (0 : QuadraticMap R Q.radical P)))).trans
    (IsometryEquiv.restrProdRadicalOfIsCompl Q W hW)
end QuotientByRadical
section QuotientByRadical
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
noncomputable def IsometryEquiv.prodRadicalLift {P : Type*} [AddCommGroup P] [Module K P]
    (Q : QuadraticMap K V P) :
    ((0 : QuadraticMap K Q.radical P).prod (Q.lift Q.radical le_rfl)).IsometryEquiv Q :=
  IsometryEquiv.prodRadicalLiftOfIsCompl Q (Submodule.exists_isCompl Q.radical).choose
    (Submodule.exists_isCompl Q.radical).choose_spec
end QuotientByRadical
end QuadraticMap

section
open Finset QuadraticMap
namespace QuadraticForm
variable {K M : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup M] [Module K M] [FiniteDimensional K M]
lemma forall_nonneg_iff_sigNeg_eq_zero (Q : _root_.QuadraticForm K M) :
    (∀ x, 0 ≤ Q x) ↔ sigNeg Q = 0 := by
  constructor
  · intro hQ
    have h := sigPos_add_finrank_le_of_nonpos (Q := -Q) (V := ⊤) (fun x _ ↦ by
      simp only [neg_apply]
      exact neg_nonpos.mpr (hQ x))
    rw [sigPos_neg, finrank_top] at h
    omega
  · intro hsig x
    by_contra hlt
    have hQx : 0 < -Q x := neg_pos.mpr (not_le.mp hlt)
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [map_zero, neg_zero] at hQx
      exact lt_irrefl 0 hQx
    have hpos : ((-Q).restrict (Submodule.span K {x})).PosDef :=
      QuadraticMap.posDef_restr_span_singleton (Q := -Q) hQx
    have hrank : Module.finrank K (Submodule.span K {x}) = 1 := finrank_span_singleton hx0
    have hle := le_sigNeg_of_negDef (Q := Q) hpos
    rw [hrank, hsig] at hle
    omega
lemma forall_nonpos_iff_sigPos_eq_zero (Q : _root_.QuadraticForm K M) :
    (∀ x, Q x ≤ 0) ↔ sigPos Q = 0 := by
  simpa only [neg_apply, neg_nonneg, sigNeg_neg] using forall_nonneg_iff_sigNeg_eq_zero (-Q)
section Prod
variable {M' : Type*} [AddCommGroup M'] [Module K M'] [FiniteDimensional K M']
private lemma add_sigPos_le_sigPos_prod (Q : _root_.QuadraticForm K M)
    (Q' : _root_.QuadraticForm K M') :
    sigPos Q + sigPos Q' ≤ sigPos (Q.prod Q') := by
  obtain ⟨U, hUrank, hUpos⟩ := exists_finrank_eq_sigPos_and_posDef Q
  obtain ⟨W, hWrank, hWpos⟩ := exists_finrank_eq_sigPos_and_posDef Q'
  have hprod : ((Q.prod Q').restrict (U.prod W)).PosDef := by
    rintro ⟨⟨u, w⟩, hu, hw⟩ hp
    simpa only [QuadraticMap.restrict_apply, QuadraticMap.prod_apply] using
      (hUpos.prod hWpos) (⟨u, hu⟩, ⟨w, hw⟩)
        (by simpa only [ne_eq, Subtype.ext_iff, Prod.mk_eq_zero, Submodule.coe_zero] using hp)
  calc
    sigPos Q + sigPos Q' = Module.finrank K U + Module.finrank K W := by
      rw [hUrank, hWrank]
    _ = Module.finrank K (U × W) := Module.finrank_prod.symm
    _ = Module.finrank K (U.prod W) := LinearEquiv.finrank_eq (Submodule.prodEquiv U W).symm
    _ ≤ sigPos (Q.prod Q') := le_sigPos_of_posDef (Q := Q.prod Q') hprod
private lemma add_sigNeg_le_sigNeg_prod (Q : _root_.QuadraticForm K M)
    (Q' : _root_.QuadraticForm K M') :
    sigNeg Q + sigNeg Q' ≤ sigNeg (Q.prod Q') := by
  have hneg : (-Q).prod (-Q') = -(Q.prod Q') := by
    ext p
    simp only [QuadraticMap.prod_apply, neg_apply, neg_add]
  simpa only [← sigPos_neg, hneg] using add_sigPos_le_sigPos_prod (-Q) (-Q')
@[simp] lemma sigPos_prod (Q : _root_.QuadraticForm K M) (Q' : _root_.QuadraticForm K M') :
    sigPos (Q.prod Q') = sigPos Q + sigPos Q' := by
  have hpos := add_sigPos_le_sigPos_prod Q Q'
  have hneg := add_sigNeg_le_sigNeg_prod Q Q'
  have hsum := _root_.QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q.prod Q')
  have hsumQ := _root_.QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q)
  have hsumQ' := _root_.QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q')
  have hrad : Module.finrank K (Q.prod Q').radical =
      Module.finrank K Q.radical + Module.finrank K Q'.radical := by
    let _ : Invertible (2 : K) := invertibleOfNonzero (by norm_num)
    rw [QuadraticMap.radical_prod, ← LinearEquiv.finrank_eq
      (Submodule.prodEquiv Q.radical Q'.radical).symm,
      Module.finrank_prod]
  rw [hrad, Module.finrank_prod] at hsum
  omega
@[simp] lemma sigNeg_prod (Q : _root_.QuadraticForm K M) (Q' : _root_.QuadraticForm K M') :
    sigNeg (Q.prod Q') = sigNeg Q + sigNeg Q' := by
  have hneg : (-Q).prod (-Q') = -(Q.prod Q') := by
    ext p
    simp only [QuadraticMap.prod_apply, neg_apply, neg_add]
  rw [← sigPos_neg, ← hneg, sigPos_prod, sigPos_neg, sigPos_neg]
end Prod
end QuadraticForm
namespace QuadraticForm
variable {K M : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup M]
  [Module K M] [FiniteDimensional K M]
lemma sigPos_lift_radical (Q : _root_.QuadraticForm K M) :
    sigPos (Q.lift Q.radical le_rfl) = sigPos Q := by
  rw [QuadraticMap.Equivalent.sigPos_eq ⟨(IsometryEquiv.prodRadicalLift Q).symm⟩, sigPos_prod,
    (forall_nonpos_iff_sigPos_eq_zero (0 : _root_.QuadraticForm K Q.radical)).mp fun _ => le_rfl,
    zero_add]
lemma sigPos_lift (Q : _root_.QuadraticForm K M) (N : Subspace K M) (hN : N ≤ Q.radical) :
    sigPos (Q.lift N hN) = sigPos Q := by
  have hR := QuadraticMap.radical_lift Q hN
  have hlift : ∀ (R : Subspace K (M ⧸ N)) (hR : R = (Q.lift N hN).radical),
      sigPos ((Q.lift N hN).lift R hR.le) = sigPos (Q.lift N hN) := by
    rintro _ rfl
    exact sigPos_lift_radical _
  have hequiv : ((Q.lift N hN).lift (Q.radical.map N.mkQ) hR.ge).Equivalent
      (Q.lift Q.radical le_rfl) :=
    ⟨{ Submodule.quotientQuotientEquivQuotient N Q.radical hN with
      map_app' := fun x => by
        induction x using Submodule.Quotient.induction_on with
        | H x =>
          induction x using Submodule.Quotient.induction_on with
          | H x => rfl }⟩
  rw [← hlift _ hR.symm, hequiv.sigPos_eq, sigPos_lift_radical]
section Comp
variable {N : Type*} [AddCommGroup N] [Module K N]
lemma sigPos_comp_of_surj (Q : _root_.QuadraticForm K N) {f : M →ₗ[K] N}
    (hf : Function.Surjective f) : sigPos (Q.comp f) = sigPos Q := by
  have hker : LinearMap.ker f ≤ (Q.comp f).radical := fun v hv ↦ by
    rw [LinearMap.mem_ker] at hv
    simp [QuadraticMap.mem_radical_iff', hv]
  have hequiv : ((Q.comp f).lift (LinearMap.ker f) hker).Equivalent Q :=
    ⟨{ f.quotKerEquivOfSurjective hf with
      map_app' := fun x ↦ by
        induction x using Submodule.Quotient.induction_on with
        | H x => simp }⟩
  rw [← sigPos_lift _ _ hker, hequiv.sigPos_eq]
lemma sigNeg_comp_of_surj (Q : _root_.QuadraticForm K N) {f : M →ₗ[K] N}
    (hf : Function.Surjective f) : sigNeg (Q.comp f) = sigNeg Q := by
  have hneg : (-Q).comp f = -(Q.comp f) := by
    ext v
    simp
  rw [← sigPos_neg, ← sigPos_neg, ← hneg, sigPos_comp_of_surj _ hf]
end Comp
end QuadraticForm
end
