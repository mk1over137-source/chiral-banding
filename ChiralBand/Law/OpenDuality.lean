-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import Mathlib
public import ChiralBand.Law.NovikovCore
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Support
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Coefficients
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field

@[expose] public section

/-! Duality for classes carried by open sets, over a field.

`M` is a closed oriented topological manifold. A cohomology class is carried by
a subset when its Poincare dual comes from the homology of that subset.

`apart` : classes carried by a set and by a disjoint open set pair to zero.
`cover` : if two open sets cover `M`, a class orthogonal to everything carried
by the first is carried by the second.
`finite` : the middle cohomology is finite dimensional.
`levels` : the superlevel and sublevel sets of a continuous function satisfy the
hypotheses of `Chiral.Level.cut`, so the signature splits at some level. -/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology Module TopologicalSpace

namespace Chiral.Carrier

/-- Singular homology over `k`. -/
abbrev Hom (k : Type) [Field k] (X : TopCat.{0}) (q : ℕ) : ModuleCat.{0} k :=
  ((singularHomologyFunctor (ModuleCat.{0} k) q).obj (𝟙_ (ModuleCat.{0} k))).obj X

/-- The map induced on homology over `k`. -/
abbrev push (k : Type) [Field k] {X Y : TopCat.{0}} (f : X ⟶ Y) (q : ℕ) :
    Hom k X q ⟶ Hom k Y q :=
  ((singularHomologyFunctor (ModuleCat.{0} k) q).obj (𝟙_ (ModuleCat.{0} k))).map f

/-- Singular cohomology over `k`. -/
abbrev Coh (k : Type) [Field k] (X : TopCat.{0}) (p : ℕ) : ModuleCat.{0} k :=
  X.singularCohomology (𝟙_ (ModuleCat.{0} k)) k (𝟙_ (ModuleCat.{0} k)) p

/-- The inclusion of a subset. -/
abbrev incl {M : Type} [TopologicalSpace M] (U : Set M) : TopCat.of U ⟶ TopCat.of M :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩

variable {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  {n : ℕ} (o : TauCeti.HomologicalOrientation M E n) (hn : finrank ℝ E = n)
  (k : Type) [Field k]

/-- Capping with the fundamental class. -/
abbrev dual {p q : ℕ} (h : p + q = n) : Coh k (TopCat.of M) p →ₗ[k] Hom k (TopCat.of M) q :=
  (TopCat.of M).singularCapLinearMap k h (o.fundamentalClassOver hn k)

/-- Classes whose Poincare dual comes from the homology of `U`. -/
def carried {p q : ℕ} (h : p + q = n) (U : Set M) : Submodule k (Coh k (TopCat.of M) p) :=
  (LinearMap.range (push k (incl U) q).hom).comap (dual o hn k h)

theorem mem_carried {p q : ℕ} (h : p + q = n) (U : Set M) (a : Coh k (TopCat.of M) p) :
    a ∈ carried o hn k h U ↔ ∃ y, (push k (incl U) q).hom y = dual o hn k h a := Iff.rfl

theorem carried_mono {p q : ℕ} (h : p + q = n) {U V : Set M} (s : U ⊆ V) :
    carried o hn k h U ≤ carried o hn k h V := by
  rintro a ⟨y, hy⟩
  let j : TopCat.of U ⟶ TopCat.of V :=
    TopCat.ofHom ⟨Set.inclusion s, continuous_inclusion s⟩
  have hj : j ≫ incl V = incl U := TopCat.ext fun _ ↦ rfl
  refine ⟨push k j q y, ?_⟩
  rw [← hy, ← hj, push, push, push, Functor.map_comp]
  rfl

attribute [local instance] MonoidalPreadditive.monoidalLinearInt in
/-- A class carried by an open set restricts to zero away from it. -/
theorem vanish {p q : ℕ} (h : p + q = n) (V : Opens M) (a : Coh k (TopCat.of M) p)
    (ha : a ∈ carried o hn k h (V : Set M)) {Y : TopCat.{0}} (f : Y ⟶ TopCat.of M)
    (hf : Disjoint (Set.range f) (V : Set M)) :
    TopCat.singularCohomologyMap f p a = 0 := by
  -- The integral theorem, for whichever `ℤ`-linear structure is in use.
  have key (_ : Linear ℤ (ModuleCat.{0} ℤ)) [MonoidalLinear ℤ (ModuleCat.{0} ℤ)]
      (L : ModuleCat.{0} ℤ)
      (b : (TopCat.of M).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L p)
      (hb : ((TopCat.of M).singularCap ℤ (ρ_ _).inv (ρ_ L).hom p q n h b).hom
        (o.fundamentalClass hn) ∈ Set.range
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).map (incl (V : Set M))).hom) :
      TopCat.singularCohomologyMap f p b = 0 := by
    obtain rfl := Subsingleton.elim ‹Linear ℤ (ModuleCat.{0} ℤ)› Linear.preadditiveIntLinear
    exact o.singularCohomologyMap_eq_zero_of_singularCapAddHom_mem_range hn L h V b
      (Set.mem_of_eq_of_mem (TopCat.singularCapAddHom_apply ..) hb) f hf
  obtain ⟨y, hy⟩ := ha
  rw [dual, TopCat.singularCapLinearMap_apply, o.fundamentalClassOver_def] at hy
  let c := Int.castRingHom k
  let u := ModuleCat.uliftUnitToRestrictScalars c
  -- The comparison on homology is bijective.
  have bij (X : TopCat.{0}) : Function.Bijective fun x ↦
      @id (Hom k X q) (X.restrictScalarsHomologyMap c (𝟙 _) q x) :=
    ConcreteCategory.bijective_of_isIso (X.restrictScalarsHomologyMap c (𝟙 _) q)
  have inj (X : TopCat.{0}) : Function.Injective fun x : Coh k X p ↦
      X.restrictScalarsCohomologyMap c u p x :=
    (ConcreteCategory.bijective_of_isIso (X.restrictScalarsCohomologyMap c u p)).1
  obtain ⟨z, hz⟩ := (bij (TopCat.of (V : Set M))).2 y
  have cap := ConcreteCategory.congr_hom
    ((TopCat.of M).restrictScalarsHomologyMap_comp_map_singularCap c u p q n h a)
    (o.fundamentalClass hn)
  have nat := ConcreteCategory.congr_hom
    (TopCat.restrictScalarsHomologyMap_naturality c (𝟙 _) (incl (V : Set M)) q) z
  have zero := key ModuleCat.instLinear _ ((TopCat.of M).restrictScalarsCohomologyMap c u p a)
    ⟨z, (bij (TopCat.of M)).1 <| nat.trans <|
      (congrArg (push k (incl (V : Set M)) q).hom hz).trans <| hy.trans cap⟩
  have sq := ConcreteCategory.congr_hom
    (TopCat.restrictScalarsCohomologyMap_naturality c u f p) a
  apply inj Y
  exact (sq.trans zero).trans (map_zero _).symm

/-- Classes carried by a set and by a disjoint open set pair to zero. -/
theorem apart {p q : ℕ} (h : p + q = n) {U : Set M} {V : Opens M} (hUV : Disjoint U V)
    {a : Coh k (TopCat.of M) p} (ha : a ∈ carried o hn k h U)
    {b : Coh k (TopCat.of M) q}
    (hb : b ∈ carried o hn k ((add_comm q p).trans h) (V : Set M)) :
    (TopCat.of M).singularCupPairing k h (o.fundamentalClassOver hn k) a b = 0 := by
  obtain ⟨y, hy⟩ := ha
  rw [TopCat.singularCupPairing_eq_singularKronecker_singularCapLinearMap]
  change ((TopCat.of M).singularKronecker k q b).hom (dual o hn k h a) = 0
  rw [← hy]
  have nat := TopCat.singularKronecker_naturality (incl U) k q b
  rw [vanish o hn k _ V b hb (incl U) (by simpa using hUV), map_zero] at nat
  exact (ConcreteCategory.congr_hom nat.symm y).trans (by simp)

/-- If two open sets cover `M`, a class orthogonal to all classes carried by
the first is carried by the second. -/
theorem cover {p q : ℕ} (h : p + q = n) {U V : Set M} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ) (a : Coh k (TopCat.of M) p)
    (ha : ∀ b ∈ carried o hn k ((add_comm q p).trans h) V,
      (TopCat.of M).singularCupPairing k ((add_comm q p).trans h)
        (o.fundamentalClassOver hn k) b a = 0) :
    a ∈ carried o hn k h U := by
  -- The restriction to `V` kills homology, so it is zero.
  have res : TopCat.singularCohomologyMap (incl V) p a = 0 := by
    have : Module.Injective k (𝟙_ (ModuleCat.{0} k) : ModuleCat.{0} k) :=
      Module.injective_of_isSemisimpleRing k _
    have : Injective (𝟙_ (ModuleCat.{0} k)) := Module.injective_object_of_injective_module k _
    apply ((TopCat.of V).singularKronecker_bijective (R := 𝟙_ (ModuleCat.{0} k))
      (M := 𝟙_ (ModuleCat.{0} k)) k p).1
    rw [map_zero, TopCat.singularKronecker_naturality]
    ext y
    obtain ⟨b, hb⟩ := (o.bijective_singularCapLinearMap_fundamentalClassOver hn k
      ((add_comm q p).trans h)).2 ((push k (incl V) p).hom y)
    have := ha b ⟨y, hb.symm⟩
    rw [TopCat.singularCupPairing_eq_singularKronecker_singularCapLinearMap, hb] at this
    simpa using this
  -- So the class comes from a relative class of the pair.
  let P : TopPair.{0} := TopPair.ofSubset (X := TopCat.of M) V
  obtain ⟨g, hg⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (P.singularCohomology_exact_space (𝟙_ (ModuleCat.{0} k)) k (𝟙_ (ModuleCat.{0} k)) p) a res
  -- Excision moves the fundamental class of the pair into `U`.
  have iso := TopPair.isIso_singularHomologyMap_excisionMap (X := TopCat.of M)
    (𝟙_ (ModuleCat.{0} k)) U V (by rw [hU.interior_eq, hV.interior_eq, hUV]) n
  obtain ⟨z, hz⟩ := (ConcreteCategory.bijective_of_isIso (TopPair.singularHomologyMap
    (TopPair.excisionMap (X := TopCat.of M) U V) (𝟙_ (ModuleCat.{0} k)) n)).2
      (P.singularHomologyπ (𝟙_ (ModuleCat.{0} k)) n (o.fundamentalClassOver hn k))
  let l := (λ_ (𝟙_ (ModuleCat.{0} k))).inv
  let m := (λ_ (𝟙_ (ModuleCat.{0} k))).hom
  have one := ConcreteCategory.congr_hom
    (TopPair.singularCap_singularCohomologyπ P k l m p q n h g) (o.fundamentalClassOver hn k)
  have two := ConcreteCategory.congr_hom
    (TopPair.singularCap_naturality (TopPair.excisionMap (X := TopCat.of M) U V) k l m p q n h g) z
  refine ⟨((TopPair.interPair (X := TopCat.of M) U V).singularCap k l m p q n h
    (TopPair.singularCohomologyMap (TopPair.excisionMap (X := TopCat.of M) U V) p g)).hom z, ?_⟩
  rw [← hg, dual, TopCat.singularCapLinearMap_apply]
  refine two.trans ?_
  refine Eq.trans ?_ one.symm
  exact congrArg (P.singularCap k l m p q n h g).hom hz

include o hn in
/-- The cohomology of a closed oriented manifold over a field is finite
dimensional in the middle degree. Duality makes it isomorphic to its own dual,
and an infinite dimensional space is smaller than its dual. -/
theorem finite {p : ℕ} (h : p + p = n) : FiniteDimensional k (Coh k (TopCat.of M) p) := by
  let e := LinearEquiv.ofBijective (dual o hn k h)
    (o.bijective_singularCapLinearMap_fundamentalClassOver hn k h)
  let d := (TopCat.of M).singularCohomologyDualEquiv (k := k) p
  let t : Coh k (TopCat.of M) p ≃ₗ[k] Dual k (Coh k (TopCat.of M) p) := d.trans e.dualMap
  by_contra hf
  have hr : Cardinal.aleph0 ≤ Module.rank k (Coh k (TopCat.of M) p) := by
    rw [← not_lt, Module.rank_lt_aleph0_iff]
    exact hf
  exact absurd t.rank_eq (rank_lt_rank_dual hr).ne

section Rational

/-- The intersection form on rational middle cohomology. -/
abbrev inter {p : ℕ} (h : p + p = n) : LinearMap.BilinForm ℚ (Coh ℚ (TopCat.of M) p) :=
  (TopCat.of M).singularCupPairing ℚ h (o.fundamentalClassOver hn ℚ)

theorem inter_symm {p : ℕ} (h : p + p = n) (he : Even p) : (inter o hn h).IsSymm :=
  ⟨fun x y ↦ ((TopCat.of M).isSymm_singularCupPairing ℚ he h
    (o.fundamentalClassOver hn ℚ)).eq x y⟩

theorem inter_nondegenerate {p : ℕ} (h : p + p = n) : (inter o hn h).Nondegenerate :=
  o.nondegenerate_singularCupPairing_fundamentalClassOver hn h

theorem sides {X : Type} (f : X → ℝ) (t : ℝ) : Disjoint {x | t < f x} {x | f x < t} :=
  Set.disjoint_left.2 fun _ a b ↦ lt_asymm (show t < _ from a) b

/-- The two facts about open sets needed for additivity of the signature. -/
def levels {p : ℕ} (h : p + p = n) (f : M → ℝ) (hf : Continuous f) :
    Chiral.Level.Levels (inter o hn h) where
  above t := carried o hn ℚ h {x | t < f x}
  below t := carried o hn ℚ h {x | f x < t}
  mono _ _ st := carried_mono o hn ℚ h fun _ hx ↦ lt_of_le_of_lt st hx
  apart t _ hx _ hy :=
    apart o hn ℚ h (V := ⟨{x | f x < t}, isOpen_lt hf continuous_const⟩) (sides f t) hx hy
  cover _ _ st a ha :=
    cover o hn ℚ h (isOpen_lt continuous_const hf) (isOpen_lt hf continuous_const)
      (Set.eq_univ_of_forall fun x ↦ (lt_or_ge _ (f x)).imp id fun hx ↦ lt_of_le_of_lt hx st)
      a ha

end Rational

section Split

variable {N F : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
  {m : ℕ} (w : TauCeti.HomologicalOrientation N F m) (hm : finrank ℝ F = m)

/-- Additivity of the signature without transversality. For continuous real
functions on two closed oriented topological manifolds of dimension `4 r`, for
instance a function and its pullback to a finite cover, every interval contains
one level at which both signatures split. -/
theorem additive {p r : ℕ} (hp : p + p = n) (hr : r + r = m) (ep : Even p) (er : Even r)
    (f : M → ℝ) (hf : Continuous f) (g : N → ℝ) (hg : Continuous g)
    {a b : ℝ} (hab : a < b) :
    ∃ t, a < t ∧ t < b ∧
      Chiral.Level.total (inter o hn hp) =
        Chiral.Level.sig (inter o hn hp) (carried o hn ℚ hp {x | t < f x}) +
        Chiral.Level.sig (inter o hn hp) (carried o hn ℚ hp {x | f x < t}) ∧
      Chiral.Level.total (inter w hm hr) =
        Chiral.Level.sig (inter w hm hr) (carried w hm ℚ hr {x | t < g x}) +
        Chiral.Level.sig (inter w hm hr) (carried w hm ℚ hr {x | g x < t}) := by
  have := finite o hn ℚ hp
  have := finite w hm ℚ hr
  exact Chiral.Level.cut (inter_symm o hn hp ep) (inter_nondegenerate o hn hp)
    (levels o hn hp f hf) (inter_symm w hm hr er) (inter_nondegenerate w hm hr)
    (levels w hm hr g hg) hab

end Split

end Chiral.Carrier
