-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import Mathlib
public import ChiralBand.Law.OpenDuality
public import TauCeti.AlgebraicTopology.Singular.Additivity
public import TauCeti.LinearAlgebra.QuadraticForm.Signature

@[expose] public section

/-! The signature of a cover over an open set where it is trivial.

`thrice` : three orthogonal copies of a form have three times its signature.
`same` : when an open set sits in two closed oriented manifolds with the same
orientation, the two intersection forms agree on classes that come from it.
`triple` : if the preimage of an open set is three disjoint copies of it, the
signature carried by the preimage is three times the one carried below. -/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Chiral.Level

open Module QuadraticForm
open LinearMap (BilinForm)

variable {V W H : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  [AddCommGroup H] [Module ℚ H]

/-- Three orthogonal copies of one form. The space `H` may have any dimension. -/
theorem thrice [FiniteDimensional ℚ V] [FiniteDimensional ℚ W]
    (B : BilinForm ℚ V) (C : BilinForm ℚ W) {P : Submodule ℚ V} {Q : Submodule ℚ W}
    (f : H →ₗ[ℚ] V) (g : Fin 3 → H →ₗ[ℚ] W) (hf : LinearMap.range f = P)
    (hg : ⨆ r, LinearMap.range (g r) = Q)
    (same : ∀ r x y, C (g r x) (g r y) = B (f x) (f y))
    (apart : ∀ r s, r ≠ s → ∀ x y, C (g r x) (g s y) = 0) :
    sig C Q = 3 * sig B P := by
  subst hf hg
  -- Replace `H` by its finite dimensional image in all targets.
  let T : H →ₗ[ℚ] V × (Fin 3 → W) := f.prod (LinearMap.pi g)
  let R := LinearMap.range T
  have mem (r : Fin 3) (x : R) : x.1.2 r ∈ ⨆ r, LinearMap.range (g r) := by
    obtain ⟨_, y, rfl⟩ := x
    exact Submodule.mem_iSup_of_mem r ⟨y, rfl⟩
  let p : R →ₗ[ℚ] LinearMap.range f :=
    (LinearMap.fst ℚ V (Fin 3 → W) ∘ₗ R.subtype).codRestrict _ (by
      rintro ⟨_, y, rfl⟩
      exact ⟨y, rfl⟩)
  let c (r : Fin 3) : R →ₗ[ℚ] ↥(⨆ r, LinearMap.range (g r)) :=
    (LinearMap.proj r ∘ₗ LinearMap.snd ℚ V (Fin 3 → W) ∘ₗ R.subtype).codRestrict _ (mem r)
  let q : R × R × R →ₗ[ℚ] ↥(⨆ r, LinearMap.range (g r)) :=
    (c 0).coprod ((c 1).coprod (c 2))
  have hp : Function.Surjective p := by
    rintro ⟨_, y, rfl⟩
    exact ⟨⟨T y, y, rfl⟩, rfl⟩
  have hq : Function.Surjective q := by
    rintro ⟨x, hx⟩
    rw [Submodule.mem_iSup_iff_exists_finsupp] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    choose y hy using hu
    refine ⟨(⟨T (y 0), y 0, rfl⟩, ⟨T (y 1), y 1, rfl⟩, ⟨T (y 2), y 2, rfl⟩), Subtype.ext ?_⟩
    change g 0 (y 0) + (g 1 (y 1) + g 2 (y 2)) = u.sum fun _ x ↦ x
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three, hy, hy, hy, add_assoc]
  let D := (form B (LinearMap.range f)).comp p
  have key : (form C (⨆ r, LinearMap.range (g r))).comp q = D.prod (D.prod D) := by
    ext ⟨⟨_, x, rfl⟩, ⟨_, y, rfl⟩, ⟨_, z, rfl⟩⟩
    change C (g 0 x + (g 1 y + g 2 z)) (g 0 x + (g 1 y + g 2 z)) =
      B (f x) (f x) + (B (f y) (f y) + B (f z) (f z))
    simp only [map_add, LinearMap.add_apply, same, apart 0 1 (by decide), apart 0 2 (by decide),
      apart 1 0 (by decide), apart 1 2 (by decide), apart 2 0 (by decide),
      apart 2 1 (by decide)]
    ring
  have pos : sigPos (form C (⨆ r, LinearMap.range (g r))) =
      3 * sigPos (form B (LinearMap.range f)) := by
    rw [← sigPos_comp_of_surjective _ hq, key, sigPos_prod, sigPos_prod,
      sigPos_comp_of_surjective _ hp]
    ring
  have neg : sigNeg (form C (⨆ r, LinearMap.range (g r))) =
      3 * sigNeg (form B (LinearMap.range f)) := by
    rw [← sigNeg_comp_of_surjective _ hq, key, sigNeg_prod, sigNeg_prod,
      sigNeg_comp_of_surjective _ hp]
    ring
  rw [sig, sig, pos, neg]
  push_cast
  ring

end Chiral.Level

namespace Chiral.Carrier

open CategoryTheory Limits MonoidalCategory AlgebraicTopology Module TopologicalSpace Topology

variable {M N U E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [TopologicalSpace N] [T2Space N] [CompactSpace N] [TopologicalSpace U] [T2Space U]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E M] [ChartedSpace E N] [ChartedSpace E U]
  {n : ℕ} (o : TauCeti.HomologicalOrientation M E n) (w : TauCeti.HomologicalOrientation N E n)
  (hn : finrank ℝ E = n) (k : Type) [Field k]

attribute [local instance] MonoidalPreadditive.monoidalLinearInt in
/-- The dual of a class pushed from an open subset, pulled back to that subset,
is given by a formula on the subset alone. -/
theorem pull (L : ModuleCat.{0} ℤ) {i : C(U, M)} (hi : IsOpenEmbedding i) {p q : ℕ}
    (h : p + q = n) (K : Compacts (TopCat.of U))
    (β : (TopPair.ofSubset (K : Set (TopCat.of U))ᶜ).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L p)
    (a : (TopCat.of M).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L p)
    (ha : (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).map (TopCat.ofHom i)).hom
        (((o.comap hi).dualityMap hn L p q h).hom (TopCat.compactSupportCohomologyι p K β)) =
      ((TopCat.of M).singularCap ℤ (ρ_ _).inv (ρ_ L).hom p q n h a).hom
        (o.fundamentalClass hn)) :
    TopCat.singularCohomologyMap (TopCat.ofHom i) p a =
      (TopPair.ofSubset (K : Set (TopCat.of U))ᶜ).singularCohomologyπ _ ℤ L p β := by
  let x := (TopCat.singularCohomologyComplCompactsMapIso (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L
    (f := TopCat.ofHom i) hi K p).inv β
  have ext := ConcreteCategory.congr_hom
    (o.capFundamentalClassOn_comap_comp_singularHomologyMap hn L hi h K) β
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, o.capFundamentalClassOn_apply hn L,
    ← o.singularHomologyπ_fundamentalClass hn] at ext
  have dl := ConcreteCategory.congr_hom
    ((o.comap hi).compactSupportCohomologyι_dualityMap hn L p q h K) β
  replace ext := ext.symm.trans ((congrArg (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj
    L).map (TopCat.ofHom i)).hom dl.symm).trans ha)
  have rel := ConcreteCategory.congr_hom (TopPair.singularCap_singularCohomologyπ
    (TopPair.ofSubset (X := TopCat.of M)
      ((K.map (TopCat.ofHom i) (TopCat.ofHom i).hom.continuous : Compacts (TopCat.of M)) :
        Set (TopCat.of M))ᶜ) ℤ (ρ_ _).inv (ρ_ L).hom p q n h x) (o.fundamentalClass hn)
  have hx : (TopPair.ofSubset (X := TopCat.of M)
      ((K.map (TopCat.ofHom i) (TopCat.ofHom i).hom.continuous : Compacts (TopCat.of M)) :
        Set (TopCat.of M))ᶜ).singularCohomologyπ _ ℤ L p x = a := by
    apply (o.bijective_singularCapAddHom_fundamentalClass hn L p q h).1
    exact (TopCat.singularCapAddHom_apply ..).trans
      ((rel.trans ext).trans (TopCat.singularCapAddHom_apply ..).symm)
  rw [← hx, ← TopPair.singularCohomologyπ_singularCohomologyMap_ofSubsetMap (TopCat.ofHom i)
    (TopCat.mapsTo_compl_compacts_map hi.injective K)]
  have inv := (TopCat.singularCohomologyComplCompactsMapIso
    (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L (f := TopCat.ofHom i) hi K p).inv_hom_id_apply β
  rw [TopCat.singularCohomologyComplCompactsMapIso_hom] at inv
  exact congrArg _ inv

/-- The coefficients of integral chains used for `k`. -/
abbrev coeff : ModuleCat.{0} ℤ :=
  (ModuleCat.restrictScalars (Int.castRingHom k)).obj (𝟙_ (ModuleCat.{0} k))

attribute [local instance 1100] ModuleCat.instLinear in
/-- A duality relation over `k` comes from the same relation over the integers. -/
theorem down {p q : ℕ} (h : p + q = n) {X : TopCat.{0}} (f : X ⟶ TopCat.of M)
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (coeff k)).obj X)
    (a : Coh k (TopCat.of M) p)
    (ha : (push k f q).hom (X.restrictScalarsHomologyMap (Int.castRingHom k) (𝟙 _) q z) =
      dual o hn k h a) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (coeff k)).map f).hom z =
      ((TopCat.of M).singularCap ℤ (ρ_ _).inv (ρ_ (coeff k)).hom p q n h
        ((TopCat.of M).restrictScalarsCohomologyMap (Int.castRingHom k)
          (ModuleCat.uliftUnitToRestrictScalars _) p a)).hom (o.fundamentalClass hn) := by
  rw [dual, TopCat.singularCapLinearMap_apply, o.fundamentalClassOver_def] at ha
  have cap := ConcreteCategory.congr_hom
    ((TopCat.of M).restrictScalarsHomologyMap_comp_map_singularCap (Int.castRingHom k)
      (ModuleCat.uliftUnitToRestrictScalars _) p q n h a) (o.fundamentalClass hn)
  have nat := ConcreteCategory.congr_hom
    (TopCat.restrictScalarsHomologyMap_naturality (Int.castRingHom k) (𝟙 _) f q) z
  exact (ConcreteCategory.bijective_of_isIso ((TopCat.of M).restrictScalarsHomologyMap
    (Int.castRingHom k) (𝟙 _) q)).1 (nat.trans (Eq.trans ha cap))

attribute [local instance] MonoidalPreadditive.monoidalLinearInt in
/-- An open subset of two closed oriented manifolds, with one orientation. The
duals of a class pushed into both restrict to the same class on the subset. -/
theorem agree {i : C(U, M)} (hi : IsOpenEmbedding i) {j : C(U, N)} (hj : IsOpenEmbedding j)
    (or : w.comap hj = o.comap hi) {p q : ℕ} (h : p + q = n) (y : Hom k (TopCat.of U) q)
    (a : Coh k (TopCat.of M) p) (ha : (push k (TopCat.ofHom i) q).hom y = dual o hn k h a)
    (c : Coh k (TopCat.of N) p) (hc : (push k (TopCat.ofHom j) q).hom y = dual w hn k h c) :
    TopCat.singularCohomologyMap (TopCat.ofHom i) p a =
      TopCat.singularCohomologyMap (TopCat.ofHom j) p c := by
  have key (_ : Linear ℤ (ModuleCat.{0} ℤ)) [MonoidalLinear ℤ (ModuleCat.{0} ℤ)]
      (L : ModuleCat.{0} ℤ)
      (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).obj (TopCat.of U))
      (a : (TopCat.of M).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L p)
      (c : (TopCat.of N).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L p)
      (ha : (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).map (TopCat.ofHom i)).hom z =
        ((TopCat.of M).singularCap ℤ (ρ_ _).inv (ρ_ L).hom p q n h a).hom (o.fundamentalClass hn))
      (hc : (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).map (TopCat.ofHom j)).hom z =
        ((TopCat.of N).singularCap ℤ (ρ_ _).inv (ρ_ L).hom p q n h c).hom
          (w.fundamentalClass hn)) :
      TopCat.singularCohomologyMap (TopCat.ofHom i) p a =
        TopCat.singularCohomologyMap (TopCat.ofHom j) p c := by
    obtain rfl := Subsingleton.elim ‹Linear ℤ (ModuleCat.{0} ℤ)› Linear.preadditiveIntLinear
    obtain ⟨b, rfl⟩ := ((o.comap hi).bijective_dualityMap hn L p q h).2 z
    obtain ⟨K, -, β, rfl⟩ := TopCat.exists_compactSupportCohomologyι_eq b ⊥
    rw [pull o hn L hi h K β a ha, pull w hn L hj h K β c (by rw [or]; exact hc)]
  obtain ⟨z, rfl⟩ := (ConcreteCategory.bijective_of_isIso
    ((TopCat.of U).restrictScalarsHomologyMap (Int.castRingHom k) (𝟙 _) q)).2 y
  have eq := key ModuleCat.instLinear _ z _ _ (down o hn k h _ z a ha) (down w hn k h _ z c hc)
  have sa := ConcreteCategory.congr_hom (TopCat.restrictScalarsCohomologyMap_naturality
    (Int.castRingHom k) (ModuleCat.uliftUnitToRestrictScalars _) (TopCat.ofHom i) p) a
  have sc := ConcreteCategory.congr_hom (TopCat.restrictScalarsCohomologyMap_naturality
    (Int.castRingHom k) (ModuleCat.uliftUnitToRestrictScalars _) (TopCat.ofHom j) p) c
  exact (ConcreteCategory.bijective_of_isIso ((TopCat.of U).restrictScalarsCohomologyMap
    (Int.castRingHom k) (ModuleCat.uliftUnitToRestrictScalars _) p)).1
      (sa.trans (eq.trans sc.symm))

/-- The two intersection forms agree on classes that come from a common open
subset with one orientation. -/
theorem same {i : C(U, M)} (hi : IsOpenEmbedding i) {j : C(U, N)} (hj : IsOpenEmbedding j)
    (or : w.comap hj = o.comap hi) {p : ℕ} (h : p + p = n) (x y : Hom k (TopCat.of U) p)
    {a b : Coh k (TopCat.of M) p} (ha : (push k (TopCat.ofHom i) p).hom x = dual o hn k h a)
    (hb : (push k (TopCat.ofHom i) p).hom y = dual o hn k h b)
    {c d : Coh k (TopCat.of N) p} (hc : (push k (TopCat.ofHom j) p).hom x = dual w hn k h c)
    (hd : (push k (TopCat.ofHom j) p).hom y = dual w hn k h d) :
    (TopCat.of N).singularCupPairing k h (w.fundamentalClassOver hn k) c d =
      (TopCat.of M).singularCupPairing k h (o.fundamentalClassOver hn k) a b := by
  rw [TopCat.singularCupPairing_eq_singularKronecker_singularCapLinearMap,
    TopCat.singularCupPairing_eq_singularKronecker_singularCapLinearMap]
  refine (congrArg _ hc.symm).trans (Eq.trans ?_ (congrArg _ ha))
  have nm := ConcreteCategory.congr_hom
    (TopCat.singularKronecker_naturality (TopCat.ofHom i) k p b) x
  have nn := ConcreteCategory.congr_hom
    (TopCat.singularKronecker_naturality (TopCat.ofHom j) k p d) x
  refine nn.symm.trans (Eq.trans ?_ nm)
  rw [agree o w hn k hi hj or h y b hb d hd]

omit [T2Space U] [ChartedSpace E U] in
/-- Being carried by the image of an embedding, in terms of the embedding. -/
theorem carried_range {i : C(U, M)} (hi : IsEmbedding i) {p q : ℕ} (h : p + q = n) :
    carried o hn k h (Set.range i) =
      (LinearMap.range (push k (TopCat.ofHom i) q).hom).comap (dual o hn k h) := by
  let e := hi.toHomeomorph
  let f : TopCat.of U ⟶ TopCat.of (Set.range i) := TopCat.ofHom ⟨e, e.continuous⟩
  let g : TopCat.of (Set.range i) ⟶ TopCat.of U := TopCat.ofHom ⟨e.symm, e.symm.continuous⟩
  have hf : f ≫ incl (Set.range i) = TopCat.ofHom i := TopCat.ext fun _ ↦ rfl
  have hg : g ≫ TopCat.ofHom i = incl (Set.range i) := TopCat.ext fun x ↦
    congrArg Subtype.val (e.apply_symm_apply x)
  refine congrArg (Submodule.comap (dual o hn k h)) (le_antisymm ?_ ?_)
  · rintro _ ⟨y, rfl⟩
    refine ⟨push k g q y, ?_⟩
    rw [← hg, push, push, push, Functor.map_comp]
    rfl
  · rintro _ ⟨y, rfl⟩
    refine ⟨push k f q y, ?_⟩
    rw [← hf, push, push, push, Functor.map_comp]
    rfl

/-- Homology of a disjoint union of open sets is generated by the pieces. -/
theorem gen {X : TopCat.{0}} {ι : Type} [Finite ι] (s : ι → Opens X)
    (hs : Pairwise (Function.onFun Disjoint s)) (q : ℕ) :
    LinearMap.range (push k (incl (M := X) (⋃ r, (s r : Set X))) q).hom ≤
      ⨆ r, LinearMap.range (push k (incl (M := X) (s r : Set X)) q).hom := by
  rw [← Opens.coe_iSup]
  let S : Submodule k (Hom k X q) := ⨆ r, LinearMap.range (push k (incl (M := X) (s r : Set X)) q).hom
  let u : Hom k (TopCat.of (⨆ r, s r : Opens X)) q ⟶ ModuleCat.of k (Hom k X q ⧸ S) :=
    push k (incl (M := X) ((⨆ r, s r : Opens X) : Set X)) q ≫ ModuleCat.ofHom S.mkQ
  have hu : u = 0 := by
    refine (TauCeti.isColimitCofanSingularHomologyOpens s (ModuleCat.{0} k)
      (𝟙_ (ModuleCat.{0} k)) q hs).hom_ext fun ⟨r⟩ ↦ ?_
    let v : TopCat.of (s r) ⟶ TopCat.of (⨆ r, s r : Opens X) :=
      TopCat.ofHom ⟨Opens.inclusion (le_iSup s r), continuous_inclusion _⟩
    have hv : v ≫ incl (M := X) ((⨆ r, s r : Opens X) : Set X) = incl (M := X) (s r : Set X) :=
      TopCat.ext fun _ ↦ rfl
    have zero : push k v q ≫ u = 0 := by
      ext y
      refine (Submodule.Quotient.mk_eq_zero S).2 (Submodule.mem_iSup_of_mem r ⟨y, ?_⟩)
      rw [← hv, push, push, push, Functor.map_comp]
      rfl
    exact zero.trans comp_zero.symm
  rintro _ ⟨y, rfl⟩
  have := ConcreteCategory.congr_hom hu y
  exact (Submodule.Quotient.mk_eq_zero S).1 this

/-- Over an open set whose preimage is three disjoint copies of it, the
signature carried by the preimage is three times the signature below. -/
theorem triple {i : C(U, M)} (hi : IsOpenEmbedding i) {j : Fin 3 → C(U, N)}
    (hj : ∀ r, IsOpenEmbedding (j r)) (or : ∀ r, w.comap (hj r) = o.comap hi)
    (dis : ∀ r s, r ≠ s → Disjoint (Set.range (j r)) (Set.range (j s)))
    {p : ℕ} (h : p + p = n) :
    Chiral.Level.sig (inter w hn h) (carried w hn ℚ h (⋃ r, Set.range (j r))) =
      3 * Chiral.Level.sig (inter o hn h) (carried o hn ℚ h (Set.range i)) := by
  have := finite o hn ℚ h
  have := finite w hn ℚ h
  let e := LinearEquiv.ofBijective (dual o hn ℚ h)
    (o.bijective_singularCapLinearMap_fundamentalClassOver hn ℚ h)
  let d := LinearEquiv.ofBijective (dual w hn ℚ h)
    (w.bijective_singularCapLinearMap_fundamentalClassOver hn ℚ h)
  let f : Hom ℚ (TopCat.of U) p →ₗ[ℚ] Coh ℚ (TopCat.of M) p :=
    e.symm.toLinearMap ∘ₗ (push ℚ (TopCat.ofHom i) p).hom
  let g (r : Fin 3) : Hom ℚ (TopCat.of U) p →ₗ[ℚ] Coh ℚ (TopCat.of N) p :=
    d.symm.toLinearMap ∘ₗ (push ℚ (TopCat.ofHom (j r)) p).hom
  have ef (x) : (push ℚ (TopCat.ofHom i) p).hom x = dual o hn ℚ h (f x) :=
    (e.apply_symm_apply _).symm
  have dg (r x) : (push ℚ (TopCat.ofHom (j r)) p).hom x = dual w hn ℚ h (g r x) :=
    (d.apply_symm_apply _).symm
  have rf : LinearMap.range f = carried o hn ℚ h (Set.range i) := by
    rw [carried_range o hn ℚ hi.isEmbedding h]
    ext a
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, (ef x).trans (congrArg _ hx)⟩,
      fun ⟨x, hx⟩ ↦ ⟨x, e.injective ((ef x).symm.trans hx)⟩⟩
  have rg (r) : LinearMap.range (g r) = carried w hn ℚ h (Set.range (j r)) := by
    rw [carried_range w hn ℚ (hj r).isEmbedding h]
    ext a
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, (dg r x).trans (congrArg _ hx)⟩,
      fun ⟨x, hx⟩ ↦ ⟨x, d.injective ((dg r x).symm.trans hx)⟩⟩
  let s (r : Fin 3) : Opens (TopCat.of N) := ⟨Set.range (j r), (hj r).isOpen_range⟩
  have hs : Pairwise (Function.onFun Disjoint s) := fun a b ab ↦
    Opens.coe_disjoint.1 (dis a b ab)
  have ru : ⨆ r, LinearMap.range (g r) = carried w hn ℚ h (⋃ r, Set.range (j r)) := by
    apply le_antisymm
    · exact iSup_le fun r ↦ (rg r).trans_le (carried_mono w hn ℚ h (Set.subset_iUnion (fun r ↦ Set.range (j r)) r))
    · intro a ha
      have := gen ℚ s hs p ha
      have back : ⨆ r, LinearMap.range (push ℚ (incl (M := TopCat.of N) (s r : Set N)) p).hom ≤
          (⨆ r, LinearMap.range (g r)).map (dual w hn ℚ h) := by
        refine iSup_le fun r ↦ ?_
        rintro _ ⟨y, rfl⟩
        obtain ⟨b, hb⟩ := d.surjective ((push ℚ (incl (M := N) (Set.range (j r))) p).hom y)
        have : b ∈ carried w hn ℚ h (Set.range (j r)) := ⟨y, hb.symm⟩
        exact ⟨b, Submodule.mem_iSup_of_mem r ((rg r).symm ▸ this), hb⟩
      obtain ⟨b, hb, hab⟩ := back this
      exact (d.injective hab) ▸ hb
  refine Chiral.Level.thrice (inter o hn h) (inter w hn h) f g rf ru
    (fun r x y ↦ same o w hn ℚ hi (hj r) (or r) h x y (ef x) (ef y) (dg r x) (dg r y)) ?_
  intro r s rs x y
  exact apart w hn ℚ h (V := ⟨Set.range (j s), (hj s).isOpen_range⟩) (dis r s rs)
    ((rg r).le ⟨x, rfl⟩) ((rg s).le ⟨y, rfl⟩)

end Chiral.Carrier
