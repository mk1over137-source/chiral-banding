-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import Mathlib
public import ChiralBand.Law.CircleLaw
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Local
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.LocalHomeomorph

@[expose] public section

/-! Orientations of covers, of glued spaces, and with the sign reversed.

`single` : an open set with one orientation in two closed manifolds carries the
same signature in both.
`carried_neg`, `flip` : reversing the orientation keeps the classes carried by a
subset and changes the sign of the signature carried by it.
`raise` : an orientation lifts along a local homeomorphism.
`joint` : orientations of two open pieces that agree on the overlap glue. -/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Chiral.Level

open Module QuadraticForm
open LinearMap (BilinForm)

variable {V W H : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  [AddCommGroup H] [Module ℚ H]

/-- Two images of one space with the same form have the same signature. -/
theorem twin [FiniteDimensional ℚ V] [FiniteDimensional ℚ W]
    (B : BilinForm ℚ V) (C : BilinForm ℚ W) (f : H →ₗ[ℚ] V) (g : H →ₗ[ℚ] W)
    (same : ∀ x y, C (g x) (g y) = B (f x) (f y)) :
    sig C (LinearMap.range g) = sig B (LinearMap.range f) := by
  let R := LinearMap.range (f.prod g)
  let p : R →ₗ[ℚ] LinearMap.range f :=
    (LinearMap.fst ℚ V W ∘ₗ R.subtype).codRestrict _ (by
      rintro ⟨_, y, rfl⟩
      exact ⟨y, rfl⟩)
  let q : R →ₗ[ℚ] LinearMap.range g :=
    (LinearMap.snd ℚ V W ∘ₗ R.subtype).codRestrict _ (by
      rintro ⟨_, y, rfl⟩
      exact ⟨y, rfl⟩)
  have hp : Function.Surjective p := by
    rintro ⟨_, y, rfl⟩
    exact ⟨⟨_, y, rfl⟩, rfl⟩
  have hq : Function.Surjective q := by
    rintro ⟨_, y, rfl⟩
    exact ⟨⟨_, y, rfl⟩, rfl⟩
  have key : (form C (LinearMap.range g)).comp q = (form B (LinearMap.range f)).comp p := by
    ext ⟨_, x, rfl⟩
    exact same x x
  rw [sig, sig, ← sigPos_comp_of_surjective _ hq, ← sigNeg_comp_of_surjective _ hq, key,
    sigPos_comp_of_surjective _ hp, sigNeg_comp_of_surjective _ hp]

theorem sig_neg (B : BilinForm ℚ V) (S : Submodule ℚ V) : sig (-B) S = -sig B S := by
  have : form (-B) S = -form B S := by
    ext x
    rfl
  rw [sig, sig, this, sigPos_neg, sigNeg_neg]
  ring

end Chiral.Level

namespace Chiral.Carrier

open CategoryTheory Module TopologicalSpace Topology

section Closed

variable {M N U E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [TopologicalSpace N] [T2Space N] [CompactSpace N] [TopologicalSpace U] [T2Space U]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E M] [ChartedSpace E N] [ChartedSpace E U]
  {n : ℕ} (o : TauCeti.HomologicalOrientation M E n) (w : TauCeti.HomologicalOrientation N E n)
  (hn : finrank ℝ E = n) (k : Type) [Field k]

theorem dual_neg {p q : ℕ} (h : p + q = n) : dual (-o) hn k h = -dual o hn k h := by
  ext a
  rw [dual, o.fundamentalClassOver_neg, LinearMap.neg_apply, dual,
    TopCat.singularCapLinearMap_apply, TopCat.singularCapLinearMap_apply]
  exact map_neg (ModuleCat.Hom.hom _) _

theorem carried_neg {p q : ℕ} (h : p + q = n) (S : Set M) :
    carried (-o) hn k h S = carried o hn k h S := by
  ext a
  rw [mem_carried, mem_carried, dual_neg]
  constructor <;> rintro ⟨y, hy⟩ <;> exact ⟨-y, by rw [map_neg, hy]; simp⟩

theorem inter_neg {p : ℕ} (h : p + p = n) : inter (-o) hn h = -inter o hn h := by
  ext a b
  have e := LinearMap.congr_fun (dual_neg o hn ℚ h) a
  rw [inter, TopCat.singularCupPairing_eq_singularKronecker_singularCapLinearMap,
    LinearMap.neg_apply, LinearMap.neg_apply, inter,
    TopCat.singularCupPairing_eq_singularKronecker_singularCapLinearMap]
  exact (congrArg _ e).trans (map_neg _ _)

/-- Reversing the orientation changes the sign of a carried signature. -/
theorem flip {p : ℕ} (h : p + p = n) (S : Set M) :
    Chiral.Level.sig (inter (-o) hn h) (carried (-o) hn ℚ h S) =
      -Chiral.Level.sig (inter o hn h) (carried o hn ℚ h S) := by
  rw [carried_neg, inter_neg, Chiral.Level.sig_neg]

/-- An open set that sits in two closed manifolds with one orientation carries
the same signature in both. -/
theorem single {i : C(U, M)} (hi : IsOpenEmbedding i) {j : C(U, N)} (hj : IsOpenEmbedding j)
    (or : w.comap hj = o.comap hi) {p : ℕ} (h : p + p = n) :
    Chiral.Level.sig (inter w hn h) (carried w hn ℚ h (Set.range j)) =
      Chiral.Level.sig (inter o hn h) (carried o hn ℚ h (Set.range i)) := by
  have := finite o hn ℚ h
  have := finite w hn ℚ h
  let e := LinearEquiv.ofBijective (dual o hn ℚ h)
    (o.bijective_singularCapLinearMap_fundamentalClassOver hn ℚ h)
  let d := LinearEquiv.ofBijective (dual w hn ℚ h)
    (w.bijective_singularCapLinearMap_fundamentalClassOver hn ℚ h)
  let f : Hom ℚ (TopCat.of U) p →ₗ[ℚ] Coh ℚ (TopCat.of M) p :=
    e.symm.toLinearMap ∘ₗ (push ℚ (TopCat.ofHom i) p).hom
  let g : Hom ℚ (TopCat.of U) p →ₗ[ℚ] Coh ℚ (TopCat.of N) p :=
    d.symm.toLinearMap ∘ₗ (push ℚ (TopCat.ofHom j) p).hom
  have ef (x) : (push ℚ (TopCat.ofHom i) p).hom x = dual o hn ℚ h (f x) :=
    (e.apply_symm_apply _).symm
  have dg (x) : (push ℚ (TopCat.ofHom j) p).hom x = dual w hn ℚ h (g x) :=
    (d.apply_symm_apply _).symm
  have rf : LinearMap.range f = carried o hn ℚ h (Set.range i) := by
    rw [carried_range o hn ℚ hi.isEmbedding h]
    ext a
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, (ef x).trans (congrArg _ hx)⟩,
      fun ⟨x, hx⟩ ↦ ⟨x, e.injective ((ef x).symm.trans hx)⟩⟩
  have rg : LinearMap.range g = carried w hn ℚ h (Set.range j) := by
    rw [carried_range w hn ℚ hj.isEmbedding h]
    ext a
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, (dg x).trans (congrArg _ hx)⟩,
      fun ⟨x, hx⟩ ↦ ⟨x, d.injective ((dg x).symm.trans hx)⟩⟩
  rw [← rf, ← rg]
  exact Chiral.Level.twin _ _ f g fun x y ↦
    same o w hn ℚ hi hj or h x y (ef x) (ef y) (dg x) (dg y)

end Closed

section Pieces

variable {M N W X Y K E : Type} [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
  [TopologicalSpace W] [T2Space W] [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
  [T2Space Y] [TopologicalSpace K] [T2Space K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E M] [ChartedSpace E N] [ChartedSpace E W] [ChartedSpace E X] [ChartedSpace E Y]
  [ChartedSpace E K] {n : ℕ}

/-- An orientation pulled back along a local homeomorphism. -/
def raise {π : M → N} (hπ : IsLocalHomeomorph π) (o : TauCeti.HomologicalOrientation N E n) :
    TauCeti.HomologicalOrientation M E n where
  toFun x := (hπ.localOrientationEquiv x n).symm (o (π x))
  localOrientationTransport_toFun' {x y} f := by
    apply (hπ.localOrientationEquiv y.as n).injective
    refine (hπ.localOrientationEquiv_localOrientationTransport f _).trans ?_
    rw [Equiv.apply_symm_apply]
    exact (o.localOrientationTransport_apply
      ((FundamentalGroupoid.map ⟨π, hπ.continuous⟩).map f)).trans
        (Equiv.apply_symm_apply _ _).symm

theorem raise_comap {π : M → N} (hπ : IsLocalHomeomorph π)
    (o : TauCeti.HomologicalOrientation N E n) {j : W → M} (hj : IsOpenEmbedding j)
    (hc : IsOpenEmbedding (π ∘ j)) : (raise hπ o).comap hj = o.comap hc := by
  ext x : 1
  apply (hc.localOrientationEquiv x n).injective
  rw [TauCeti.HomologicalOrientation.localOrientationEquiv_comap_apply,
    ← hπ.localOrientationEquiv_trans hj hc]
  refine (congrArg (hπ.localOrientationEquiv (j x) n)
    (TauCeti.HomologicalOrientation.localOrientationEquiv_comap_apply _ hj x)).trans ?_
  exact Equiv.apply_symm_apply _ _

/-- Along paths inside an open piece, transport preserves an orientation of the piece. -/
theorem along {j : X → K} (hj : IsOpenEmbedding j) (u : TauCeti.HomologicalOrientation X E n)
    (z : ∀ k : K, TauCeti.LocalOrientation K k n)
    (hz : ∀ x, z (j x) = hj.localOrientationEquiv x n (u x))
    {a b : K} (γ : Path a b) (hγ : ∀ t, γ t ∈ Set.range j) :
    TauCeti.localOrientationTransport K E n
      (Path.Homotopic.Quotient.mk γ : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b)
      (z a) = z b := by
  obtain ⟨x, rfl⟩ : a ∈ Set.range j := by simpa using hγ 0
  obtain ⟨y, rfl⟩ : b ∈ Set.range j := by simpa using hγ 1
  let e := hj.isEmbedding.toHomeomorph
  let δ : Path x y :=
    { toFun t := e.symm ⟨γ t, hγ t⟩
      continuous_toFun := e.symm.continuous.comp (γ.continuous.subtype_mk _)
      source' := by
        rw [Homeomorph.symm_apply_eq]
        exact Subtype.ext γ.source
      target' := by
        rw [Homeomorph.symm_apply_eq]
        exact Subtype.ext γ.target }
  have hδ : δ.map hj.continuous = γ := by
    ext t
    exact congrArg Subtype.val (e.apply_symm_apply ⟨γ t, hγ t⟩)
  let f : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y := Path.Homotopic.Quotient.mk δ
  have key := hj.isLocalHomeomorph.localOrientationEquiv_localOrientationTransport (E := E) f (u x)
  rw [hz, hz, ← hj.isLocalHomeomorph.localOrientationEquiv_eq_isOpenEmbedding_localOrientationEquiv hj,
    ← hj.isLocalHomeomorph.localOrientationEquiv_eq_isOpenEmbedding_localOrientationEquiv hj]
  rw [← hδ]
  exact key.symm.trans (congrArg _ (u.localOrientationTransport_apply f))

/-- Orientations of two open pieces that agree on the overlap come from one
orientation of the whole space. -/
theorem joint {i : X → K} (hi : IsOpenEmbedding i) {j : Y → K} (hj : IsOpenEmbedding j)
    (all : ∀ k, (∃ a, i a = k) ∨ ∃ b, j b = k)
    (u : TauCeti.HomologicalOrientation X E n) (v : TauCeti.HomologicalOrientation Y E n)
    (agree : ∀ a b (h : i a = j b),
      h ▸ hi.localOrientationEquiv a n (u a) = hj.localOrientationEquiv b n (v b)) :
    ∃ o : TauCeti.HomologicalOrientation K E n, o.comap hi = u ∧ o.comap hj = v := by
  have ex (k : K) : ∃ z : TauCeti.LocalOrientation K k n,
      (∀ a (h : i a = k), h ▸ hi.localOrientationEquiv a n (u a) = z) ∧
      ∀ b (h : j b = k), h ▸ hj.localOrientationEquiv b n (v b) = z := by
    obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := all k
    · refine ⟨hi.localOrientationEquiv a n (u a), fun c h ↦ ?_, fun b h ↦ ?_⟩
      · obtain rfl := hi.injective h
        rfl
      · have := agree a b h.symm
        rw [← this]
        grind
    · refine ⟨hj.localOrientationEquiv b n (v b), fun a h ↦ agree a b h, fun c h ↦ ?_⟩
      obtain rfl := hj.injective h
      rfl
  choose z hz using ex
  have zi (a) : z (i a) = hi.localOrientationEquiv a n (u a) := ((hz _).1 a rfl).symm
  have zj (b) : z (j b) = hj.localOrientationEquiv b n (v b) := ((hz _).2 b rfl).symm
  refine ⟨TauCeti.HomologicalOrientation.ofLocal z fun k ↦ ?_, ?_, ?_⟩
  · obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := all k
    · exact ⟨Set.range i, hi.isOpen_range.mem_nhds ⟨a, rfl⟩, fun γ hγ ↦ along hi u z zi γ hγ⟩
    · exact ⟨Set.range j, hj.isOpen_range.mem_nhds ⟨b, rfl⟩, fun γ hγ ↦ along hj v z zj γ hγ⟩
  · ext a : 1
    apply (hi.localOrientationEquiv a n).injective
    rw [TauCeti.HomologicalOrientation.localOrientationEquiv_comap_apply,
      TauCeti.HomologicalOrientation.ofLocal_apply, zi]
  · ext b : 1
    apply (hj.localOrientationEquiv b n).injective
    rw [TauCeti.HomologicalOrientation.localOrientationEquiv_comap_apply,
      TauCeti.HomologicalOrientation.ofLocal_apply, zj]

omit [ChartedSpace E K] in
/-- The overlap condition of `joint`, tested on a common open piece. -/
theorem overlap {i : X → K} (hi : IsOpenEmbedding i) {j : Y → K} (hj : IsOpenEmbedding j)
    (u : TauCeti.HomologicalOrientation X E n) (v : TauCeti.HomologicalOrientation Y E n)
    {f : W → X} (hf : IsOpenEmbedding f) {g : W → Y} (hg : IsOpenEmbedding g)
    (fg : i ∘ f = j ∘ g) (or : u.comap hf = v.comap hg) (x : W) (h : i (f x) = j (g x)) :
    h ▸ hi.localOrientationEquiv (f x) n (u (f x)) = hj.localOrientationEquiv (g x) n (v (g x)) := by
  have hc : IsOpenEmbedding (i ∘ f) := hi.comp hf
  have hd : IsOpenEmbedding (j ∘ g) := hj.comp hg
  have a : hi.localOrientationEquiv (f x) n (u (f x)) =
      hc.localOrientationEquiv x n (u.comap hf x) := by
    rw [← IsOpenEmbedding.localOrientationEquiv_trans hf hi]
    exact (congrArg (hi.localOrientationEquiv (f x) n)
      (TauCeti.HomologicalOrientation.localOrientationEquiv_comap_apply _ hf x)).symm
  have b : hj.localOrientationEquiv (g x) n (v (g x)) =
      hd.localOrientationEquiv x n (u.comap hf x) := by
    rw [← IsOpenEmbedding.localOrientationEquiv_trans hg hj, or]
    exact (congrArg (hj.localOrientationEquiv (g x) n)
      (TauCeti.HomologicalOrientation.localOrientationEquiv_comap_apply _ hg x)).symm
  rw [a, b]
  have gen (φ ψ : W → K) (hφ : IsOpenEmbedding φ) (hψ : IsOpenEmbedding ψ) (e : φ = ψ)
      (h : φ x = ψ x) (z : TauCeti.LocalOrientation W x n) :
      h ▸ hφ.localOrientationEquiv x n z = hψ.localOrientationEquiv x n z := by
    subst e
    rfl
  exact gen _ _ hc hd fg h _

end Pieces

end Chiral.Carrier
