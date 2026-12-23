-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import Mathlib

@[expose] public section

/-! Linear algebra behind the signature law for the capped trace.

`split` : if the orthogonal of `N` is `P` for a nondegenerate symmetric form,
the signature is the sum of the signatures of `P` and `N`. Both restrictions
may be degenerate.

`generic` : two decreasing families of subspaces of finite-dimensional spaces
repeat simultaneously in every interval.

`cut` : the two facts that duality on open sets gives at the levels of a
function already imply additivity at some level of every interval, for a base
and a cover at the same time.

`circle` : the arithmetic of the gluing argument for a cover pulled back from
the circle. Nothing here mentions a manifold. -/

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Chiral.Level
open Module QuadraticForm
open LinearMap (BilinForm)

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- The quadratic form of `B` on a subspace. -/
def form (B : BilinForm ℚ V) (S : Submodule ℚ V) : QuadraticForm ℚ S :=
  (LinearMap.BilinMap.toQuadraticMap B).restrict S

/-- Positive index minus negative index of the restriction to a subspace. -/
def sig (B : BilinForm ℚ V) (S : Submodule ℚ V) : ℤ :=
  (sigPos (form B S) : ℤ) - sigNeg (form B S)

@[simp] theorem form_apply (B : BilinForm ℚ V) (S : Submodule ℚ V) (x : S) :
    form B S x = B x x := rfl

theorem swap {B : BilinForm ℚ V} (hs : B.IsSymm) (x y : V) : B x y = B y x := hs.eq x y

/-- The signature of the whole form, as in `Chiral.Links.signature`. -/
def total (B : BilinForm ℚ V) : ℤ :=
  (sigPos (LinearMap.BilinMap.toQuadraticMap B) : ℤ) -
    sigNeg (LinearMap.BilinMap.toQuadraticMap B)

/-- A subspace on which `Q` is positive semidefinite bounds the negative index. -/
theorem neg_bound [FiniteDimensional ℚ V] (Q : QuadraticForm ℚ V) (S : Submodule ℚ V)
    (h : ∀ x ∈ S, 0 ≤ Q x) : sigNeg Q + finrank ℚ S ≤ finrank ℚ V := by
  obtain ⟨T, hT, hn⟩ := exists_finrank_eq_sigNeg_and_negDef Q
  have hd : T ⊓ S = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro x ⟨hx, hs⟩
    by_contra h0
    have a : 0 < -Q x := hn ⟨x, hx⟩ (by simpa [Subtype.ext_iff] using h0)
    have b := h x hs
    linarith
  have := Submodule.finrank_sup_add_finrank_inf_eq T S
  rw [hd, finrank_bot] at this
  have := (T ⊔ S).finrank_le
  omega

theorem radical_mem {B : BilinForm ℚ V} (hs : B.IsSymm) {S : Submodule ℚ V} {x : S} :
    x ∈ (form B S).radical ↔ (x : V) ∈ B.orthogonal S := by
  rw [QuadraticMap.radical_eq_ker_polarBilin, LinearMap.mem_ker]
  constructor
  · intro h y hy
    have := LinearMap.congr_fun h ⟨y, hy⟩
    simp [QuadraticMap.polar] at this
    have e := swap hs x y
    show B y x = 0
    rw [swap hs]
    linarith
  · intro h
    ext ⟨y, hy⟩
    have a : B y x = 0 := h y hy
    have e := swap hs x y
    simp [QuadraticMap.polar]
    linarith

theorem radical_rank {B : BilinForm ℚ V} (hs : B.IsSymm) (S : Submodule ℚ V) :
    finrank ℚ (form B S).radical = finrank ℚ (S ⊓ B.orthogonal S : Submodule ℚ V) := by
  rw [← Submodule.finrank_map_subtype_eq S (form B S).radical]
  suffices h : (form B S).radical.map S.subtype = S ⊓ B.orthogonal S by rw [h]
  ext x
  simp only [Submodule.mem_map, Submodule.mem_inf]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, (radical_mem hs).mp hy⟩
  · rintro ⟨h, k⟩
    exact ⟨⟨x, h⟩, (radical_mem hs).mpr k, rfl⟩

/-- Positive parts of two orthogonal subspaces and their intersection span a
semidefinite subspace of the expected dimension. -/
theorem half [FiniteDimensional ℚ V] {B : BilinForm ℚ V} (hs : B.IsSymm)
    {P N : Submodule ℚ V} (h : ∀ x ∈ P, ∀ y ∈ N, B x y = 0) :
    sigNeg (LinearMap.BilinMap.toQuadraticMap B) +
      (sigPos (form B P) + sigPos (form B N) + finrank ℚ (P ⊓ N : Submodule ℚ V)) ≤
      finrank ℚ V := by
  obtain ⟨S, hS, pS⟩ := exists_finrank_eq_sigPos_and_posDef (form B P)
  obtain ⟨T, hT, pT⟩ := exists_finrank_eq_sigPos_and_posDef (form B N)
  have h' : ∀ x ∈ P, ∀ y ∈ N, B y x = 0 := fun x hx y hy => by
    rw [swap hs]
    exact h x hx y hy
  let f : (S × T) × (P ⊓ N : Submodule ℚ V) →ₗ[ℚ] V :=
    ((P.subtype.comp S.subtype).coprod (N.subtype.comp T.subtype)).coprod
      (P ⊓ N).subtype
  have val (x) : B (f x) (f x) = B (x.1.1 : P) (x.1.1 : P) + B (x.1.2 : N) (x.1.2 : N) := by
    obtain ⟨⟨a, b⟩, c⟩ := x
    have cP := c.2.1
    have cN := c.2.2
    simp only [f, LinearMap.coprod_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      map_add, LinearMap.add_apply]
    rw [h _ a.1.2 _ b.1.2, h' _ a.1.2 _ b.1.2, h _ a.1.2 _ cN, h' _ a.1.2 _ cN,
      h' _ cP _ b.1.2, h _ cP _ b.1.2, h _ cP _ cN]
    ring
  have posS (a : S) (ha : a ≠ 0) : 0 < B (a : P) (a : P) := pS a ha
  have posT (b : T) (hb : b ≠ 0) : 0 < B (b : N) (b : N) := pT b hb
  have nonS (a : S) : 0 ≤ B (a : P) (a : P) := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · exact (posS a ha).le
  have nonT (b : T) : 0 ≤ B (b : N) (b : N) := by
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    · exact (posT b hb).le
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    rintro ⟨⟨a, b⟩, c⟩ hx
    have v := val ((a, b), c)
    rw [hx] at v
    simp only [map_zero] at v
    have a0 : a = 0 := by
      by_contra ha
      have := posS a ha
      have := nonT b
      linarith
    have b0 : b = 0 := by
      by_contra hb
      have := posT b hb
      have := nonS a
      linarith
    subst a0 b0
    have c0 : (c : V) = 0 := by simpa [f] using hx
    have : c = 0 := Subtype.ext c0
    rw [this]
    rfl
  have bound := neg_bound (LinearMap.BilinMap.toQuadraticMap B) (LinearMap.range f) (by
    rintro _ ⟨x, rfl⟩
    show 0 ≤ B (f x) (f x)
    rw [val]
    exact add_nonneg (nonS _) (nonT _))
  rw [LinearMap.finrank_range_of_inj inj, finrank_prod, finrank_prod, hS, hT] at bound
  exact bound

theorem form_neg (B : BilinForm ℚ V) (S : Submodule ℚ V) : form (-B) S = -form B S := by
  ext x
  rfl

theorem toMap_neg (B : BilinForm ℚ V) :
    LinearMap.BilinMap.toQuadraticMap (-B) = -LinearMap.BilinMap.toQuadraticMap B := by
  ext x
  rfl

/-- The signature is the sum of the signatures of a subspace and of its orthogonal. -/
theorem split [FiniteDimensional ℚ V] {B : BilinForm ℚ V} (hs : B.IsSymm)
    (hn : B.Nondegenerate) {P N : Submodule ℚ V} (h : B.orthogonal N = P) :
    total B = sig B P + sig B N := by
  have orth : ∀ x ∈ P, ∀ y ∈ N, B x y = 0 := fun x hx y hy => by
    subst h
    rw [swap hs]
    exact hx y hy
  have hN : B.orthogonal P = N := by
    rw [← h]
    exact LinearMap.BilinForm.orthogonal_orthogonal hn hs.isRefl N
  have a := half hs orth
  have b := half (B := -B) hs.neg (P := P) (N := N) (fun x hx y hy => by
    simp [orth x hx y hy])
  rw [toMap_neg, form_neg, form_neg, sigNeg_neg, sigPos_neg, sigPos_neg] at b
  have q := sigPos_add_sigNeg_add_radical (Q := LinearMap.BilinMap.toQuadraticMap B)
  have p := sigPos_add_sigNeg_add_radical (Q := form B P)
  have n := sigPos_add_sigNeg_add_radical (Q := form B N)
  rw [radical_rank hs, hN] at p
  rw [radical_rank hs, h, inf_comm] at n
  have d := LinearMap.BilinForm.finrank_orthogonal hn N
  rw [h] at d
  have l := N.finrank_le
  have z : finrank ℚ (LinearMap.BilinMap.toQuadraticMap B).radical = 0 := by
    have : (LinearMap.BilinMap.toQuadraticMap B).radical = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      rw [QuadraticMap.radical_eq_ker_polarBilin, LinearMap.mem_ker] at hx
      apply (LinearMap.ker_eq_bot'.mp hn.ker_eq_bot) x
      ext y
      have := LinearMap.congr_fun hx y
      simp [QuadraticMap.polar] at this
      have e := swap hs x y
      simp only [LinearMap.zero_apply]
      linarith
    rw [this, finrank_bot]
  unfold total sig
  omega

/-! ### Generic levels -/

variable {W : Type*} [AddCommGroup W] [Module ℚ W]

/-- Two decreasing families of subspaces repeat simultaneously in every interval. -/
theorem generic [FiniteDimensional ℚ V] [FiniteDimensional ℚ W]
    {P : ℝ → Submodule ℚ V} {R : ℝ → Submodule ℚ W} (hP : Antitone P) (hR : Antitone R)
    {a b : ℝ} (hab : a < b) :
    ∃ s t, a < s ∧ s < t ∧ t < b ∧ P s = P t ∧ R s = R t := by
  let S : Set ℝ := Set.Ioo a b
  have ne : S.Nonempty := Set.nonempty_Ioo.mpr hab
  let r : ℝ → ℕ := fun t => finrank ℚ (P t) + finrank ℚ (R t)
  obtain ⟨s, hs, m⟩ := WellFounded.has_min (InvImage.wf r Nat.lt_wfRel.wf) S ne
  obtain ⟨t, st, tb⟩ := exists_between hs.2
  have k : ¬ r t < r s := m t ⟨hs.1.trans st, tb⟩
  have p := Submodule.finrank_mono (hP st.le)
  have q := Submodule.finrank_mono (hR st.le)
  refine ⟨s, t, hs.1, st, tb, ?_, ?_⟩
  · exact (Submodule.eq_of_le_of_finrank_le (hP st.le) (by simp only [r] at k; omega)).symm
  · exact (Submodule.eq_of_le_of_finrank_le (hR st.le) (by simp only [r] at k; omega)).symm

/-- What duality on the open pieces `{h > t}` and `{h < t}` provides. `above t`
and `below t` stand for the middle cohomology classes of the closed manifold whose
Poincare duals come from these pieces. No level is assumed to be regular. -/
structure Levels (B : BilinForm ℚ V) where
  above : ℝ → Submodule ℚ V
  below : ℝ → Submodule ℚ V
  mono : Antitone above
  apart : ∀ t, ∀ x ∈ above t, ∀ y ∈ below t, B x y = 0
  cover : ∀ s t, s < t → B.orthogonal (below t) ≤ above s

theorem Levels.perp {B : BilinForm ℚ V} (hs : B.IsSymm) (L : Levels B) {s t : ℝ}
    (st : s < t) (e : L.above s = L.above t) : B.orthogonal (L.below t) = L.above t := by
  apply le_antisymm
  · rw [← e]
    exact L.cover s t st
  · intro x hx y hy
    show B y x = 0
    rw [swap hs]
    exact L.apart t x hx y hy

/-- The signature splits at a common level, for a base and a cover at the same time. -/
theorem cut [FiniteDimensional ℚ V] [FiniteDimensional ℚ W]
    {B : BilinForm ℚ V} (hB : B.IsSymm) (nB : B.Nondegenerate) (L : Levels B)
    {C : BilinForm ℚ W} (hC : C.IsSymm) (nC : C.Nondegenerate) (K : Levels C)
    {a b : ℝ} (hab : a < b) :
    ∃ t, a < t ∧ t < b ∧
      total B = sig B (L.above t) + sig B (L.below t) ∧
      total C = sig C (K.above t) + sig C (K.below t) := by
  obtain ⟨s, t, as, st, tb, p, q⟩ := generic L.mono K.mono hab
  exact ⟨t, as.trans st, tb, split hB nB (L.perp hB st p), split hC nC (K.perp hC st q)⟩

/-- If the cover is trivial over the two pieces at every
level of an interval, the signature is multiplied by three. -/
theorem circle [FiniteDimensional ℚ V] [FiniteDimensional ℚ W]
    {B : BilinForm ℚ V} (hB : B.IsSymm) (nB : B.Nondegenerate) (L : Levels B)
    {C : BilinForm ℚ W} (hC : C.IsSymm) (nC : C.Nondegenerate) (K : Levels C)
    {a b : ℝ} (hab : a < b)
    (up : ∀ t, a < t → t < b → sig C (K.above t) = 3 * sig B (L.above t))
    (dn : ∀ t, a < t → t < b → sig C (K.below t) = 3 * sig B (L.below t)) :
    total C = 3 * total B := by
  obtain ⟨t, at', tb, p, q⟩ := cut hB nB L hC nC K hab
  rw [p, q, up t at' tb, dn t at' tb]
  ring

end Chiral.Level
