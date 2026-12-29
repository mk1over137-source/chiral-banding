module

public import ChiralBand.Trace

@[expose] public section

noncomputable section
namespace Chiral.Level
open Module QuadraticForm
open LinearMap (BilinForm)
variable {V : Type*} [AddCommGroup V] [Module ℚ V]
def form (B : BilinForm ℚ V) (S : Submodule ℚ V) : QuadraticForm ℚ S :=
  (LinearMap.BilinMap.toQuadraticMap B).restrict S
def sig (B : BilinForm ℚ V) (S : Submodule ℚ V) : ℤ :=
  (sigPos (form B S) : ℤ) - sigNeg (form B S)
@[simp] lemma form_apply (B : BilinForm ℚ V) (S : Submodule ℚ V) (x : S) :
    form B S x = B x x := rfl
lemma swap {B : BilinForm ℚ V} (hs : B.IsSymm) (x y : V) : B x y = B y x := hs.eq x y
def total (B : BilinForm ℚ V) : ℤ :=
  (sigPos (LinearMap.BilinMap.toQuadraticMap B) : ℤ) -
    sigNeg (LinearMap.BilinMap.toQuadraticMap B)
lemma neg_bound [FiniteDimensional ℚ V] (Q : QuadraticForm ℚ V) (S : Submodule ℚ V)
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
lemma radical_mem {B : BilinForm ℚ V} (hs : B.IsSymm) {S : Submodule ℚ V} {x : S} :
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
lemma radical_rank {B : BilinForm ℚ V} (hs : B.IsSymm) (S : Submodule ℚ V) :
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
lemma half [FiniteDimensional ℚ V] {B : BilinForm ℚ V} (hs : B.IsSymm)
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
lemma form_neg (B : BilinForm ℚ V) (S : Submodule ℚ V) : form (-B) S = -form B S := by
  ext x
  rfl
lemma toMap_neg (B : BilinForm ℚ V) :
    LinearMap.BilinMap.toQuadraticMap (-B) = -LinearMap.BilinMap.toQuadraticMap B := by
  ext x
  rfl
lemma split [FiniteDimensional ℚ V] {B : BilinForm ℚ V} (hs : B.IsSymm)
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
variable {W : Type*} [AddCommGroup W] [Module ℚ W]

-- The upper subspaces decrease with height. Minimize the sum of their dimensions
-- on an open interval, then move a little to the right without changing either space.
lemma generic [FiniteDimensional ℚ V] [FiniteDimensional ℚ W]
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
structure Levels (B : BilinForm ℚ V) where
  above : ℝ → Submodule ℚ V
  below : ℝ → Submodule ℚ V
  mono : Antitone above
  apart : ∀ t, ∀ x ∈ above t, ∀ y ∈ below t, B x y = 0
  cover : ∀ s t, s < t → B.orthogonal (below t) ≤ above s
lemma Levels.perp {B : BilinForm ℚ V} (hs : B.IsSymm) (L : Levels B) {s t : ℝ}
    (st : s < t) (e : L.above s = L.above t) : B.orthogonal (L.below t) = L.above t := by
  apply le_antisymm
  · rw [← e]
    exact L.cover s t st
  · intro x hx y hy
    show B y x = 0
    rw [swap hs]
    exact L.apart t x hx y hy
lemma cut [FiniteDimensional ℚ V] [FiniteDimensional ℚ W]
    {B : BilinForm ℚ V} (hB : B.IsSymm) (nB : B.Nondegenerate) (L : Levels B)
    {C : BilinForm ℚ W} (hC : C.IsSymm) (nC : C.Nondegenerate) (K : Levels C)
    {a b : ℝ} (hab : a < b) :
    ∃ t, a < t ∧ t < b ∧
      total B = sig B (L.above t) + sig B (L.below t) ∧
      total C = sig C (K.above t) + sig C (K.below t) := by
  obtain ⟨s, t, as, st, tb, p, q⟩ := generic L.mono K.mono hab
  exact ⟨t, as.trans st, tb, split hB nB (L.perp hB st p), split hC nC (K.perp hC st q)⟩
lemma circle [FiniteDimensional ℚ V] [FiniteDimensional ℚ W]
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
end
noncomputable section
namespace Chiral.Level
open Module QuadraticForm
open LinearMap (BilinForm)
variable {V W H : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  [AddCommGroup H] [Module ℚ H]

-- The common source H need not be finite dimensional. Use its simultaneous
-- image R so the signature comparison reduces to finite-dimensional forms.
lemma thrice [FiniteDimensional ℚ V] [FiniteDimensional ℚ W]
    (B : BilinForm ℚ V) (C : BilinForm ℚ W) {P : Submodule ℚ V} {Q : Submodule ℚ W}
    (f : H →ₗ[ℚ] V) (g : Fin 3 → H →ₗ[ℚ] W) (hf : LinearMap.range f = P)
    (hg : ⨆ r, LinearMap.range (g r) = Q)
    (same : ∀ r x, C (g r x) (g r x) = B (f x) (f x))
    (apart : ∀ r s, r ≠ s → ∀ x y, C (g r x) (g s y) = 0) :
    sig C Q = 3 * sig B P := by
  subst hf hg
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
    rw [← sigPos_comp_of_surj _ hq, key, sigPos_prod, sigPos_prod,
      sigPos_comp_of_surj _ hp]
    ring
  have neg : sigNeg (form C (⨆ r, LinearMap.range (g r))) =
      3 * sigNeg (form B (LinearMap.range f)) := by
    rw [← sigNeg_comp_of_surj _ hq, key, sigNeg_prod, sigNeg_prod,
      sigNeg_comp_of_surj _ hp]
    ring
  rw [sig, sig, pos, neg]
  push_cast
  ring
end Chiral.Level
namespace Chiral.Level
open Module QuadraticForm
open LinearMap (BilinForm)
variable {V W H : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  [AddCommGroup H] [Module ℚ H]
lemma twin [FiniteDimensional ℚ V] [FiniteDimensional ℚ W]
    (B : BilinForm ℚ V) (C : BilinForm ℚ W) (f : H →ₗ[ℚ] V) (g : H →ₗ[ℚ] W)
    (same : ∀ x, C (g x) (g x) = B (f x) (f x)) :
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
    exact same x
  rw [sig, sig, ← sigPos_comp_of_surj _ hq, ← sigNeg_comp_of_surj _ hq, key,
    sigPos_comp_of_surj _ hp, sigNeg_comp_of_surj _ hp]
lemma sig_neg (B : BilinForm ℚ V) (S : Submodule ℚ V) : sig (-B) S = -sig B S := by
  have : form (-B) S = -form B S := by
    ext x
    rfl
  rw [sig, sig, this, sigPos_neg, sigNeg_neg]
  ring
end Chiral.Level
namespace Chiral.Level
open Module QuadraticForm
open LinearMap (BilinForm)
variable {V₁ V₂ V₃ V₄ : Type*} [AddCommGroup V₁] [Module ℚ V₁] [AddCommGroup V₂] [Module ℚ V₂]
  [AddCommGroup V₃] [Module ℚ V₃] [AddCommGroup V₄] [Module ℚ V₄]
lemma prod_eq {P Q : Submodule ℚ V₁} {R S : Submodule ℚ V₂} (h : P.prod R = Q.prod S) :
    P = Q ∧ R = S := by
  constructor <;> ext x
  · have := SetLike.ext_iff.1 h (x, 0)
    simpa using this
  · have := SetLike.ext_iff.1 h (0, x)
    simpa using this
lemma four [FiniteDimensional ℚ V₁] [FiniteDimensional ℚ V₂] [FiniteDimensional ℚ V₃]
    [FiniteDimensional ℚ V₄]
    {B₁ : BilinForm ℚ V₁} (s₁ : B₁.IsSymm) (n₁ : B₁.Nondegenerate) (L₁ : Levels B₁)
    {B₂ : BilinForm ℚ V₂} (s₂ : B₂.IsSymm) (n₂ : B₂.Nondegenerate) (L₂ : Levels B₂)
    {B₃ : BilinForm ℚ V₃} (s₃ : B₃.IsSymm) (n₃ : B₃.Nondegenerate) (L₃ : Levels B₃)
    {B₄ : BilinForm ℚ V₄} (s₄ : B₄.IsSymm) (n₄ : B₄.Nondegenerate) (L₄ : Levels B₄)
    {a b : ℝ} (hab : a < b) :
    ∃ t, a < t ∧ t < b ∧
      total B₁ = sig B₁ (L₁.above t) + sig B₁ (L₁.below t) ∧
      total B₂ = sig B₂ (L₂.above t) + sig B₂ (L₂.below t) ∧
      total B₃ = sig B₃ (L₃.above t) + sig B₃ (L₃.below t) ∧
      total B₄ = sig B₄ (L₄.above t) + sig B₄ (L₄.below t) := by
  obtain ⟨s, t, as, st, tb, p, q⟩ := generic
    (P := fun t ↦ (L₁.above t).prod (L₂.above t)) (R := fun t ↦ (L₃.above t).prod (L₄.above t))
    (fun _ _ h ↦ Submodule.prod_mono (L₁.mono h) (L₂.mono h))
    (fun _ _ h ↦ Submodule.prod_mono (L₃.mono h) (L₄.mono h)) hab
  obtain ⟨p₁, p₂⟩ := prod_eq p
  obtain ⟨p₃, p₄⟩ := prod_eq q
  exact ⟨t, as.trans st, tb, split s₁ n₁ (L₁.perp s₁ st p₁), split s₂ n₂ (L₂.perp s₂ st p₂),
    split s₃ n₃ (L₃.perp s₃ st p₃), split s₄ n₄ (L₄.perp s₄ st p₄)⟩
end Chiral.Level
end
noncomputable section
namespace Germ
open Set Topology Filter Module

section
variable {A : Type} [AddCommGroup A] [Module ℚ A] (d : A →ₗ[ℚ] A)

/-- All cycles modulo this subspace have primitives modulo the same subspace. -/
def ExactAt (S : Submodule ℚ A) : Prop := ∀ x, d x ∈ S → ∃ u, x - d u ∈ S

lemma glue (sq : ∀ u, d (d u) = 0) {S T : Submodule ℚ A}
    (ds : ∀ u ∈ S, d u ∈ S) (dt : ∀ u ∈ T, d u ∈ T)
    (s : ExactAt d S) (t : ExactAt d T) (st : ExactAt d (S ⊔ T)) :
    ExactAt d (S ⊓ T) := by
  intro x hx
  obtain ⟨u,hu⟩ := s x hx.1
  obtain ⟨v,hv⟩ := t x hx.2
  have h : d (u - v) ∈ S ⊔ T := by
    rw [map_sub, show d u - d v = (x - d v) - (x - d u) by abel]
    exact Submodule.sub_mem _ (Submodule.mem_sup_right hv) (Submodule.mem_sup_left hu)
  obtain ⟨w,hw⟩ := st _ h
  obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp hw
  refine ⟨u-a, ?_, ?_⟩
  · rw [map_sub, sub_sub_eq_add_sub, add_sub_right_comm]
    exact S.add_mem hu (ds a ha)
  · rw [show u - a = v + b + d w by rw [eq_sub_iff_add_eq] at e; rw [eq_sub_iff_add_eq] at e; rw [← e]; abel,
        map_add, sq, add_zero, map_add, ← sub_sub]
    exact T.sub_mem hv (dt b hb)

/-- Existence of a representative for every compatible family of germs. -/
def Complete (s : ℕ → Submodule ℚ A) :=
  ∀ u : ℕ → A, (∀ i j, i ≤ j → u i - u j ∈ s i) → ∃ v, ∀ i, u i - v ∈ s i

lemma ascend (sq : ∀ u, d (d u) = 0) {S : ℕ → Submodule ℚ A} (hS : Antitone S)
    (stable : ∀ i u, u ∈ S i → d u ∈ S i) (h : ∀ i, ExactAt d (S i)) (lim : Complete S) :
    ExactAt d (⨅ i, S i) := by
  intro x hx
  rw [Submodule.mem_iInf] at hx
  let B (n : ℕ) := {u // x - d u ∈ S n}
  have step (n) (u : B n) : ∃ v : B (n+1), u.val - v.val ∈ S n := by
    obtain ⟨v,hv⟩ := h (n+1) x (hx _)
    have dv : d (u.val - v) ∈ S n := by
      rw [map_sub, show d u.val - d v = (x - d v) - (x - d u.val) by abel]
      exact (S n).sub_mem (hS (Nat.le_succ n) hv) u.prop
    obtain ⟨w,hw⟩ := h n _ dv
    exact ⟨⟨v+d w, by rw [map_add, sq, add_zero]; exact hv⟩, by simpa [sub_add_eq_sub_sub] using hw⟩
  obtain ⟨u,hu⟩ := h 0 x (hx _)
  let w : ∀ n, B n := Nat.rec ⟨u,hu⟩ fun n b => (step n b).choose
  have agree (i j) (le : i ≤ j) : (w i).val - (w j).val ∈ S i := by
    induction le with
    | refl => simp
    | @step j e ih =>
      rw [← sub_add_sub_cancel (w i).val (w j).val (w (j+1)).val]
      exact (S i).add_mem ih (hS e (step j (w j)).choose_spec)
  obtain ⟨v,hv⟩ := lim (fun i => (w i).val) agree
  refine ⟨v, ?_⟩
  rw [Submodule.mem_iInf]
  intro i
  have e := stable i _ (hv i)
  rw [map_sub] at e
  simpa using (S i).add_mem (w i).prop e

lemma dual_complete {s : ℕ → Submodule ℚ A} (hs : Monotone s) :
    Complete fun i => (s i).dualAnnihilator := by
  intro f h
  have c (i j) (hij : i ≤ j) (x) (hx : x ∈ s i) : f i x = f j x :=
    sub_eq_zero.mp ((Submodule.mem_dualAnnihilator _).mp (h i j hij) _ hx)
  let V := ⨆ i, s i
  have mem (x : V) : ∃ i, x.val ∈ s i :=
    (Submodule.mem_iSup_of_directed s hs.directed_le).mp x.prop
  let g (x : V) := f (mem x).choose x.val
  have spec (i) (x : V) (hx : x.val ∈ s i) : g x = f i x.val := by
    rcases le_total (mem x).choose i with e|e
    · exact c _ _ e _ (mem x).choose_spec
    · exact (c _ _ e _ hx).symm
  let k : V →ₗ[ℚ] ℚ := {
    toFun := g
    map_add' := fun x y => by
      obtain ⟨i,hi⟩ := mem x
      obtain ⟨j,hj⟩ := mem y
      obtain ⟨m,hm,hn⟩ := hs.directed_le i j
      rw [spec m x (hm hi),spec m y (hn hj),spec m _ ((s m).add_mem (hm hi) (hn hj))]
      exact map_add (f m) _ _
    map_smul' := fun a x => by
      obtain ⟨i,hi⟩ := mem x
      rw [spec i x hi, spec i _ ((s i).smul_mem a hi)]
      exact map_smul (f i) a x.val }
  obtain ⟨l,hl⟩ := k.exists_extend
  refine ⟨l, fun i => (Submodule.mem_dualAnnihilator _).mpr fun x hx => ?_⟩
  let y : V := ⟨x,le_iSup s i hx⟩
  exact sub_eq_zero.mpr ((spec i y hx).symm.trans (LinearMap.congr_fun hl y).symm)

end
end Germ
end
noncomputable section
namespace Germ
open Set Topology Filter Module
variable {X S : Type} [TopologicalSpace X] (r : S → Set X)

/-- Simplices contained in arbitrarily small neighborhoods of x. -/
def micro (x : X) : Filter S where
  sets := {s | ∃ U ∈ 𝓝 x, ∀ b, r b ⊆ U → b ∈ s}
  univ_sets := ⟨univ,univ_mem,fun _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨U,hU,k⟩ j
    exact ⟨U,hU,fun b e => j (k b e)⟩
  inter_sets := by
    rintro _ _ ⟨U,hU,k⟩ ⟨V,hV,l⟩
    exact ⟨U ∩ V,inter_mem hU hV,fun b e =>
      ⟨k b (e.trans inter_subset_left),l b (e.trans inter_subset_right)⟩⟩

lemma micro_set {x : X} {U : Set X} (hU : U ∈ 𝓝 x) :
    ∀ᶠ b in micro r x, r b ⊆ U :=
  ⟨U,hU,fun _ h => h⟩

lemma open_micro (p : S → Prop) : IsOpen {x | ∀ᶠ s in micro r x, p s} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨U,hU,k⟩
  exact (eventually_eventually_nhds.mpr hU).mono fun y hy => ⟨U,hy,k⟩

def off (U : Set X) : Submodule ℚ (S → ℚ) where
  carrier := {f | ∀ x ∈ U, ∀ᶠ s in micro r x, f s = 0}
  zero_mem' _ _ := Eventually.of_forall fun _ => rfl
  add_mem' := by
    intro f g h k x hx
    filter_upwards [h x hx, k x hx] with s a b using by simp [a,b]
  smul_mem' := by
    intro a f h x hx
    filter_upwards [h x hx] with s b using by simp [b]

lemma off_le : Antitone (off r) := fun _ _ h _ a x hx => a x (h hx)
lemma off_union (U V : Set X) : off r (U ∪ V) = off r U ⊓ off r V :=
  le_antisymm (le_inf (off_le r subset_union_left) (off_le r subset_union_right))
    fun _ h x hx => hx.elim (h.1 x) (h.2 x)

variable {U V : Set X}

lemma off_inter (ne : ∀ s, (r s).Nonempty)
    (sep : Disjoint (𝓝ˢ (U \ V)) (𝓝ˢ (V \ U))) :
    off r (U ∩ V) = off r U ⊔ off r V := by
  classical
  refine le_antisymm (fun a ha => ?_)
    (sup_le (off_le r inter_subset_left) (off_le r inter_subset_right))
  obtain ⟨P,hP,Q,hQ,h⟩ := Filter.disjoint_iff.mp sep
  let b (s : S) : ℚ := if r s ⊆ P then 0 else a s
  refine Submodule.mem_sup.mpr ⟨b,?_,a-b,?_, add_sub_cancel ..⟩
  · intro x hx
    by_cases e : x ∈ V
    · filter_upwards [ha x ⟨hx,e⟩] with s hs using by simp [b,hs]
    filter_upwards [micro_set r (mem_nhdsSet_iff_forall.mp hP x ⟨hx,e⟩)] with s hs
    exact ite_eq_left hs
  · intro x hx
    by_cases e : x ∈ U
    · filter_upwards [ha x ⟨e,hx⟩] with s hs using by simp [b,hs]
    filter_upwards [micro_set r (mem_nhdsSet_iff_forall.mp hQ x ⟨hx,e⟩)] with s hs
    obtain ⟨y,hy⟩ := ne s
    have n : ¬r s ⊆ P := fun t => disjoint_left.mp h (t hy) (hs hy)
    simp [b,n]

lemma sep_open [CompletelyNormalSpace X] (hU : IsOpen U) (hV : IsOpen V) :
    Disjoint (𝓝ˢ (U \ V)) (𝓝ˢ (V \ U)) := by
  apply completely_normal
  · have h : closure (U \ V) ⊆ Vᶜ := closure_minimal (sdiff_subset_compl _ _) hV.isClosed_compl
    exact disjoint_left.mpr fun _ hx hy => h hx hy.1
  · have h : closure (V \ U) ⊆ Uᶜ := closure_minimal (sdiff_subset_compl _ _) hU.isClosed_compl
    exact disjoint_left.mpr fun _ hx hy => h hy hx.1

lemma split_compl [CompletelyNormalSpace X] (ne : ∀ s, (r s).Nonempty)
    (hU : IsOpen U) (hV : IsOpen V) :
    off r (U ∪ V)ᶜ = off r Uᶜ ⊔ off r Vᶜ := by
  rw [compl_union]
  apply off_inter r ne
  rw [show Uᶜ \ Vᶜ = V \ U by tauto_set, show Vᶜ \ Uᶜ = U \ V by tauto_set]
  exact sep_open hV hU

lemma off_iUnion (U : ℕ → Set X) : off r (⋃ i, U i) = ⨅ i, off r (U i) := by
  refine le_antisymm (le_iInf fun i => off_le r (subset_iUnion U i)) ?_
  intro a ha x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  exact (iInf_le (fun j => off r (U j)) i ha) x hi

lemma off_iUnion_compl [CompactSpace X] {s : ℕ → Set X} (o : ∀ i, IsOpen (s i))
    (hs : Monotone s) : off r (⋃ i, s i)ᶜ = ⨆ i, off r (s i)ᶜ := by
  refine le_antisymm ?_ (iSup_le fun i => off_le r (compl_subset_compl.mpr (subset_iUnion s i)))
  intro a ha
  let K := {x | ∀ᶠ b in micro r x, a b = 0}ᶜ
  have k : IsCompact K := (open_micro r (fun b => a b = 0)).isClosed_compl.isCompact
  obtain ⟨i,h⟩ := k.elim_directed_cover s o (by
    intro x hx
    exact by_contra fun e => hx (ha x e)) hs.directed_le
  apply le_iSup (fun j => off r (s j)ᶜ) i
  intro x hx
  exact by_contra fun e => hx (h e)

/-- On a compact exhaustion, assign each simplex a representative one open
later than the first one containing it. Only finitely many choices matter
near any point. -/
lemma complete_off (ne : ∀ b, (r b).Nonempty) {s : ℕ → Set X} (o : ∀ i, IsOpen (s i))
    (c : ∀ i, closure (s i) ⊆ s (i+1)) :
    Complete fun i => off r (s i) := by
  classical
  intro f h
  let m (b : S) := if e : ∃ i, r b ⊆ s i then Nat.find e else 0
  refine ⟨fun b => f (m b + 1) b, ?_⟩
  intro i x hx
  have main (j : ℕ) : ∀ᶠ b in micro r x, r b ⊆ s j → f i b = f (j+1) b := by
    rcases le_total i (j+1) with e|e
    · filter_upwards [h i _ e _ hx] with b hb using fun _ => sub_eq_zero.mp hb
    by_cases hj : x ∈ closure (s j)
    · filter_upwards [h _ i e x (c j hj)] with b hb using fun _ => (sub_eq_zero.mp hb).symm
    filter_upwards [micro_set r (isClosed_closure.isOpen_compl.mem_nhds hj)] with b hb
    obtain ⟨y,hy⟩ := ne b
    exact fun e => (hb hy (subset_closure (e hy))).elim
  have all := (eventually_all_finite (finite_Iic i)).mpr (fun j _ => main j)
  filter_upwards [micro_set r ((o i).mem_nhds hx), all] with b hb he
  have w : ∃ j, r b ⊆ s j := ⟨i,hb⟩
  have hm : m b = Nat.find w := dite_eq_left w
  apply sub_eq_zero.mpr
  exact he (m b) (hm.symm ▸ Nat.find_min' w hb) (hm.symm ▸ Nat.find_spec w)

end Germ
end
noncomputable section
namespace Germ
open Set Topology Filter Module
variable {A : Type} [AddCommGroup A] [Module ℚ A]
  (d : A →ₗ[ℚ] A) (P : A →ₗ[ℚ] Dual ℚ A)

abbrev Cone (B : Type) [AddCommGroup B] [Module ℚ B] := B × Dual ℚ B

/-- Cone for the cochain pairing with the dual of the compact supports. -/
def diff : Cone A →ₗ[ℚ] Cone A :=
  (d.comp (LinearMap.fst ..)).prod
    ((P.comp (LinearMap.fst ..)) + d.dualMap.comp (LinearMap.snd ..))

lemma diff_sq (sq : ∀ x, d (d x) = 0)
    (skew : ∀ x y, P (d x) y + P x (d y) = 0) (z : Cone A) :
    diff d P (diff d P z) = 0 := by
  refine Prod.ext (sq _) (LinearMap.ext fun y => ?_)
  change P (d z.1) y + (P z.1 (d y) + z.2 (d (d y))) = 0
  rw [sq,map_zero,add_zero,skew]

variable (Z K : Submodule ℚ A)

lemma annihilate (l : Dual ℚ A) (h : ∀ y ∈ K, d y = 0 → l y = 0) :
    ∃ g : Dual ℚ A, ∀ y ∈ K, l y = g (d y) := by
  have m : l ∈ (K ⊓ LinearMap.ker d).dualAnnihilator :=
    (Submodule.mem_dualAnnihilator l).mpr fun y hy => h y hy.1 hy.2
  rw [Subspace.dualAnnihilator_inf_eq,← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at m
  obtain ⟨a,ha,b,⟨g,rfl⟩,rfl⟩ := Submodule.mem_sup.mp m
  refine ⟨g,fun y hy => ?_⟩
  rw [LinearMap.add_apply,(Submodule.mem_dualAnnihilator a).mp ha _ hy,zero_add]
  rfl

lemma separate (h : ExactAt (diff d P) (Z.prod K.dualAnnihilator))
    (x : A) (hx : d x ∈ Z) (zero : ∀ y ∈ K, d y = 0 → P x y = 0) :
    ∃ a, x - d a ∈ Z := by
  obtain ⟨g,hg⟩ := annihilate d K (P x) zero
  have e : diff d P (x,-g) ∈ Z.prod K.dualAnnihilator := by
    refine ⟨hx,(Submodule.mem_dualAnnihilator _).mpr fun y hy => ?_⟩
    change P x y + -g (d y) = 0
    rw [hg y hy,add_neg_cancel]
  obtain ⟨v,hv⟩ := h _ e
  exact ⟨v.1,hv.1⟩

lemma pair_exact (skew : ∀ x y, P (d x) y + P x (d y) = 0)
    (locality : ∀ x ∈ Z, ∀ y ∈ K, P x y = 0)
    (inj : ∀ x, d x ∈ Z → (∀ y ∈ K, d y = 0 → P x y = 0) → ∃ a, x - d a ∈ Z)
    (surj : ∀ l : Dual ℚ A, (∀ y ∈ K, l (d y) = 0) →
      ∃ a, d a ∈ Z ∧ ∀ y ∈ K, d y = 0 → l y = P a y) :
    ExactAt (diff d P) (Z.prod K.dualAnnihilator) := by
  rintro ⟨x,l⟩ ⟨hx,hl⟩
  have main (y) (hy : y ∈ K) : P x y + l (d y) = 0 :=
    (Submodule.mem_dualAnnihilator _).mp hl y hy
  obtain ⟨a,ha⟩ := inj x hx (fun y hy e => by simpa [e] using main y hy)
  obtain ⟨b,hb,h⟩ := surj (l - P a) (by
    intro y hy
    have loc := locality _ ha _ hy
    simp only [map_sub,LinearMap.sub_apply] at loc ⊢
    linarith [main y hy,skew a y])
  obtain ⟨g,hg⟩ := annihilate d K (l - P (a+b)) (by
    intro y hy e
    have z := h y hy e
    simp only [map_add,LinearMap.add_apply,LinearMap.sub_apply] at z ⊢
    linarith)
  refine ⟨(a+b,g), ?_, (Submodule.mem_dualAnnihilator _).mpr fun y hy => ?_⟩
  · change x - d (a+b) ∈ Z
    rw [map_add,← sub_sub]
    exact Z.sub_mem ha hb
  · change l y - (P (a+b) y + g (d y)) = 0
    rw [← sub_sub]
    exact sub_eq_zero.mpr (hg y hy)

lemma ball_pair (skew : ∀ x y, P (d x) y + P x (d y) = 0)
    (loc : ∀ x ∈ Z, ∀ y ∈ K, P x y = 0)
    (c t : A) (dc : d c = 0) (dt : d t = 0) (kt : t ∈ K) (unit : P c t ≠ 0)
    (left : ∀ x, d x ∈ Z → ∃ a : ℚ, ∃ u, x - a • c - d u ∈ Z)
    (right : ∀ y ∈ K, d y = 0 → ∃ b : ℚ, ∃ v ∈ K, y = b • t + d v) :
    ExactAt (diff d P) (Z.prod K.dualAnnihilator) := by
  apply pair_exact _ _ _ _ skew loc
  · intro x hx z
    obtain ⟨a,u,hu⟩ := left x hx
    have key := loc _ hu t kt
    have b := skew u t
    rw [dt,map_zero,add_zero] at b
    simp only [map_sub,LinearMap.sub_apply, z t kt dt, b, sub_zero, zero_sub,
      neg_eq_zero, map_smul, LinearMap.smul_apply, smul_eq_mul] at key
    rw [(mul_eq_zero.mp key).resolve_right unit,zero_smul,sub_zero] at hu
    exact ⟨u,hu⟩
  · intro l hl
    refine ⟨(l t / P c t) • c,by rw [map_smul,dc,smul_zero]; exact Z.zero_mem,?_⟩
    intro y hy e
    obtain ⟨b,v,hv,rfl⟩ := right y hy e
    have h := skew c v
    rw [dc,map_zero,LinearMap.zero_apply,zero_add] at h
    simp only [map_add, map_smul,LinearMap.smul_apply,hl v hv,h,add_zero,smul_eq_mul]
    field_simp
    ring

end Germ
end
noncomputable section
namespace Germ
open Set Topology Module

variable {X S : Type} [TopologicalSpace X] (r : S → Set X)

/-- Ordinary cochains localize by restriction. Compact supports here are
cochains vanishing near the closed complement in the compact ambient space. -/
def outside (U : Set X) : Submodule ℚ (Cone (S → ℚ)) :=
  (off r U).prod (off r Uᶜ).dualAnnihilator

lemma outside_le : Antitone (outside r) :=
  fun _ _ h => Submodule.prod_mono (off_le r h)
    (Submodule.dualAnnihilator_anti (off_le r (compl_subset_compl.mpr h)))

variable (ne : ∀ s, (r s).Nonempty)
  {U V : Set X} {s : ℕ → Set X}

include ne in
lemma out_union [CompletelyNormalSpace X] (h : IsOpen U) (k : IsOpen V) :
    outside r (U ∪ V) = outside r U ⊓ outside r V := by
  simp only [outside, off_union, split_compl r ne h k, Submodule.dualAnnihilator_sup_eq,
    Submodule.prod_inf_prod]

include ne in
lemma out_inter [CompletelyNormalSpace X] (h : IsOpen U) (k : IsOpen V) :
    outside r (U ∩ V) = outside r U ⊔ outside r V := by
  simp only [outside, off_inter r ne (sep_open h k), compl_inter, off_union,
    Subspace.dualAnnihilator_inf_eq, Submodule.prod_sup_prod]

lemma out_iUnion [CompactSpace X] (o : ∀ i, IsOpen (s i)) (hs : Monotone s) :
    outside r (⋃ i, s i) = ⨅ i, outside r (s i) := by
  refine le_antisymm (le_iInf fun i => outside_le r (subset_iUnion _ i)) ?_
  intro a ha
  rw [Submodule.mem_iInf] at ha
  rw [outside,off_iUnion,off_iUnion_compl r o hs, Submodule.dualAnnihilator_iSup_eq]
  exact ⟨(Submodule.mem_iInf _).mpr fun i => (ha i).1,
    (Submodule.mem_iInf _).mpr fun i => (ha i).2⟩

include ne in
lemma out_complete (o : ∀ i, IsOpen (s i)) (c : ∀ i, closure (s i) ⊆ s (i+1))
    (hs : Monotone s) : Complete fun i => outside r (s i) := by
  intro f h
  obtain ⟨a,ha⟩ := complete_off r ne o c (fun i => (f i).1) (fun i j le => (h i j le).1)
  have km : Monotone fun i => off r (s i)ᶜ :=
    fun _ _ e => off_le r (compl_subset_compl.mpr (hs e))
  obtain ⟨b,hb⟩ := dual_complete km (fun i => (f i).2) (fun i j le => (h i j le).2)
  exact ⟨(a,b),fun i => ⟨ha i,hb i⟩⟩

end Germ
end
noncomputable section
namespace Germ
open Set Module Topology
variable {X S : Type} [TopologicalSpace X]

structure Rules (P : Set X → Prop) : Prop where
  bot : P ∅
  unite : ∀ {U V}, IsOpen U → IsOpen V → P U → P V → P (U ∩ V) → P (U ∪ V)
  limit : ∀ (s : ℕ → Set X), (∀ i, IsOpen (s i)) → (∀ i, closure (s i) ⊆ s (i+1)) →
    (∀ i, P (s i)) → P (⋃ i, s i)

variable (r : S → Set X)
  (d : (S → ℚ) →ₗ[ℚ] (S → ℚ)) (P : (S → ℚ) →ₗ[ℚ] Dual ℚ (S → ℚ))

lemma rules [CompletelyNormalSpace X] [CompactSpace X] (ne : ∀ s, (r s).Nonempty)
    (sq : ∀ x, d (d x) = 0) (skew : ∀ x y, P (d x) y + P x (d y) = 0)
    (stable : ∀ U x, x ∈ off r U → d x ∈ off r U)
    (loc : ∀ U x, x ∈ off r U → ∀ y ∈ off r Uᶜ, P x y = 0)
    (null : ∀ y ∈ off r univ, d y = 0 → ∃ x ∈ off r univ, y = d x) :
    Rules (fun U => ExactAt (diff d P) (outside r U)) := by
  have ds (U) (z) (hz : z ∈ outside r U) : diff d P z ∈ outside r U := by
    refine ⟨stable U _ hz.1,(Submodule.mem_dualAnnihilator _).mpr fun y hy => ?_⟩
    change P z.1 y + z.2 (d y) = 0
    rw [loc U _ hz.1 y hy, zero_add]
    exact (Submodule.mem_dualAnnihilator _).mp hz.2 _ (stable _ _ hy)
  constructor
  · refine pair_exact d P _ _ skew (loc ∅) (fun x _ _ => ⟨0,fun _ h => h.elim⟩) ?_
    intro l hl
    refine ⟨0,fun _ h => h.elim,fun y hy e => ?_⟩
    rw [compl_empty] at hy hl
    obtain ⟨t,ht,rfl⟩ := null y hy e
    simp [hl t ht]
  · intro U V h k u v uv
    rw [out_union r ne h k]
    rw [out_inter r ne h k] at uv
    exact glue _ (diff_sq d P sq skew) (ds U) (ds V) u v uv
  · intro s o c g
    have m : Monotone s := monotone_nat_of_le_succ fun i => subset_closure.trans (c i)
    rw [out_iUnion r o m]
    exact ascend _ (diff_sq d P sq skew) ((outside_le r).comp_monotone m)
      (fun i => ds (s i)) g (out_complete r ne o c m)

end Germ
end
noncomputable section
namespace Germ
open Set TopologicalSpace
variable {X : Type} [TopologicalSpace X] {P B : Set X → Prop}

lemma Rules.finite (h : Rules P) (op : ∀ U, B U → IsOpen U) (base : ∀ U, B U → P U)
    (meet : ∀ U V, B U → B V → B (U ∩ V))
    {I : Type} (s : Finset I) (f : I → Set X) (bf : ∀ i, B (f i)) :
    P (⋃ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simpa using h.bot
  | @insert i s _ ih =>
    rw [Finset.set_biUnion_insert]
    apply h.unite (op _ (bf i)) (isOpen_biUnion fun j _ => op _ (bf j)) (base _ (bf i)) (ih f bf)
    simp only [inter_iUnion]
    exact ih _ fun j => meet _ _ (bf i) (bf j)

lemma Rules.thicken (h : Rules P) (op : ∀ U, B U → IsOpen U) (base : ∀ U, B U → P U)
    (meet : ∀ U V, B U → B V → B (U ∩ V)) {K O : Set X} (k : IsCompact K)
    (refine : ∀ x ∈ K, ∃ W, B W ∧ x ∈ W ∧ W ⊆ O) :
    ∃ T, IsOpen T ∧ P T ∧ K ⊆ T ∧ T ⊆ O := by
  choose W w x a using fun x : K => refine x x.property
  obtain ⟨s,hs⟩ := k.elim_finite_subcover W (fun i => op _ (w i))
    (fun i hi => mem_iUnion.mpr ⟨⟨i,hi⟩,x ⟨i,hi⟩⟩)
  exact ⟨_, isOpen_biUnion fun i _ => op _ (w i), h.finite op base meet s W w, hs,
    iUnion₂_subset fun i _ => a i⟩

lemma Rules.basis [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    (h : Rules P) (op : ∀ U, B U → IsOpen U) (base : ∀ U, B U → P U)
    (meet : ∀ U V, B U → B V → B (U ∩ V)) {V : Set X} (v : IsOpen V)
    (refine : ∀ O ⊆ V, IsOpen O → ∀ x ∈ O, ∃ W, B W ∧ x ∈ W ∧ W ⊆ O) :
    P V := by
  let := v.locallyCompactSpace
  let K : CompactExhaustion V := default
  let F (n) := (Subtype.val : V → X) '' K n
  have k (n) : IsCompact (F n) := (K.isCompact n).image continuous_subtypeVal
  have inV (n) : F n ⊆ V := image_subset_iff.mpr fun x _ => x.property
  have next (n) : ∃ T, IsOpen T ∧ P T ∧ F n ⊆ T ∧ T ⊆ F (n+1) := by
    apply h.thicken op base meet (k n)
    rintro _ ⟨x,hx,rfl⟩
    have sub : (Subtype.val : V → X) '' interior (K (n+1)) ⊆ F (n+1) :=
      image_mono interior_subset
    obtain ⟨W,b,m,s⟩ := refine _ (sub.trans (inV _)) (v.isOpenMap_subtypeVal _ isOpen_interior)
      _ ⟨x,K.subset_interior_succ n hx,rfl⟩
    exact ⟨W,b,m,s.trans sub⟩
  choose s o p low high using next
  have cover : V = ⋃ n, s n := by
    refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun n => (high n).trans (inV _))
    obtain ⟨n,hn⟩ := K.exists_mem ⟨x,hx⟩
    exact mem_iUnion.mpr ⟨n,low n ⟨⟨x,hx⟩,hn,rfl⟩⟩
  exact cover.symm ▸ h.limit s o (fun n => (closure_minimal (high n) (k _).isClosed).trans (low _)) p

end Germ
end
noncomputable section
namespace Germ
open Set TopologicalSpace Metric

def interval {a b : ℝ} (h : a < b) : Ioo a b ≃ₜ ℝ := by
  let e := OpenPartialHomeomorph.univBall (E := ℝ) ((a+b)/2) ((b-a)/2)
  have he : e.target = Ioo a b := by
    rw [show e.target = ball ((a+b)/2) ((b-a)/2) from
      OpenPartialHomeomorph.univBall_target _ (by linarith),Real.ball_eq_Ioo]
    congr 1 <;> ring
  exact (Homeomorph.setCongr he.symm).trans (e.toHomeomorphSourceTarget.symm.trans
    ((Homeomorph.setCongr (OpenPartialHomeomorph.univBall_source _ _)).trans (Homeomorph.Set.univ ℝ)))

variable {I : Type}
def box (a b : I → ℝ) := univ.pi fun i => Ioo (a i) (b i)

lemma box_inter (a b c d : I → ℝ) : box a b ∩ box c d = box (a ⊔ c) (b ⊓ d) := by
  simp only [box,← pi_inter_distrib,Ioo_inter_Ioo,Pi.sup_apply,Pi.inf_apply]

lemma box_open [Finite I] (a b : I → ℝ) : IsOpen (box a b) :=
  isOpen_set_pi (finite_univ) fun _ _ => isOpen_Ioo

def box_homeo {a b : I → ℝ} (h : (box a b).Nonempty) : box a b ≃ₜ (I → ℝ) :=
  let f : (box a b) ≃ₜ ((i : I) → Ioo (a i) (b i)) :=
    { toFun := fun x i => ⟨x.val i,mem_univ_pi.mp x.property i⟩
      invFun := fun x => ⟨fun i => x i,mem_univ_pi.mpr fun i => (x i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_pi fun i =>
        ((continuous_apply i).comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := (continuous_pi fun i =>
        continuous_subtypeVal.comp (continuous_apply i)).subtype_mk _ }
  f.trans (Homeomorph.piCongrRight fun i => interval (by
    obtain ⟨x,hx⟩ := h
    exact lt_trans (mem_univ_pi.mp hx i).1 (mem_univ_pi.mp hx i).2))

lemma box_nhd [Fintype I] {U : Set (I → ℝ)} (o : IsOpen U) {x} (hx : x ∈ U) :
    ∃ a b, x ∈ box a b ∧ box a b ⊆ U := by
  obtain ⟨r,hr,s⟩ := Metric.isOpen_iff.mp o x hx
  have t : ball x r = box (fun i => x i-r) (fun i => x i+r) := by
    simp only [ball_pi x hr,Real.ball_eq_Ioo,box]
  exact ⟨_,_,t ▸ Metric.mem_ball_self hr,t ▸ s⟩

variable {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] {P : Set X → Prop}

lemma Rules.chart [Fintype I] (h : Rules P)
    (onBox : ∀ U : Set X, IsOpen U → (U ≃ₜ (I → ℝ)) → P U)
    (e : OpenPartialHomeomorph X (I → ℝ)) {V : Set X} (v : IsOpen V) (inc : V ⊆ e.source) :
    P V := by
  let B (W : Set X) := ∃ a b, box a b ⊆ e.target ∧ W = e.source ∩ e ⁻¹' box a b
  have op : ∀ W, B W → IsOpen W := by
    rintro _ ⟨a,b,_,rfl⟩
    exact e.isOpen_inter_preimage (box_open a b)
  refine h.basis op ?_ ?_ v ?_
  · rintro _ ⟨a,b,t,rfl⟩
    rcases (box a b).eq_empty_or_nonempty with k|k
    · simpa [k] using h.bot
    let f := e.symm.restrOpen (box a b) (box_open a b)
    have s : f.source = box a b := inter_eq_self_of_subset_right t
    have w : f.target = e.source ∩ e ⁻¹' box a b := rfl
    exact onBox _ (e.isOpen_inter_preimage (box_open a b))
      ((Homeomorph.setCongr w.symm).trans (f.toHomeomorphSourceTarget.symm.trans
        ((Homeomorph.setCongr s).trans (box_homeo k))))
  · rintro _ _ ⟨a,b,t,rfl⟩ ⟨c,d,_,rfl⟩
    refine ⟨_,_,(box_inter a b c d) ▸ (inter_subset_left.trans t),?_⟩
    rw [← box_inter,preimage_inter]
    exact inter_inter_inter_comm _ _ _ _ |>.trans (by rw [inter_self])
  · intro O s o x hx
    have hx' := inc (s hx)
    have m : e x ∈ e.target ∩ e.symm ⁻¹' O :=
      ⟨e.map_source hx',by simpa only [mem_preimage,e.left_inv hx'] using hx⟩
    obtain ⟨a,b,k,t⟩ := box_nhd (e.symm.isOpen_inter_preimage o) m
    refine ⟨_,⟨a,b,t.trans inter_subset_left,rfl⟩,⟨hx',k⟩,?_⟩
    rintro y ⟨hy,hy'⟩
    simpa only [mem_preimage,e.left_inv hy] using (t hy').2

lemma Rules.all {E : Type} [TopologicalSpace E] [ChartedSpace E X] [Fintype I]
    (h : Rules P) (m : E ≃ₜ (I → ℝ))
    (onEuclid : ∀ U : Set X, IsOpen U → (U ≃ₜ E) → P U) {V : Set X} (o : IsOpen V) :
    P V := by
  let B (W : Set X) := IsOpen W ∧ ∃ x : X, W ⊆ (chartAt E x).source
  refine h.basis (B := B) (fun _ b => b.1) ?_ ?_ o ?_
  · rintro W ⟨w,x,hx⟩
    exact h.chart (fun U u e => onEuclid U u (e.trans m.symm))
      ((chartAt E x).transHomeomorph m) w hx
  · rintro U W ⟨u,x,hx⟩ ⟨w,_⟩
    exact ⟨u.inter w,x,inter_subset_left.trans hx⟩
  · intro O _ a x hx
    exact ⟨_,⟨a.inter (chartAt E x).open_source,x,inter_subset_right⟩,
      ⟨hx,mem_chart_source E x⟩,inter_subset_left⟩

end Germ
end
noncomputable section
namespace Germ
open Set Topology Filter CategoryTheory AlgebraicTopology Simplicial
abbrev Atom (K : SSet.{0}) := Σ n : ℕ, K _⦋n⦌
abbrev All (K : SSet.{0}) := Atom K → ℚ
abbrev At (K : SSet.{0}) (n : ℕ) := K _⦋n⦌ → ℚ

variable {K L : SSet.{0}} {n : ℕ}

def cut (n : ℕ) : All K →ₗ[ℚ] At K n where
  toFun x z := x ⟨n,z⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def cob : At K n →ₗ[ℚ] At K (n+1) where
  toFun a z := ∑ i : Fin (n+2), (-1:ℚ)^i.val * a (K.δ i z)
  map_add' a b := by ext; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c a := by
    ext
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

def d : All K →ₗ[ℚ] All K where
  toFun x
    | ⟨0,_⟩ => 0
    | ⟨n+1,z⟩ => cob (cut n x) z
  map_add' x y := by
    funext ⟨n,z⟩
    cases n <;> simp
  map_smul' c x := by
    funext ⟨n,z⟩
    cases n <;> simp

lemma cut_d (x : All K) (n : ℕ) : cut (n+1) (d x) = cob (cut n x) := rfl

def pull (f : K ⟶ L) : All L →ₗ[ℚ] All K where
  toFun x z := x ⟨z.1,f.app _ z.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma d_pull (f : K ⟶ L) (x : All L) : d (pull f x) = pull f (d x) := by
  funext ⟨n,z⟩
  cases n with
  | zero => rfl
  | succ n =>
    change cob (cut n (pull f x)) z = cob (cut n x) (f.app _ z)
    simp only [cob,cut,pull,LinearMap.coe_mk,AddHom.coe_mk,SSet.δ_naturality_apply]

abbrev space (X : Type) [TopologicalSpace X] := TopCat.toSSet.obj (TopCat.of X)
variable {X : Type} [TopologicalSpace X]

def foot (z : Atom (space X)) : Set X := range ((TopCat.of X).toSSetObjEquiv _ z.2)

lemma nonempty (z : Atom (space X)) : (foot z).Nonempty := by
  rcases z with ⟨n,z⟩

  exact range_nonempty _

lemma face {m : ℕ} (i : Fin (m+2)) (z : space X _⦋m+1⦌) :
    foot ⟨m,(space X).δ i z⟩ ⊆ foot ⟨m+1,z⟩ := by
  rintro _ ⟨u,rfl⟩
  exact ⟨((SimplexCategory.toTop.{0}.map (SimplexCategory.δ i)) (ULift.up u)).down,rfl⟩

lemma stable (U : Set X) (x : All (space X)) (h : x ∈ off foot U) :
    d x ∈ off foot U := by
  intro p hp
  obtain ⟨V,m,t⟩ := h p hp
  refine ⟨V,m,?_⟩
  rintro ⟨n,z⟩ k
  cases n with
  | zero => rfl
  | succ n =>
    change ∑ i : Fin (n+2), (-1:ℚ)^i.val * x ⟨n,(space X).δ i z⟩ = 0
    exact Finset.sum_eq_zero fun i _ => mul_eq_zero.mpr (.inr (t _ ((face i z).trans k)))

end Germ
end
noncomputable section
namespace Germ
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Simplicial HomologicalComplex
abbrev RatM := ModuleCat.of ℚ ℚ
abbrev Cx (K : SSet.{0}) := K.chainComplex RatM
variable {K L : SSet.{0}} {n : ℕ}

def ev (a : At K n) : (Cx K).X n ⟶ RatM :=
  Sigma.desc fun z : K _⦋n⦌ => a z • 𝟙 RatM

lemma ιev (a : At K n) (z : K _⦋n⦌) :
    K.ιChainComplex z ≫ ev a = a z • 𝟙 RatM :=
  Sigma.ι_comp_desc (f := fun _ : K _⦋n⦌ => RatM) _ z

lemma ev_zero : ev (0 : At K n) = 0 := by
  apply SSet.chainComplex_hom_ext
  intro z
  rw [ιev,Limits.comp_zero,Pi.zero_apply,zero_smul]

lemma ev_inj : Function.Injective (ev (K := K) (n := n)) := by
  intro a b h
  funext z
  have e : a z • 𝟙 RatM = b z • 𝟙 RatM := by rw [← ιev,h,ιev]
  have u := ConcreteCategory.congr_hom e (1:ℚ)
  change a z * 1 = b z * 1 at u
  simpa using u

lemma ev_cob (a : At K n) : ev (cob a) = (Cx K).d (n+1) n ≫ ev a := by
  apply SSet.chainComplex_hom_ext
  intro z
  rw [ιev,← Category.assoc,SSet.ιChainComplex_d,Preadditive.sum_comp]
  change (∑ i : Fin (n+2), (-1:ℚ)^i.val * a (K.δ i z)) • 𝟙 RatM = _
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Preadditive.zsmul_comp,ιev,mul_smul]
  norm_cast

lemma cob_sq (a : At K n) : cob (cob a) = 0 := by
  apply ev_inj
  rw [ev_zero,ev_cob,ev_cob,← Category.assoc,HomologicalComplex.d_comp_d,Limits.zero_comp]

lemma d_sq (x : All K) : d (d x) = 0 := by
  funext ⟨n,z⟩
  match n with
  | 0 => rfl
  | 1 =>
    change cob (0 : At K 0) z = 0
    rw [map_zero]; rfl
  | n + 2 => exact congrFun (cob_sq (cut n x)) z

end Germ
end
noncomputable section
namespace Germ
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Simplicial HomologicalComplex

lemma rat_injective : Injective RatM := by
  have := Module.injective_of_isSemisimpleRing ℚ ℚ
  exact Module.injective_object_of_injective_module ℚ ℚ

variable {K L : SSet.{0}} {n : ℕ}

lemma ev_surj (a : (Cx K).X n ⟶ RatM) : ∃ x : At K n, ev x = a := by
  refine ⟨fun z => (K.ιChainComplex z ≫ a).hom (1:ℚ),?_⟩
  apply SSet.chainComplex_hom_ext
  intro z
  rw [ιev]
  apply ModuleCat.hom_ext
  refine LinearMap.ext_ring (R := ℚ) ?_
  change (K.ιChainComplex z ≫ a).hom (1:ℚ) * 1 = _
  exact mul_one _

lemma ev_sub (a b : At K n) : ev (a-b) = ev a - ev b := by
  apply SSet.chainComplex_hom_ext
  intro z
  rw [ιev,Preadditive.comp_sub,ιev,ιev,Pi.sub_apply,sub_smul]

def res (f : K ⟶ L) : At L n →ₗ[ℚ] At K n where
  toFun a z := a (f.app _ z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma ev_res (f : K ⟶ L) (x : At L n) :
    ev (res f x) = (SSet.chainComplexMap f RatM).f n ≫ ev x := by
  apply SSet.chainComplex_hom_ext
  intro z
  rw [ιev,← Category.assoc,SSet.ι_chainComplexMap_f,ιev]
  rfl

lemma res_cob (f : K ⟶ L) (x : At L n) : res f (cob x) = cob (res f x) := by
  funext z
  simp only [cob,res,LinearMap.coe_mk,AddHom.coe_mk,SSet.δ_naturality_apply]

abbrev Period (K : SSet.{0}) (n : ℕ) := (Cx K).homology n ⟶ RatM

def reads (a : At K n) (p : Period K n) : Prop :=
  (Cx K).iCycles n ≫ ev a = (Cx K).homologyπ n ≫ p

lemma reads.closed {a : At K n} {p : Period K n} (h : reads a p) : cob a = 0 := by
  apply ev_inj
  rw [ev_cob,ev_zero,← toCycles_i,Category.assoc,show _ = _ from h,
    ← Category.assoc,toCycles_comp_homologyπ,Limits.zero_comp]

lemma reads.res {a : At L n} {p : Period L n} (h : reads a p) (f : K ⟶ L) :
    reads (Germ.res f a) (homologyMap (SSet.chainComplexMap f RatM) n ≫ p) := by
  unfold reads at *
  rw [ev_res,← Category.assoc,← cyclesMap_i,Category.assoc,h,← Category.assoc,
    ← homologyπ_naturality,Category.assoc]

lemma reads.exists_of_closed (a : At K n) (h : cob a = 0) : ∃ p, reads a p := by
  obtain ⟨p,e⟩ := CokernelCofork.IsColimit.desc'
    ((Cx K).homologyIsCokernel (n+1) n (by simp)) ((Cx K).iCycles n ≫ ev a)
    (by rw [← Category.assoc,toCycles_i,← ev_cob,h,ev_zero])
  exact ⟨p,e.symm⟩

lemma reads.realize (p : Period K n) : ∃ a, reads a p := by
  have := rat_injective
  obtain ⟨a,e⟩ := ev_surj (Injective.factorThru ((Cx K).homologyπ n ≫ p) ((Cx K).iCycles n))
  exact ⟨a,by unfold reads; rw [e,Injective.comp_factorThru]⟩

lemma reads.zero {a : At K 0} (h : reads a 0) : a = 0 := by
  apply ev_inj
  unfold reads at h
  rw [ev_zero,← cancel_epi ((Cx K).iCycles 0),h,Limits.comp_zero,Limits.comp_zero]

lemma reads.exact {a : At K (n+1)} (h : reads a 0) : ∃ b, cob b = a := by
  have := rat_injective
  have ex : (ShortComplex.mk _ _ ((Cx K).iCycles_d (n+1) n)).Exact :=
    ShortComplex.exact_of_f_is_kernel _ ((Cx K).cyclesIsKernel (n+1) n (ChainComplex.next_nat_succ n))
  have t : (Cx K).iCycles (n+1) ≫ ev a = 0 := h.trans (Limits.comp_zero)
  obtain ⟨b,e⟩ := ev_surj (ex.descToInjective (ev a) t)
  exact ⟨b,ev_inj (by rw [ev_cob,e]; exact ex.comp_descToInjective (ev a) t)⟩

end Germ
end
noncomputable section
namespace Germ
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Simplicial HomologicalComplex
variable {K L : SSet.{0}} {n : ℕ}

lemma reads.diff {a b : At K n} {p : Period K n} (h : reads a p) (k : reads b p) :
    reads (a-b) 0 := by
  unfold reads at *
  rw [ev_sub,Preadditive.comp_sub,h,k,sub_self,Limits.comp_zero]

lemma reads.unique {a : At K n} {p q : Period K n} (h : reads a p) (k : reads a q) : p = q :=
  (cancel_epi ((Cx K).homologyπ n)).mp (h.symm.trans k)

lemma reads.z : reads (0 : At K n) 0 := by
  unfold reads
  rw [ev_zero,Limits.comp_zero,Limits.comp_zero]

abbrev induced (f : K ⟶ L) (n : ℕ) := homologyMap (SSet.chainComplexMap f RatM) n

lemma extend_res (f : K ⟶ L) (inj : Function.Injective (f.app (Opposite.op ⦋n⦌)))
    (a : At K n) : ∃ b, res f b = a := by
  refine ⟨Function.extend (f.app _) a 0,?_⟩
  exact funext fun z => inj.extend_apply a _ z

lemma extend_closed (f : K ⟶ L) (inj : ∀ i, Function.Injective (f.app i))
    [IsIso (induced f n)] (a : At K n) (h : cob a = 0) :
    ∃ b, cob b = 0 ∧ res f b = a := by
  obtain ⟨p,e⟩ := reads.exists_of_closed a h
  obtain ⟨c,g⟩ := reads.realize (inv (induced f n) ≫ p)
  have z : reads (res f c) p := by
    have q := g.res f
    change reads _ (induced f n ≫ inv (induced f n) ≫ p) at q
    simpa only [IsIso.hom_inv_id_assoc] using q
  have r := z.diff e
  cases n with
  | zero => exact ⟨c,g.closed,sub_eq_zero.mp r.zero⟩
  | succ n =>
    obtain ⟨t,ht⟩ := r.exact
    obtain ⟨s,hs⟩ := extend_res f (inj _) t
    exact ⟨c - cob s,by rw [map_sub,g.closed,cob_sq,sub_zero],
      by rw [map_sub,res_cob,hs,ht,sub_sub_cancel]⟩

lemma rel_zero (f : K ⟶ L) [IsIso (induced f n)] (a : At L n)
    (h : cob a = 0) (r : res f a = 0) : reads a 0 := by
  obtain ⟨p,e⟩ := reads.exists_of_closed a h
  have g := e.res f
  rw [r] at g
  have z : induced f n ≫ p = 0 := g.unique reads.z
  have w : p = 0 := (cancel_epi (induced f n)).mp (by rw [z,Limits.comp_zero])
  exact w ▸ e

lemma rel_cob (f : K ⟶ L) (inj : ∀ i, Function.Injective (f.app i))
    [IsIso (induced f n)] [IsIso (induced f (n+1))] (a : At L (n+1)) (h : cob a = 0)
    (r : res f a = 0) : ∃ b, cob b = a ∧ res f b = 0 := by
  obtain ⟨b,e⟩ := (rel_zero f a h r).exact
  obtain ⟨c,j,k⟩ := extend_closed f inj (res f b) (by rw [← res_cob,e,r])
  exact ⟨b-c,by rw [map_sub,e,j,sub_zero],by rw [map_sub,k,sub_self]⟩

lemma rel_d (f : K ⟶ L) (inj : ∀ i, Function.Injective (f.app i))
    (iso : ∀ n, IsIso (induced f n)) (x : All L) (h : d x = 0) (r : pull f x = 0) :
    ∃ y, d y = x ∧ pull f y = 0 := by
  have hx (n : ℕ) : cob (cut n x) = 0 := by rw [← cut_d,h,map_zero]
  have rx (n : ℕ) : res f (cut n x) = 0 := by
    change cut n (pull f x) = 0
    rw [r,map_zero]
  have := iso
  choose b e z using fun n => rel_cob f inj _ (hx (n+1)) (rx _)
  refine ⟨fun v => b v.1 v.2,?_,?_⟩
  · funext ⟨n,w⟩
    cases n with
    | zero => exact congrFun (rel_zero f _ (hx 0) (rx _)).zero.symm w
    | succ n => exact congrFun (e n) w
  · funext ⟨n,w⟩
    exact congrFun (z n) w

end Germ
end
noncomputable section
namespace Germ
open Set Topology Filter CategoryTheory AlgebraicTopology Simplicial

variable {X : Type} [TopologicalSpace X]

lemma range_eq (z : Atom (space X)) :
    foot z = range ((TopCat.of X).toSSetObjEquiv _ z.2) := by
  rfl

lemma null_cover (x : All (space X)) (e : d x = 0)
    (U : X → Set X) (o : ∀ i, IsOpen (U i)) (m : ∀ i, i ∈ U i)
    (A : (space X).Subcomplex)
    (sub : ∀ a : Atom (space X), a.2 ∈ A.obj _ ↔ ∃ i, foot a ⊆ U i)
    (iso : ∀ n, IsIso (induced A.ι n))
    (t : ∀ i a, foot a ⊆ U i → x a = 0) :
    ∃ y ∈ off foot univ, x = d y := by
  have r : pull A.ι x = 0 := by
    funext ⟨n,v⟩
    obtain ⟨i,k⟩ := (sub ⟨n,v.val⟩).mp v.property
    exact t i _ k
  obtain ⟨y,j,b⟩ := rel_d A.ι (fun _ => Subtype.val_injective)
    iso x e r
  refine ⟨y,fun i _ => ?_,j.symm⟩
  exact ⟨U i,(o i).mem_nhds (m i),fun a k =>
    congrFun b ⟨a.1,⟨a.2,(sub a).mpr ⟨i,k⟩⟩⟩⟩

lemma small_iso {Y : TopCat.{0}} {I : Type} (U : I → Set Y)
    (o : ∀ i, IsOpen (U i)) (c : ⋃ i, U i = univ) (n : ℕ) :
    IsIso (induced (Y.smallSingSubcx U).ι n) :=
  TauCeti.isIso_homolMap_smallSingChainι (X := Y) RatM U o c n

lemma null_acyclic (x : All (space X)) (h : x ∈ off foot univ) (e : d x = 0) :
    ∃ y ∈ off foot univ, x = d y := by
  have z (i : X) : ∃ U, IsOpen U ∧ i ∈ U ∧ ∀ a, foot a ⊆ U → x a = 0 := by
    obtain ⟨W,w,s⟩ := h i trivial
    exact ⟨interior W,isOpen_interior,mem_interior_iff_mem_nhds.mpr w,
      fun a k => s a (k.trans interior_subset)⟩
  choose U o m t using z
  have c : ⋃ i, U i = univ := eq_univ_of_forall fun i => mem_iUnion.mpr ⟨i,m i⟩
  let A := (TopCat.of X).smallSingSubcx U
  have sub (a : Atom (space X)) :
      a.2 ∈ A.obj _ ↔ ∃ i, foot a ⊆ U i := by rw [range_eq]; rfl
  exact null_cover x e U o m A sub (small_iso (Y := TopCat.of X) U o c) t

end Germ
end
noncomputable section
namespace Germ
open CategoryTheory AlgebraicTopology Simplicial
variable {K : SSet.{0}}

def pair4 (a b : All K) (z : K _⦋4⦌) : ℚ :=
  -(cut 0 a (K.δ 1 (K.δ 2 (K.δ 3 (K.δ 4 z)))) * cut 4 b z) -
    cut 1 a (K.δ 2 (K.δ 3 (K.δ 4 z))) * cut 3 b (K.δ 0 z) +
    cut 2 a (K.δ 3 (K.δ 4 z)) * cut 2 b (K.δ 0 (K.δ 0 z)) +
    cut 3 a (K.δ 4 z) * cut 1 b (K.δ 0 (K.δ 0 (K.δ 0 z))) -
    cut 4 a z * cut 0 b (K.δ 0 (K.δ 0 (K.δ 0 (K.δ 0 z))))

def pair3 (a b : All K) (z : K _⦋3⦌) : ℚ :=
  -(cut 0 a (K.δ 1 (K.δ 2 (K.δ 3 z))) * cut 3 b z) +
    cut 1 a (K.δ 2 (K.δ 3 z)) * cut 2 b (K.δ 0 z) +
    cut 2 a (K.δ 3 z) * cut 1 b (K.δ 0 (K.δ 0 z)) -
    cut 3 a z * cut 0 b (K.δ 0 (K.δ 0 (K.δ 0 z)))

lemma cut0_d (a : All K) : cut 0 (d a) = 0 := rfl

lemma leibniz (a b : All K) (z : K _⦋4⦌) :
    pair4 (d a) b z + pair4 a (d b) z = cob (pair3 a b) z := by
  simp only [pair4,cut0_d,cut_d,cob,LinearMap.coe_mk,AddHom.coe_mk,Pi.zero_apply,
    zero_mul,mul_zero,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,Fin.val_zero,
    Fin.val_succ,pow_zero,pow_succ,neg_mul,one_mul,mul_neg,mul_one,add_zero,pair3]
  simp (disch := decide) only [SSet.δ_comp_δ'_apply]
  ring!

end Germ
end
noncomputable section
namespace Germ
open CategoryTheory Module AlgebraicTopology Simplicial
variable {K L : SSet.{0}}

def cup : All K →ₗ[ℚ] All K →ₗ[ℚ] At K 4 := by
  refine LinearMap.mk₂ ℚ pair4 ?_ ?_ ?_ ?_
  all_goals
    intros
    funext z
    simp only [pair4,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring

lemma cup_nat (f : K ⟶ L) (x y : All L) (z : K _⦋4⦌) :
    pair4 (pull f x) (pull f y) z = pair4 x y (f.app _ z) := by
  simp only [pair4,pull,cut,LinearMap.coe_mk,AddHom.coe_mk,SSet.δ_naturality_apply]

variable (w : Dual ℚ (At K 4))

def eval4 : All K →ₗ[ℚ] Dual ℚ (All K) :=
  (LinearMap.llcomp ℚ _ _ _ w).comp cup

def pairing : All K →ₗ[ℚ] Dual ℚ (All K) :=
  (2:ℚ)⁻¹ • (eval4 w + (eval4 w).flip)

lemma eval4_skew (dw : ∀ a : At K 3, w (cob a) = 0) (a b : All K) :
    eval4 w (d a) b + eval4 w a (d b) = 0 := by
  change w (pair4 (d a) b) + w (pair4 a (d b)) = _
  rw [← map_add,show pair4 (d a) b + pair4 a (d b) = cob (pair3 a b) from
    funext (leibniz a b),dw]

lemma pair_eq (a b : All K) :
    pairing w a b = (2:ℚ)⁻¹ * (eval4 w a b + eval4 w b a) := rfl

lemma pair_symm (a b : All K) : pairing w a b = pairing w b a := by
  rw [pair_eq,pair_eq,add_comm]

lemma pair_skew (dw : ∀ a : At K 3, w (cob a) = 0) (a b : All K) :
    pairing w (d a) b + pairing w a (d b) = 0 := by
  rw [pair_eq,pair_eq]
  linarith only [eval4_skew w dw a b,eval4_skew w dw b a]

def one (K : SSet.{0}) : All K := fun z => if z.1 = 0 then 1 else 0

lemma d_one : d (one K) = 0 := by
  funext ⟨n,z⟩
  match n with
  | 0 => rfl
  | 1 =>
    change cob (fun _ : K _⦋0⦌ => 1) z = 0
    norm_num [cob,Fin.sum_univ_succ]
  | n+2 =>
    change cob (0 : At K (n+1)) z = 0
    rw [map_zero]; rfl

lemma pair_one (x : All K) : pairing w (one K) x = -w (cut 4 x) := by
  have a : pair4 (one K) x = -cut 4 x := by funext z; simp [pair4,cut,one]
  have b : pair4 x (one K) = -cut 4 x := by funext z; simp [pair4,cut,one]
  rw [pair_eq]
  change (2:ℚ)⁻¹ * (w (pair4 (one K) x) + w (pair4 x (one K))) = _
  rw [a,b,map_neg]
  ring

end Germ
end
noncomputable section
namespace Germ
open Set Filter Topology CategoryTheory AlgebraicTopology Simplicial Module
variable {X : Type} [TopologicalSpace X]

def near (a : All (space X)) (U : Set X) := ∀ z, foot z ⊆ U → a z = 0
lemma near_face (a : All (space X)) (U : Set X) (h : near a U)
    {n : ℕ} (z : space X _⦋n⦌) (hz : foot ⟨n,z⟩ ⊆ U) : cut n a z = 0 := h _ hz

lemma pair_zero (a b : All (space X)) {U : Set X} (h : near a U ∨ near b U)
    (z : space X _⦋4⦌) (s : foot ⟨4,z⟩ ⊆ U) : pair4 a b z = 0 := by
  have u {n : ℕ} (i : Fin (n+2)) (v : space X _⦋n+1⦌) (t : foot ⟨n+1,v⟩ ⊆ U) :=
    (face i v).trans t
  unfold pair4
  rcases h with h|h
  · have t := u 4 z s
    have k := u 3 _ t
    have l := u 2 _ k
    have g := @near_face X _ a U h
    simp [g _ s,g _ t,g _ k,g _ l,g _ (u 1 _ l)]
  · have t := u 0 z s
    have k := u 0 _ t
    have l := u 0 _ k
    have g := @near_face X _ b U h
    simp [g _ s,g _ t,g _ k,g _ l,g _ (u 0 _ l)]

def small {n : ℕ} (a : At (space X) n) : Prop :=
  ∀ x : X, ∃ U ∈ 𝓝 x, ∀ z, foot ⟨n,z⟩ ⊆ U → a z = 0

lemma pair_small (a b : All (space X)) (U : Set X)
    (h : a ∈ off foot U) (k : b ∈ off foot Uᶜ) : small (pair4 a b) := by
  intro x
  by_cases m : x ∈ U
  · obtain ⟨W,e,i⟩ := h x m
    exact ⟨W,e,pair_zero a b (Or.inl i)⟩
  · obtain ⟨W,e,i⟩ := k x m
    exact ⟨W,e,pair_zero a b (Or.inr i)⟩

lemma pair_local (w : Dual ℚ (At (space X) 4)) (v : ∀ a, small a → w a = 0)
    (U : Set X) (a : All (space X)) (h : a ∈ off foot U)
    (b : All (space X)) (k : b ∈ off foot Uᶜ) : pairing w a b = 0 := by
  rw [pair_eq]
  change (2:ℚ)⁻¹ * (w (pair4 a b) + w (pair4 b a)) = _
  rw [v _ (pair_small _ _ _ h k),v _ (pair_small _ _ _ k (by rwa [compl_compl])),add_zero,mul_zero]

end Germ
end
noncomputable section
namespace Germ
open Set Topology Filter CategoryTheory AlgebraicTopology Simplicial
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

abbrev Co (X : Type) [TopologicalSpace X] := All (space X)
abbrev simplex (f : C(X,Y)) : space X ⟶ space Y := TopCat.toSSet.map (TopCat.ofHom f)
abbrev back (f : C(X,Y)) := pull (simplex f)
def push (f : C(X,Y)) (a : Atom (space X)) : Atom (space Y) :=
  ⟨a.1,(simplex f).app _ a.2⟩

lemma push_app (f : C(X,Y)) (x : Co Y) (s : Atom (space X)) :
    back f x s = x (push f s) := rfl

lemma back_comp (g : C(Y,Z)) (f : C(X,Y)) (x : Co Z) :
    back (g.comp f) x = back f (back g x) := rfl

lemma push_foot (f : C(X,Y)) (s : Atom (space X)) : foot (push f s) = f '' foot s :=
  range_comp (f : X → Y) (((TopCat.of X).toSSetObjEquiv _ s.2) : _ → X)

lemma push_inj {f : C(X,Y)} (h : Function.Injective f) : Function.Injective (push f) := by
  rintro ⟨n,s⟩ ⟨m,t⟩ e
  have w : n = m := congrArg Sigma.fst e
  subst m
  have eq : (simplex f).app _ s = (simplex f).app _ t := eq_of_heq (Sigma.mk.inj e).2
  congr 1
  apply ((TopCat.of X).toSSetObjEquiv _).injective
  ext z
  exact h (congrArg (fun v => (TopCat.of Y).toSSetObjEquiv _ v z) eq)

lemma back_surj {f : C(X,Y)} (h : Function.Injective f) : Function.Surjective (back f) := by
  intro x
  exact ⟨Function.extend (push f) x 0,funext fun s => (push_inj h).extend_apply x _ s⟩

lemma in_image {f : C(X,Y)} (h : IsOpenEmbedding f)
    (s : Atom (space Y)) (sub : foot s ⊆ range f) : ∃ t, push f t = s := by
  rcases s with ⟨n,s⟩
  let a := (TopCat.of Y).toSSetObjEquiv _ s
  let e := h.toIsEmbedding.toHomeomorph
  let b : C(Convexity.StdSimplex ℝ (Fin (n+1)),range f) :=
    ⟨fun z => ⟨a z,sub ⟨z,rfl⟩⟩,a.continuous.subtype_mk _⟩
  let t := (⟨e.symm,e.symm.continuous⟩ : C(range f,X)).comp b
  refine ⟨⟨n,((TopCat.of X).toSSetObjEquiv _).symm t⟩,?_⟩
  apply congrArg (Sigma.mk n)
  apply ((TopCat.of Y).toSSetObjEquiv _).injective
  ext u
  exact congrArg Subtype.val (e.apply_symm_apply (b u))

def supp (a : Co X) := {p | ¬ ∀ᶠ s in micro foot p, a s = 0}

lemma supp_closed (a : Co X) : IsClosed (supp a) :=
  (open_micro foot (fun s => a s = 0)).isClosed_compl

lemma supp_sub {a : Co X} {U : Set X} : supp a ⊆ U ↔ a ∈ off foot Uᶜ := by
  classical
  exact ⟨fun h p hp => by_contra fun c => hp (h c),
    fun h p hp => by_contra fun c => hp (h p c)⟩

lemma supp_back {f : C(X,Y)} (h : IsOpenEmbedding f) (a : Co Y) :
    supp (back f a) = f ⁻¹' supp a := by
  ext p
  apply not_congr
  constructor
  · rintro ⟨U,v,w⟩
    refine ⟨f '' U,h.isOpenMap.image_mem_nhds v,fun s e => ?_⟩
    obtain ⟨t,rfl⟩ := in_image h s (e.trans (image_subset_range _ _))
    rw [push_foot] at e
    exact w t ((image_subset_image_iff h.injective).mp e)
  · rintro ⟨U,v,w⟩
    refine ⟨f ⁻¹' U,f.continuous.continuousAt v,fun t e => ?_⟩
    exact w (push f t) (by rw [push_foot]; exact image_subset_iff.mpr e)

end Germ
end
noncomputable section
namespace Germ
open Set Topology Filter
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {f : C(X,Y)} {a b : Co X}

lemma supp_add (x y : Co X) : supp (x+y) ⊆ supp x ∪ supp y := by
  rw [supp_sub,compl_union]
  exact Submodule.add_mem _ (off_le _ inter_subset_left (supp_sub.mp (Subset.refl _)))
    (off_le _ inter_subset_right (supp_sub.mp (Subset.refl _)))

lemma supp_diff (x y : Co X) : supp (x-y) ⊆ supp x ∪ supp y := by
  rw [supp_sub,compl_union]
  exact Submodule.sub_mem _ (off_le _ inter_subset_left (supp_sub.mp (Subset.refl _)))
    (off_le _ inter_subset_right (supp_sub.mp (Subset.refl _)))

lemma supp_d (x : Co X) : supp (d x) ⊆ supp x :=
  supp_sub.mpr (stable _ _ (supp_sub.mp (Subset.refl _)))

lemma supp_null : supp a = ∅ ↔ a ∈ off foot univ := by
  rw [← subset_empty_iff,supp_sub,compl_empty]

lemma supp_same (h : a - b ∈ off foot univ) : supp a = supp b := by
  have e := supp_null.mpr h
  refine Subset.antisymm ?_ ?_
  · simpa only [sub_add_cancel,e,empty_union] using supp_add (a-b) b
  · simpa only [sub_sub_cancel,e,union_empty] using supp_diff a (a-b)

lemma range_null (h : IsOpenEmbedding f) {x : Co Y} :
    back f x ∈ off foot univ ↔ x ∈ off foot (range f) := by
  rw [← supp_null,supp_back h,← compl_compl (range f),← supp_sub]
  exact ⟨fun empty p h₁ ⟨t,e⟩ => (notMem_empty t) (by rw [← empty,mem_preimage,e]; exact h₁),
    fun s => eq_empty_of_forall_notMem fun t u => s u (mem_range_self _)⟩

lemma cutoff (x : Co Y) (U : Set Y) :
    ∃ y, supp y ⊆ closure U ∧ y - x ∈ off foot (interior U) ∧
      (∀ s, y s = x s ∨ y s = 0) := by
  classical
  let y : Co Y := fun s => if foot s ⊆ U then x s else 0
  refine ⟨y,supp_sub.mpr ?_,?_,fun s => by unfold y; split <;> simp⟩
  · intro p hp
    filter_upwards [micro_set foot (isClosed_closure.isOpen_compl.mem_nhds hp)] with s hs
    obtain ⟨q,hq⟩ := nonempty s
    exact ite_eq_right fun e => hs hq (subset_closure (e hq))
  · intro p hp
    filter_upwards [micro_set foot (mem_interior_iff_mem_nhds.mp hp)] with s hs
    simp [y,hs]

lemma pushable [RegularSpace Y] (h : IsOpenEmbedding f) (x : Co X) (k : IsCompact (supp x)) :
    ∃ y, supp y = f '' supp x ∧ back f y - x ∈ off foot univ := by
  obtain ⟨V,o,t,v⟩ := (k.image f.continuous).exists_isOpen_closure_subset
    (h.isOpen_range.mem_nhdsSet.mpr (image_subset_range _ _))
  obtain ⟨z,e⟩ := back_surj h.injective x
  obtain ⟨y,s,r,i⟩ := cutoff z V
  have q : back f y - x ∈ off foot univ := by
    intro p _
    by_cases u : p ∈ supp x
    · have m := r (f p) (o.interior_eq.symm ▸ t (mem_image_of_mem f u))
      obtain ⟨W,m,w⟩ := m
      refine ⟨f ⁻¹' W,f.continuous.continuousAt m,fun a ha => ?_⟩
      rw [← e]
      exact w (push f a) (by rw [push_foot]; exact image_subset_iff.mpr ha)
    · have l : ∀ᶠ a in micro foot p, x a = 0 := not_not.mp u
      filter_upwards [l] with a ha
      have j : z (push f a) = x a := congrFun e a
      change y (push f a) - x a = 0
      rcases i (push f a) with w|w <;> rw [w] <;> simp [j,ha]
  refine ⟨y,?_,q⟩
  rw [← supp_same q,supp_back h,image_preimage_eq_of_subset (s.trans v)]

lemma off_back {y : Co Y} (h : IsOpenEmbedding f) (k : y ∈ off foot univ) :
    back f y ∈ off foot univ :=
  (range_null h).2 (off_le foot (subset_univ _) k)

lemma from_back {x : Co Y} (h : IsOpenEmbedding f) (k : supp x ⊆ range f)
    (r : back f x ∈ off foot univ) : x ∈ off foot univ := by
  have e := supp_null.mpr r
  rw [supp_back h] at e
  rw [← supp_null,← image_preimage_eq_of_subset k,e,image_empty]

lemma supp_smul (a : Co X) (r : ℚ) : supp (r • a) ⊆ supp a :=
  supp_sub.mpr (Submodule.smul_mem _ _ (supp_sub.mp (Subset.refl _)))

lemma supp_correction {x : Co Y} (h : IsOpenEmbedding f) (s : supp x ⊆ range f)
    {z : Co X} (r : back f x - z ∈ off foot univ) (e : d z = 0) :
    d x ∈ off foot univ := by
  apply from_back h ((supp_d _).trans s)
  have a := stable _ _ r
  rw [map_sub,e,sub_zero,d_pull] at a
  exact a

lemma compact_back (h : IsOpenEmbedding f) {x : Co Y} (s : supp x ⊆ range f)
    (k : IsCompact (supp x)) : IsCompact (supp (back f x)) := by
  rw [supp_back h]
  exact h.isInducing.isCompact_preimage' k s

end Germ
end
noncomputable section
namespace Germ
open Set Topology Filter
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X,Y)}

lemma correct {x : Co X} (h : d x ∈ off foot univ) :
    ∃ y, d y = 0 ∧ supp y = supp x ∧ y-x ∈ off foot univ := by
  obtain ⟨u,k,j⟩ := null_acyclic (d x) h (d_sq _)
  have a : x-u-x ∈ off foot univ := by simpa using (off foot univ).neg_mem k
  exact ⟨x-u,by rw [map_sub,j,sub_self],supp_same a,a⟩

lemma closed_lift [RegularSpace Y] (h : IsOpenEmbedding f) {x : Co X}
    (k : IsCompact (supp x)) (e : d x = 0) :
    ∃ y, d y = 0 ∧ supp y = f '' supp x ∧ back f y - x ∈ off foot univ := by
  obtain ⟨a,s,r⟩ := pushable h x k
  obtain ⟨y,dy,t,q⟩ := correct (supp_correction h (by rw [s]; exact image_subset_range ..) r e)
  refine ⟨y,dy,t.trans s,?_⟩
  have g := off_back h q
  rw [map_sub] at g
  simpa only [sub_add_sub_cancel] using Submodule.add_mem _ g r

lemma lift_primitive [RegularSpace Y] (h : IsOpenEmbedding f) {x : Co Y}
    (e : d x = 0) (s : supp x ⊆ range f)
    {v : Co X} (k : IsCompact (supp v)) (p : back f x = d v) :
    ∃ u, x = d u ∧ supp u = f '' supp v := by
  obtain ⟨a,r,t⟩ := pushable h v k
  have a0 : d a - x ∈ off foot univ := by
    apply from_back h
    · apply (supp_diff _ _).trans
      exact union_subset ((supp_d _).trans (r ▸ image_subset_range ..)) s
    · have g := stable _ _ t
      rw [map_sub,d_pull] at g
      rw [map_sub,p]
      exact g
  obtain ⟨w,z,b⟩ := null_acyclic _ a0 (by rw [map_sub,d_sq,e,sub_zero])
  have w0 : a-w-a ∈ off foot univ := by simpa using (off foot univ).neg_mem z
  refine ⟨a-w,?_,(supp_same w0).trans r⟩
  rw [map_sub,← b,sub_sub_cancel]

lemma from_null {x y : Co X} (dx : d x = 0) (dy : d y = 0)
    (k : x - y ∈ off foot univ) : ∃ v, supp v = ∅ ∧ x = y + d v := by
  obtain ⟨v,a,b⟩ := null_acyclic _ k (by rw [map_sub,dx,dy,sub_zero])
  exact ⟨v,supp_null.mpr a,by rw [← b,add_sub_cancel]⟩

end Germ
end
noncomputable section
namespace Germ
open Set Topology Filter CategoryTheory Simplicial
variable {K : SSet.{0}} {X : Type} [TopologicalSpace X] {n : ℕ}

def only (a : At K n) : All K :=
  fun v => if e : v.1 = n then a (e ▸ v.2) else 0

lemma cut_only (a : At K n) : cut n (only a) = a := by
  funext z
  simp [only,cut]

lemma cut_other (a : At K n) {m} (h : m ≠ n) : cut m (only a) = 0 := by
  funext z
  simp [only,cut,h]

lemma d_only (a : At K n) : d (only a) = only (cob a) := by
  funext ⟨m,z⟩
  cases m with
  | zero => exact congrFun (cut_other (cob a) (Nat.zero_ne_add_one n)).symm z
  | succ m =>
    change cut (m+1) (d (only a)) z = cut (m+1) (only (cob a)) z
    by_cases e : m = n
    · subst m; rw [cut_d,cut_only,cut_only]
    · rw [cut_d,cut_other _ e,map_zero,cut_other _ (by omega)]

lemma only_zero : only (0 : At K n) = 0 := by
  funext z
  simp [only]

lemma only_cut (x : All K) (n : ℕ) (s : Atom K) :
    only (cut n x) s = if s.1 = n then x s else 0 := by
  rcases s with ⟨m,s⟩
  by_cases e : m = n
  · subst m; simp [only,cut]
  · simp [only,e]

lemma only_supp (x : Co X) (n : ℕ) : supp (only (cut n x)) ⊆ supp x := by
  refine supp_sub.mpr ?_
  intro p hp
  filter_upwards [not_not.mp hp] with s hs
  rw [only_cut,hs,ite_self]

lemma cob_cut {x : All K} (e : d x = 0) (n : ℕ) : cob (cut n x) = 0 := by
  rw [← cut_d,e,map_zero]

lemma exact_parts {x : All K} (z : cut 0 x = 0) (h : ∀ n, ∃ a, cob a = cut (n+1) x) :
    ∃ y, x = d y := by
  choose a j using h
  refine ⟨fun s => a s.1 s.2,?_⟩
  funext ⟨n,v⟩
  cases n with
  | zero => exact congrFun z v
  | succ n => exact congrFun (j n).symm v

end Germ
end
noncomputable section
namespace Germ
open Set Topology CategoryTheory CategoryTheory.Limits Simplicial Module
variable {K : SSet.{0}} {n : ℕ}

lemma reads.smul {a : At K n} {p : Period K n} (e : reads a p) (r : ℚ) :
    reads (r • a) (r • p) := by
  have em : ev (r • a) = r • ev a := by
    apply SSet.chainComplex_hom_ext
    intro z
    rw [ιev,Pi.smul_apply,Linear.comp_smul,ιev,smul_smul]
    rfl
  unfold reads at *
  rw [em,Linear.comp_smul,Linear.comp_smul,e]

lemma period_line (h : finrank ℚ ((Cx K).homology n) = 1)
    {p : Period K n} (hp : p ≠ 0) (q : Period K n) : ∃ r : ℚ, r • p = q := by
  have : FiniteDimensional ℚ ((Cx K).homology n) := .of_finrank_eq_succ h
  have eq : finrank ℚ (Dual ℚ ((Cx K).homology n)) = 1 := by
    rw [Subspace.dual_finrank_eq,h]
  have t : p.hom ≠ 0 := fun e => hp (ModuleCat.hom_ext e)
  obtain ⟨r,w⟩ := exists_smul_eq_of_finrank_eq_one eq t q.hom
  exact ⟨r,ModuleCat.hom_ext w⟩

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

lemma zero_part [PathConnectedSpace X] {a : Co X} (h : d a = 0) :
    ∃ r : ℚ, cut 0 a = r • cut 0 (one (space X)) := by
  obtain ⟨p,hp⟩ := reads.exists_of_closed _ (cob_cut (d_one (K := space X)) 0)
  have nz : p ≠ 0 := by
    intro k
    rw [k] at hp
    let x := Classical.arbitrary X
    have t := congrFun hp.zero ((TopCat.toSSetObj₀Equiv (X := TopCat.of X)).symm x)
    exact one_ne_zero (show (1 : ℚ) = 0 from t)
  have eq : finrank ℚ ((Cx (space X)).homology 0) = 1 :=
    (CapHomology.zeroIso (TopCat.of X)).toLinearEquiv.finrank_eq.trans (finrank_self ℚ)
  obtain ⟨q,hq⟩ := reads.exists_of_closed _ (cob_cut h 0)
  obtain ⟨r,rfl⟩ := period_line eq nz q
  exact ⟨r,sub_eq_zero.mp (hq.diff (hp.smul r)).zero⟩

lemma zero_positive {a : All K} (h : d a = 0) (n : ℕ)
    (z : IsZero ((Cx K).homology (n+1))) : ∃ y, cob y = cut (n+1) a := by
  obtain ⟨p,e⟩ := reads.exists_of_closed _ (cob_cut h (n+1))
  rw [z.eq_of_src p 0] at e
  exact e.exact

lemma affine [ContractibleSpace X] {a : Co X} (h : d a = 0) :
    ∃ r : ℚ, ∃ u, a - r • one (space X) = d u := by
  obtain ⟨r,q⟩ := zero_part h
  refine ⟨r,exact_parts (by rw [map_sub,map_smul,q,sub_self]) ?_⟩
  have e : d (a - r • one (space X)) = 0 := by rw [map_sub,map_smul,h,d_one,smul_zero,sub_zero]
  exact fun n => zero_positive e n (CapHomology.contractibleHomol CapHomology.Q X _ (Nat.succ_ne_zero n))

lemma ordinary {f : C(X,Y)} (j : IsOpenEmbedding f) [ContractibleSpace X]
    {a : Co Y} (e : d a ∈ off foot (range f)) :
    ∃ r : ℚ, ∃ u, a - r • one (space Y) - d u ∈ off foot (range f) := by
  have h : d (back f a) ∈ off foot univ := by rw [d_pull]; exact (range_null j).mpr e
  obtain ⟨y,k,_,m⟩ := correct h
  obtain ⟨r,u,p⟩ := affine k
  obtain ⟨v,t⟩ := back_surj j.injective u
  refine ⟨r,v,(range_null j).mp ?_⟩
  rw [map_sub,map_sub,map_smul,← d_pull,t,← p]
  change back f a - r • one (space X) - (y - r • one (space X)) ∈ _
  rw [sub_sub_sub_cancel_right]
  simpa only [neg_sub] using (off foot univ).neg_mem m

end Germ
end
noncomputable section
namespace Germ
open Set Topology CategoryTheory CategoryTheory.Limits Simplicial Module
open CapHomology CapHomology.SphereCuts

abbrev Ball := R 4
abbrev Sph := SphereCuts.unit (R 5)
def north : Sph := ⟨EuclideanSpace.single 0 1, by simp⟩
lemma step (i n : ℕ) [Fact (finrank ℝ (R (i+1)) = i+1)]
    (p : SphereCuts.unit (R (i+1))) (hn : n ≠ 0) :
    Nonempty ((chains (TopCat.of (SphereCuts.unit (R (i+1))))).homology (n+1) ≅
      (chains (TopCat.of (SphereCuts.unit (R i)))).homology n) :=
  ⟨Mesh.punctureShift i p n hn ≪≫ homologyIso (overlapEquiv i p) n⟩

def mid : SphereCuts.unit (R 4) := ⟨EuclideanSpace.single 0 1, by simp⟩

def shift4 (n : ℕ) (h : n ≠ 0) :
    (Cx (space Sph)).homology (n+3) ≅ (chains (TopCat.of S1)).homology n := by
  have : Fact (finrank ℝ (R 5) = 4+1) := ⟨by simp [R]⟩
  have : Fact (finrank ℝ (R 4) = 3+1) := ⟨by simp [R]⟩
  have : Fact (finrank ℝ (R 3) = 2+1) := ⟨by simp [R]⟩
  exact (step 4 (n+2) north (by omega)).some ≪≫ (step 3 (n+1) mid (by omega)).some ≪≫
    (step 2 n Mesh.twoPole h).some

lemma rank4 : finrank ℚ ((Cx (space Sph)).homology 4) = 1 :=
  (shift4 1 one_ne_zero).toLinearEquiv.finrank_eq.trans Mesh.circle_rank

lemma vanish4 (n : ℕ) (h : n+1 ≠ 4) : IsZero ((Cx (space Sph)).homology (n+1)) := by
  have : Fact (finrank ℝ (R 5) = 4+1) := ⟨by simp [R]⟩
  have : Fact (finrank ℝ (R 4) = 3+1) := ⟨by simp [R]⟩
  have : Fact (finrank ℝ (R 3) = 2+1) := ⟨by simp [R]⟩
  match n with
  | 0 => exact Mesh.first 4 north (by decide)
  | 1 => exact (Mesh.first 3 mid (by decide)).of_iso (step 4 1 north (by decide)).some
  | 2 =>
    exact (Mesh.first 2 Mesh.twoPole (by decide)).of_iso
      ((step 4 2 north (by decide)).some ≪≫ (step 3 1 mid (by decide)).some)
  | n+3 => exact (Chiral.Orient.circle_high n (by omega)).of_iso (shift4 (n+1) (by omega))

def chart (p : Sph) : ↥({p}ᶜ : Set Sph) ≃ₜ Ball := by
  have : Fact (finrank ℝ (R 5) = 4+1) := ⟨by simp [R]⟩
  exact SphereCuts.chart 4 p

lemma connected4 : PathConnectedSpace Sph :=
  isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere (Module.one_lt_rank_of_one_lt_finrank
      (show 1 < finrank ℝ (R 5) by simp [R])) (0 : R 5) (zero_le_one))

end Germ
end
noncomputable section
namespace Germ
open Set Topology CategoryTheory CategoryTheory.Limits Simplicial Module
variable {X : Type} [TopologicalSpace X]

def pt (p : X) : space X _⦋0⦌ :=
  ((TopCat.of X).toSSetObjEquiv _).symm (ContinuousMap.const _ p)

lemma at_zero [PathConnectedSpace X] {x : Co X} {p : X} (h : p ∉ supp x)
    (e : d x = 0) : cut 0 x = 0 := by
  obtain ⟨r,m⟩ := zero_part e
  obtain ⟨U,n,k⟩ := show ∀ᶠ s in micro foot p, x s = 0 from not_not.mp h
  have z : cut 0 x (pt p) = 0 := by
    apply k ⟨0,pt p⟩
    rintro _ ⟨u,rfl⟩
    simp only [pt,Equiv.apply_symm_apply]
    exact mem_of_mem_nhds n
  rw [m] at z
  change r * 1 = 0 at z
  rw [mul_one] at z
  rw [m,z,zero_smul]

lemma adjust {j : C(Ball,X)} (hj : IsOpenEmbedding j)
    (v : Co X) {p : X} (m : p ∈ range j) (z : p ∉ supp (d v)) :
    ∃ t, d v = d t ∧ p ∉ supp t := by
  obtain ⟨q,rfl⟩ := m
  let O := (supp (d v))ᶜ
  have o : IsOpen O := (supp_closed _).isOpen_compl
  obtain ⟨r,k,s⟩ := Metric.isOpen_iff.mp (o.preimage j.continuous) q z
  let U := Metric.ball q r
  have e : q ∈ U := Metric.mem_ball_self k
  have : ContractibleSpace ↥U := (convex_ball q r).contractibleSpace ⟨q,e⟩
  let i : C(U,X) := ⟨fun b => j b.1,j.continuous.comp continuous_subtypeVal⟩
  have hi : IsOpenEmbedding i := hj.comp Metric.isOpen_ball.isOpenEmbedding_subtypeVal
  have g : range i ⊆ O := by rintro _ ⟨u,rfl⟩; exact s u.property
  have l : d v ∈ off foot O := supp_sub.mp (Subset.refl _)
  obtain ⟨a,b,y⟩ := ordinary hi (off_le _ g l)
  refine ⟨v - a • one _ - d b,by rw [map_sub,map_sub,d_sq,map_smul,d_one,smul_zero,
    sub_zero,sub_zero],?_⟩
  exact fun h => h (y (j q) ⟨⟨q,e⟩,rfl⟩)

def away (q : Sph) : C(Ball,Sph) :=
  ⟨fun x => ((chart q).symm x).1,continuous_subtypeVal.comp (chart q).symm.continuous⟩

lemma away_open (q : Sph) : IsOpenEmbedding (away q) :=
  isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp (chart q).symm.isOpenEmbedding

lemma away_range (q : Sph) : range (away q) = {q}ᶜ := by
  have h : range (away q) =
      range ((Subtype.val : ↥({q}ᶜ : Set Sph) → Sph) ∘ (chart q).symm) := rfl
  rw [h,range_comp,(chart q).symm.surjective.range_eq,image_univ,Subtype.range_coe]

lemma point_rep {x : Co Sph} (e : d x = 0) (z : cut 0 x = 0) (p : Sph) :
    ∃ u, supp (x - d u) ⊆ {p} := by
  let a := back (away p) x
  have t : d a = 0 := by unfold a back; rw [d_pull,e,map_zero]
  have c : cut 0 a = 0 := by change res (simplex (away p)) (cut 0 x) = _; rw [z,map_zero]
  obtain ⟨b,j⟩ := exact_parts c fun i =>
    zero_positive t i (CapHomology.contractibleHomol CapHomology.Q Ball _ (Nat.succ_ne_zero i))
  obtain ⟨u,k⟩ := back_surj (away_open p).injective b
  refine ⟨u,?_⟩
  rw [supp_sub,← away_range p,← range_null (away_open p),map_sub,← d_pull,k]
  change a - d b ∈ _
  rw [j,sub_self]
  exact Submodule.zero_mem _

lemma adjust_sph (v : Co Sph) {p : Sph} (z : p ∉ supp (d v)) :
    ∃ t, d v = d t ∧ p ∉ supp t := by
  apply adjust (away_open (-p)) v _ z
  rw [away_range]
  exact (CapHomology.SphereCuts.opposite p).symm

end Germ
end
noncomputable section
namespace Germ
open Set Topology CategoryTheory CategoryTheory.Limits Simplicial Module
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A homogeneous representative in degree four supported at one point. -/

-- A closed degree-four cochain supported at a single point represents local data.
structure Spot (p : X) (g : Co X) : Prop where
  closed : d g = 0
  bound : supp g ⊆ {p}
  graded : only (cut 4 g) = g

lemma Spot.compact {p : X} {g : Co X} (h : Spot p g) : IsCompact (supp g) :=
  isCompact_singleton.of_isClosed_subset (supp_closed g) h.bound

lemma Spot.back {p : X} {f : C(X,Y)} (hf : IsOpenEmbedding f) {g : Co Y}
    (h : Spot (f p) g) : Spot p (Germ.back f g) := by
  constructor
  · rw [Germ.back,d_pull,h.closed,map_zero]
  · rw [supp_back hf]
    intro q hq
    exact hf.injective (h.bound hq)
  · funext s
    have e := congrFun h.graded (push f s)
    rw [only_cut] at e
    rw [only_cut,push_app]
    exact e

lemma grade_closed {y : Co Y} (e : d y = 0) : d (only (cut 4 y)) = 0 := by
  rw [d_only,cob_cut e,only_zero]

lemma spot_lift [RegularSpace Y] {p : X} {f : C(X,Y)} (hf : IsOpenEmbedding f)
    {g : Co X} (h : Spot p g) :
    ∃ y, Spot (f p) y ∧ back f y - g ∈ off foot univ := by
  obtain ⟨a,k,r,t⟩ := closed_lift hf h.compact h.closed
  have s : supp a ⊆ {f p} := by rw [r]; exact (image_mono h.bound).trans (image_singleton ..).subset
  refine ⟨only (cut 4 a), ⟨grade_closed k,(only_supp _ _).trans s,by rw [cut_only]⟩,?_⟩
  intro q _
  filter_upwards [t q trivial] with v hv
  have x := congrFun h.graded v
  rw [only_cut] at x
  rw [Pi.sub_apply,push_app,only_cut,show (push f v).1 = v.1 from rfl]
  have b : a (push f v) = g v := sub_eq_zero.mp hv
  rw [b,x,sub_self]

lemma affine_sphere (p : Sph) :
    ∃ g, Spot p g ∧ ∀ x : Co Sph, d x = 0 → cut 0 x = 0 →
      ∃ r : ℚ, ∃ v, x - r • g = d v := by
  let V := (Cx (space Sph)).homology 4
  let := (show FiniteDimensional ℚ V from .of_finrank_eq_succ rank4)
  let i := LinearEquiv.ofFinrankEq (R := ℚ) V ℚ (rank4.trans (finrank_self ℚ).symm)
  let q : Period (space Sph) 4 := ModuleCat.ofHom i.toLinearMap
  have nq : q ≠ 0 := by
    intro e
    have t : i (i.symm 1) = (0:ℚ) := ConcreteCategory.congr_hom e (i.symm 1)
    simp at t
  obtain ⟨a,ha⟩ := reads.realize q
  obtain ⟨u,h⟩ := point_rep (x := only a) (by rw [d_only,ha.closed,only_zero])
    (cut_other a (by decide)) p
  let b := only a - d u
  have z : d b = 0 := by unfold b; rw [map_sub,d_only,ha.closed,only_zero,d_sq,sub_zero]
  have hb : reads (cut 4 b) q := by
    change reads (cut 4 (only a - d u)) q
    rw [map_sub,cut_only,show cut 4 (d u) = cob (cut 3 u) from rfl]
    unfold reads at *
    rw [ev_sub,ev_cob,Preadditive.comp_sub,ha,← Category.assoc,HomologicalComplex.iCycles_d,
      Limits.zero_comp,sub_zero]
  let g := only (cut 4 b)
  have sg : Spot p g := ⟨grade_closed z,(only_supp _ _).trans h,by rw [show g = _ from rfl,cut_only]⟩
  refine ⟨g,sg,?_⟩
  intro x dx hx
  obtain ⟨w,hw⟩ := reads.exists_of_closed _ (cob_cut dx 4)
  obtain ⟨r,rfl⟩ := period_line rank4 nq w
  refine ⟨r,exact_parts ?_ ?_⟩
  · have zo : cut 0 g = 0 := cut_other _ (by decide)
    rw [map_sub,map_smul,hx,zo,smul_zero,sub_zero]
  intro n
  by_cases e : n+1 = 4
  · obtain rfl : n = 3 := by omega
    rw [map_sub,map_smul,show cut (3+1) g = cut 4 b from cut_only _]
    exact (hw.diff (hb.smul r)).exact
  · exact zero_positive (by rw [map_sub,map_smul,dx,sg.closed,smul_zero,sub_zero]) n (vanish4 n e)

end Germ
end
noncomputable section
namespace Germ
open Set Topology
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

lemma incl_away (p : Sph) (a : Ball) : away p a ≠ p := ((chart p).symm a).property

lemma ball_generator (p : Ball) :
    ∃ g, Spot p g ∧ ∀ x : Co Ball, d x = 0 → IsCompact (supp x) →
      ∃ r : ℚ, ∃ v, x - r • g = d v ∧ IsCompact (supp v) := by
  let j := away north
  have h : IsOpenEmbedding j := away_open _
  obtain ⟨g,k,z⟩ := affine_sphere (j p)
  refine ⟨_,k.back h,?_⟩
  intro x dx sx
  obtain ⟨a,da,t,y⟩ := closed_lift h sx dx
  have l : north ∉ supp a := by rw [t]; rintro ⟨q,_,e⟩; exact incl_away _ _ e
  have := connected4
  obtain ⟨r,v,b⟩ := z a da (at_zero l da)
  have c : north ∉ supp (d v) := by
    rw [← b]
    intro jv
    rcases supp_diff _ _ jv with i|i
    · exact l i
    · exact incl_away north p (show north = j p from k.bound (supp_smul _ _ i)).symm
  obtain ⟨u,q,m⟩ := adjust_sph v c
  have iu : supp u ⊆ range j := by
    rw [show j = away north from rfl, away_range]
    exact subset_compl_singleton_iff.mpr m
  have su := compact_back h iu (supp_closed u).isCompact
  obtain ⟨w,sw,e⟩ := from_null (x := back j a) (by rw [back,d_pull,da,map_zero]) dx y
  refine ⟨r,back j u - w,?_,su.of_isClosed_subset (supp_closed _) ?_⟩
  · have f := congrArg (back j) (b.trans q)
    rw [map_sub,map_smul,e,← d_pull] at f
    rw [map_sub,← f]
    abel
  · simpa only [sw,union_empty] using supp_diff (back j u) w

def Disk (U : Set X) : Prop := ∀ p ∈ U, ∃ g, Spot p g ∧
  ∀ x, d x = 0 → supp x ⊆ U → ∃ r : ℚ, ∃ v, x - r • g = d v ∧ supp v ⊆ U

lemma disk_image [LocallyCompactSpace X] [T2Space X] {j : C(Ball,X)} (h : IsOpenEmbedding j)
    (c : IsCompact (closure (range j))) :
    Disk (range j) := by
  rintro _ ⟨p,rfl⟩
  obtain ⟨g,t,a⟩ := ball_generator p
  obtain ⟨y,k,l⟩ := spot_lift h t
  refine ⟨y,k,?_⟩
  intro x dx sx
  have ky : supp y ⊆ range j := k.bound.trans (singleton_subset_iff.mpr (mem_range_self _))
  obtain ⟨r,v,e,w⟩ := a (back j x) (by rw [back,d_pull,dx,map_zero])
    (compact_back h sx (c.of_isClosed_subset (supp_closed x) (sx.trans subset_closure)))
  obtain ⟨u,su,m⟩ := from_null (x := back j y) (by rw [back,d_pull,k.closed,map_zero]) t.closed l
  have m' : back j (x-r • y) = d (v-r • u) := by
    rw [map_sub,map_smul,m,map_sub,map_smul,← e,smul_add]
    abel
  have z : IsCompact (supp (v-r • u)) := by
    apply w.of_isClosed_subset (supp_closed _)
    apply (supp_diff _ _).trans
    exact union_subset (Subset.refl _) ((supp_smul _ _).trans (by rw [su]; exact empty_subset _))
  have k' : supp (x-r • y) ⊆ range j :=
    (supp_diff _ _).trans (union_subset sx ((supp_smul _ _).trans ky))
  obtain ⟨b,hb,s⟩ := lift_primitive h
    (by rw [map_sub,map_smul,dx,k.closed,smul_zero,sub_zero]) k' z m'
  exact ⟨r,b,hb,by rw [s]; exact image_subset_range ..⟩

def inc {U : Set X} : C(U,X) := ⟨Subtype.val,continuous_subtypeVal⟩

lemma inc_range (U : Set X) : range (inc (U := U)) = U := Subtype.range_coe

lemma bounded_disk [LocallyCompactSpace X] [T2Space X] {U : Set X} (o : IsOpen U)
    (e : U ≃ₜ Ball) (c : IsCompact (closure U)) :
    Disk U := by
  let j : C(Ball,X) := ⟨fun p => (e.symm p).1,continuous_subtypeVal.comp e.symm.continuous⟩
  have h : IsOpenEmbedding j := o.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding
  have eq : range j = U := by
    change range ((Subtype.val : U → X) ∘ e.symm) = U
    rw [range_comp,e.symm.surjective.range_eq,image_univ,Subtype.range_coe]
  rw [← eq] at c ⊢
  exact disk_image h c

lemma disk [CompactSpace X] [T2Space X] {U : Set X} (o : IsOpen U) (e : U ≃ₜ Ball) :
    Disk U := bounded_disk o e isClosed_closure.isCompact

end Germ
end
noncomputable section
namespace Germ
open Set Topology Filter CategoryTheory Simplicial Module
variable {K : SSet.{0}} {X : Type} [TopologicalSpace X] {U V : Set X}

def proj (n : ℕ) : All K →ₗ[ℚ] All K where
  toFun x := only (cut n x)
  map_add' x y := by funext z; simp only [only_cut,Pi.add_apply]; split <;> simp
  map_smul' r x := by funext z; simp only [only_cut,Pi.smul_apply,RingHom.id_apply]; split <;> simp

lemma d_proj (n) (x : All K) : d (proj n x) = proj (n+1) (d x) := d_only _
lemma proj_closed {x : All K} (h : d x = 0) (n) : d (proj n x) = 0 := by
  rw [d_proj,h,map_zero]
lemma proj_idem (n) (x : All K) : proj n (proj n x) = proj n x := by
  change only (cut n (only (cut n x))) = _
  rw [cut_only]; rfl

def High (U : Set X) : Prop :=
  ∀ n : ℕ, 4 < n → ∀ x : Co X, d x = 0 → supp x ⊆ U → ∃ v, supp v ⊆ U ∧ proj n x = d v

lemma high_empty : High (∅ : Set X) := by
  intro n _ x k s
  obtain ⟨v,t,b⟩ := null_acyclic _ (supp_null.mp
    (subset_empty_iff.mp ((only_supp x n).trans s))) (proj_closed k n)
  exact ⟨v,(supp_null.mpr t).subset,b⟩

lemma high_disk (h : Disk U) : High U := by
  rcases U.eq_empty_or_nonempty with w|⟨p,m⟩
  · exact w.symm ▸ high_empty
  obtain ⟨g,t,r⟩ := h p m
  rintro (_|n) b x e k
  · omega
  obtain ⟨a,v,j,s⟩ := r x e k
  have z : proj (n+1) g = 0 := by
    change only (cut _ g) = _
    rw [← t.graded,cut_other _ (by omega),only_zero]
  refine ⟨proj n v,(only_supp _ _).trans s,?_⟩
  rw [d_proj,← j,map_sub,map_smul,z,smul_zero,sub_zero]

lemma split_base [CompletelyNormalSpace X] (o : IsOpen U) (p : IsOpen V)
    {x : Co X} (h : supp x ⊆ U ∪ V) :
    ∃ a b, supp a ⊆ U ∧ supp b ⊆ V ∧ x = a+b := by
  rw [supp_sub,split_compl _ nonempty o p] at h
  obtain ⟨a,i,b,j,e⟩ := Submodule.mem_sup.mp h
  exact ⟨a,b,supp_sub.mpr i,supp_sub.mpr j,e.symm⟩

lemma split_closed [CompletelyNormalSpace X] (o : IsOpen U) (p : IsOpen V)
    (k : High (U ∩ V)) (n : ℕ) (hn : 4 ≤ n) {x : Co X} (e : d x = 0) (s : supp x ⊆ U ∪ V) :
    ∃ a b, supp a ⊆ U ∧ supp b ⊆ V ∧ d a = 0 ∧ d b = 0 ∧ proj n x = a+b := by
  obtain ⟨a,b,u,v,rfl⟩ := split_base o p s
  rw [map_add,add_eq_zero_iff_eq_neg] at e
  have w : supp (d a) ⊆ V := by
    rw [e,supp_sub]
    exact Submodule.neg_mem _ (supp_sub.mp ((supp_d b).trans v))
  obtain ⟨t,i,q⟩ := k (n+1) (by omega) _ (d_sq a) (subset_inter ((supp_d _).trans u) w)
  refine ⟨proj n a - t,proj n b + t,?_,?_,?_,?_,?_⟩
  · exact (supp_diff _ _).trans (union_subset ((only_supp _ _).trans u) (i.trans inter_subset_left))
  · exact (supp_add _ _).trans (union_subset ((only_supp _ _).trans v) (i.trans inter_subset_right))
  · rw [map_sub,d_proj,q,sub_self]
  · rw [map_add,d_proj,← q,e,map_neg,add_neg_cancel]
  · rw [map_add]; abel

lemma proj_cut (n : ℕ) (x : All K) : cut n (proj n x) = cut n x := cut_only _

lemma high_rules [CompletelyNormalSpace X] [CompactSpace X] :
    Rules (High (X := X)) := by
  refine ⟨high_empty,?_,?_⟩
  · intro U V o p hu hv k n hn x dx sx
    obtain ⟨a,b,i,j,e,f,g⟩ := split_closed o p k n hn.le dx sx
    obtain ⟨t,l,m⟩ := hu n hn _ e i
    obtain ⟨u,r,s⟩ := hv n hn _ f j
    refine ⟨t+u,(supp_add _ _).trans (union_subset_union l r),?_⟩
    rw [← proj_idem n x,g,map_add,m,s,map_add]
  · intro s o c hs n hn x dx sx
    have m : Monotone s := monotone_nat_of_le_succ fun i => subset_closure.trans (c i)
    obtain ⟨i,t⟩ := (supp_closed x).isCompact.elim_directed_cover s o sx m.directed_le
    obtain ⟨y,u,v⟩ := hs i n hn _ dx t
    exact ⟨y,u.trans (subset_iUnion s i),v⟩

lemma manifold_induct {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E X] [T2Space X] [CompactSpace X]
    {P : Set X → Prop} (n : finrank ℝ E = 4)
    (h : ∀ [CompletelyNormalSpace X], Rules P)
    (p : ∀ U, IsOpen U → Disk U → P U) (o : IsOpen V) : P V := by
  let m := (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := E) (F := Ball)
    (by simp [Ball,CapHomology.SphereCuts.R,n])).toHomeomorph
  have := ChartedSpace.secondCountable_of_sigmaCompact E X
  exact h.all (m.trans (EuclideanSpace.equiv (Fin 4) ℝ).toHomeomorph)
    (fun U u e => p U u (disk u (e.trans m))) o

end Germ
end
noncomputable section
namespace Germ
open Set Topology CategoryTheory Module

variable {X E : Type} [TopologicalSpace X] {U V : Set X}
abbrev Weight (X : Type) [TopologicalSpace X] := Dual ℚ (Co X)

def Stokes (w : Weight X) (U : Set X) := ∀ a, supp a ⊆ U → w (d a) = 0
lemma Stokes.mono {w : Weight X} (h : Stokes w U) (i : V ⊆ U) : Stokes w V :=
  fun a t => h a (t.trans i)

def Gone (w : Weight X) (U : Set X) := ∀ p ∈ U, ∀ g, Spot p g → w g = 0
lemma Gone.mono {w : Weight X} (h : Gone w U) (i : V ⊆ U) : Gone w V :=
  fun p m => h p (i m)

def Detect (U : Set X) : Prop := ∀ w, Stokes w U → Gone w U →
  ∀ x, d x = 0 → supp x ⊆ U → w (proj 4 x) = 0

lemma detect_empty : Detect (∅ : Set X) := by
  intro w h _ x e s
  obtain ⟨v,t,j⟩ := null_acyclic x (supp_null.mp (subset_empty_iff.mp s)) e
  rw [j,← d_proj 3]
  exact h _ ((only_supp _ _).trans (supp_null.mpr t).subset)

lemma detect_disk (g : Disk U) : Detect U := by
  rcases U.eq_empty_or_nonempty with e|⟨p,i⟩
  · exact e.symm ▸ detect_empty
  intro w h k x dx sx
  obtain ⟨y,f,r⟩ := g p i
  obtain ⟨t,v,j,b⟩ := r _ dx sx
  have m := h (proj 3 v) ((only_supp v 3).trans b)
  rw [d_proj,← j,map_sub,map_smul,show proj (3+1) y = y from f.graded,map_sub,
    map_smul,k p i y f,smul_zero,sub_zero] at m
  exact m

lemma detect_rules [CompactSpace X] [CompletelyNormalSpace X] :
    Rules (fun U : Set X => High U ∧ Detect U) := by
  refine ⟨⟨high_empty,detect_empty⟩,?_,?_⟩
  · intro U V o p h k l
    refine ⟨high_rules.unite o p h.1 k.1 l.1,?_⟩
    intro w t g x dx sx
    obtain ⟨a,b,i,j,e,f,z⟩ := split_closed o p l.1 4 le_rfl dx sx
    rw [← proj_idem 4 x,z,map_add,map_add,
      h.2 w (t.mono subset_union_left) (g.mono subset_union_left) _ e i,
      k.2 w (t.mono subset_union_right) (g.mono subset_union_right) _ f j,add_zero]
  · intro s o c h
    refine ⟨high_rules.limit s o c (fun i => (h i).1),?_⟩
    intro w t g x dx sx
    have m : Monotone s := monotone_nat_of_le_succ fun i => subset_closure.trans (c i)
    obtain ⟨i,k⟩ := (supp_closed x).isCompact.elim_directed_cover s o sx m.directed_le
    exact (h i).2 _ (t.mono (subset_iUnion s i)) (g.mono (subset_iUnion s i)) _ dx k

lemma detect [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E X] [T2Space X] [CompactSpace X] (n : finrank ℝ E = 4) (o : IsOpen U) :
    Detect U :=
  (manifold_induct (P := fun U => High U ∧ Detect U) n detect_rules
    (fun _ _ g => ⟨high_disk g,detect_disk g⟩) o).2

lemma meld {A : Type} [AddCommGroup A] [Module ℚ A] (S T : Submodule ℚ A)
    (w v : Dual ℚ A) (h : ∀ a ∈ S, a ∈ T → w a = v a) :
    ∃ u : Dual ℚ A, (∀ a ∈ S, u a = w a) ∧ ∀ a ∈ T, u a = v a := by
  have z : w - v ∈ (S ⊓ T).dualAnnihilator :=
    (Submodule.mem_dualAnnihilator _).mpr fun a ha => sub_eq_zero.mpr (h a ha.1 ha.2)
  rw [Subspace.dualAnnihilator_inf_eq] at z
  obtain ⟨x,s,y,t,e⟩ := Submodule.mem_sup.mp z
  refine ⟨w-x,fun a k => ?_,fun a k => ?_⟩
  · rw [LinearMap.sub_apply,(Submodule.mem_dualAnnihilator _).mp s a k,sub_zero]
  · have p : w-x = v+y := by rw [← sub_eq_zero,show w-x-(v+y) = w-v-(x+y) by abel,e,sub_self]
    rw [p,LinearMap.add_apply,(Submodule.mem_dualAnnihilator _).mp t a k,add_zero]

def Clean (w : Weight X) := ∀ x ∈ off foot univ, w x = 0

lemma scrub (w : Weight X) (h : Stokes w U) :
    ∃ v, Clean v ∧ Stokes v U ∧ ∀ x, d x = 0 → v x = w x := by
  obtain ⟨v,r,s⟩ := meld (LinearMap.ker d) (off foot univ) w 0 (by
    intro a e k
    obtain ⟨b,g,rfl⟩ := null_acyclic a k e
    exact h b (by rw [supp_null.mpr g]; exact empty_subset _))
  exact ⟨v,fun a ha => s a ha,fun a t => (r _ (d_sq _)).trans (h _ t),fun a e => r a e⟩

end Germ
end
noncomputable section
namespace Germ
open Set Topology Module
variable {X Y E : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}

def AtFour (p : X) : Prop :=
  ∀ U : Set X, IsOpen U → p ∈ U → ∃ V : Set X, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧ Nonempty (V ≃ₜ Ball)

lemma AtFour.push (i : IsOpenEmbedding f) {p : X} (h : AtFour p) : AtFour (f p) := by
  intro U o t
  obtain ⟨V,v,k,l,⟨e⟩⟩ := h (f ⁻¹' U) (o.preimage i.continuous) t
  exact ⟨f '' V,i.isOpenMap _ v,mem_image_of_mem _ k,image_subset_iff.mpr l,
    ⟨(i.isEmbedding.homeomorphImage V).symm.trans e⟩⟩

lemma AtFour.pull (i : IsOpenEmbedding f) {p : X} (h : AtFour (f p)) : AtFour p := by
  intro U o t
  obtain ⟨V,v,k,l,⟨e⟩⟩ := h (f '' U) (i.isOpenMap _ o) (mem_image_of_mem _ t)
  have s := image_preimage_eq_of_subset (l.trans (image_subset_range f U))
  exact ⟨_,v.preimage i.continuous,k,(preimage_mono l).trans (preimage_image_eq _ i.injective).le,
    ⟨(i.isEmbedding.homeomorphImage _).trans ((Homeomorph.setCongr s).trans e)⟩⟩

lemma four [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E X] (n : finrank ℝ E = 4) (p : X) : AtFour p := by
  let u := (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := E) (F := Ball)
    (by simp [Ball,CapHomology.SphereCuts.R,n])).toHomeomorph
  let v := (EuclideanSpace.equiv (Fin 4) ℝ).toHomeomorph
  let j := (chartAt E p).trans (u.trans v).toOpenPartialHomeomorph
  have h : p ∈ j.source := by simp [j]
  let q : j.source := ⟨p,h⟩
  refine AtFour.push (p := q) j.open_source.isOpenEmbedding_subtypeVal
    (AtFour.pull j.isOpenEmbedding_restrict ?_)
  intro U o k
  obtain ⟨a,b,i,t⟩ := box_nhd o k
  exact ⟨_,box_open _ _,i,t,⟨(box_homeo ⟨_,i⟩).trans v.symm⟩⟩

lemma AtFour.disk [T2Space X] [LocallyCompactSpace X] {p : X} (a : AtFour p)
    {U : Set X} (o : IsOpen U) (i : p ∈ U) :
    ∃ V, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧ Disk V := by
  obtain ⟨K,k,t,h⟩ := exists_compact_subset o i
  obtain ⟨V,v,j,s,⟨e⟩⟩ := a _ isOpen_interior t
  exact ⟨V,v,j,s.trans (interior_subset.trans h),bounded_disk v e
    (k.of_isClosed_subset isClosed_closure (closure_minimal (s.trans interior_subset) k.isClosed))⟩

end Germ
end
noncomputable section
namespace Germ
open Set Topology Module

variable {X E : Type} [TopologicalSpace X] {U V : Set X}
abbrev Label (X : Type) [TopologicalSpace X] := ∀ p : X, ∀ g, Spot p g → ℚ

structure Matches (w : Weight X) (s : Label X) (U : Set X) : Prop where
  stokes : Stokes w U
  point : ∀ p ∈ U, ∀ g, ∀ h : Spot p g, w g = s p g h

-- A local orientation assigns nontrivial values to the point classes. Nearby
-- values must be realized by one functional annihilating the relevant boundaries.
structure Ori (X : Type) [TopologicalSpace X] where
  chart : ∀ p : X, AtFour p
  label : Label X
  live : ∀ p, ∃ g, ∃ h : Spot p g, label p g h ≠ 0
  localize : ∀ p, ∃ U, IsOpen U ∧ p ∈ U ∧ ∃ w, Matches w label U

variable {s : Label X} {w v : Weight X}

lemma Matches.mono (h : Matches w s U) (i : V ⊆ U) : Matches w s V :=
  ⟨h.stokes.mono i,fun p k => h.point p (i k)⟩

lemma Matches.clean (h : Matches w s U) : ∃ u, Clean u ∧ Matches u s U := by
  obtain ⟨u,c,d,m⟩ := scrub w h.stokes
  exact ⟨u,c,d,fun p i g e => (m g e.closed).trans (h.point p i g e)⟩

def Cycles (U : Set X) : Submodule ℚ (Co X) := LinearMap.ker d ⊓ off foot Uᶜ
lemma mem_cycles {x : Co X} : x ∈ Cycles U ↔ d x = 0 ∧ supp x ⊆ U := by
  rw [supp_sub]; rfl

lemma Matches.glue [CompletelyNormalSpace X] (o : IsOpen U) (p : IsOpen V)
    (det : Detect (U ∩ V)) (a : Matches w s U) (b : Matches v s V) :
    ∃ u, Matches u s (U ∪ V) := by
  have h : Stokes (w-v) (U ∩ V) := by
    intro x i
    exact sub_eq_zero.mpr ((a.stokes x (i.trans inter_subset_left)).trans
      (b.stokes x (i.trans inter_subset_right)).symm)
  have k : Gone (w-v) (U ∩ V) :=
    fun x i g e => sub_eq_zero.mpr ((a.point x i.1 g e).trans (b.point x i.2 g e).symm)
  obtain ⟨u,l,r⟩ := meld (Cycles U) (Cycles V) (w.comp (proj 4)) (v.comp (proj 4))
    (fun x i j => sub_eq_zero.mp (det _ h k x (mem_cycles.mp i).1
      (subset_inter (mem_cycles.mp i).2 (mem_cycles.mp j).2)))
  refine ⟨u,?_,?_⟩
  · intro x i
    obtain ⟨y,z,c,t,rfl⟩ := split_base o p i
    rw [map_add,map_add,l _ (mem_cycles.mpr ⟨d_sq _,(supp_d _).trans c⟩),
      r _ (mem_cycles.mpr ⟨d_sq _,(supp_d _).trans t⟩),LinearMap.comp_apply,
      LinearMap.comp_apply,← d_proj 3,← d_proj 3,a.stokes (proj 3 y) ((only_supp _ 3).trans c),
      b.stokes (proj 3 z) ((only_supp _ 3).trans t),add_zero]
  · rintro x (i|i) g e
    · rw [l _ (mem_cycles.mpr ⟨e.closed,e.bound.trans (singleton_subset_iff.mpr i)⟩),
        LinearMap.comp_apply,show proj 4 g = g from e.graded,a.point x i g e]
    · rw [r _ (mem_cycles.mpr ⟨e.closed,e.bound.trans (singleton_subset_iff.mpr i)⟩),
        LinearMap.comp_apply,show proj 4 g = g from e.graded,b.point x i g e]

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E X] [T2Space X] [CompactSpace X]

lemma integrate (n : finrank ℝ E = 4) (s : Ori X) :
    ∃ w, Clean w ∧ Matches w s.label univ := by
  have := ChartedSpace.secondCountable_of_sigmaCompact E X
  let P := fun U : Set X => ∃ V, IsOpen V ∧ U ⊆ V ∧ ∃ w, Matches w s.label V
  have h : P univ := by
    refine isCompact_univ.induction_on (p := P) ?_ ?_ ?_ ?_
    · exact ⟨∅,isOpen_empty,Subset.rfl,0,fun _ _ => rfl,fun _ h => h.elim⟩
    · rintro _ _ i ⟨W,o,k,t⟩
      exact ⟨W,o,i.trans k,t⟩
    · rintro _ _ ⟨U,o,i,w,a⟩ ⟨V,p,j,v,b⟩
      exact ⟨U ∪ V,o.union p,union_subset_union i j,
        a.glue o p (detect n (o.inter p)) b⟩
    · intro x _
      obtain ⟨U,o,i,t⟩ := s.localize x
      exact ⟨U,mem_nhdsWithin_of_mem_nhds (o.mem_nhds i),U,o,Subset.rfl,t⟩
  obtain ⟨_,_,i,w,h⟩ := h
  exact (h.mono i).clean

end Germ
end
noncomputable section
namespace Germ
open Set Topology Module

variable {X E : Type} [TopologicalSpace X] {U : Set X} {s : Ori X} {w : Weight X}

def volume (w : Weight X) : Dual ℚ (At (space X) 4) where
  toFun a := w (only a)
  map_add' a b := by
    rw [show only (a+b) = only a + only b by funext z; simp only [only,Pi.add_apply]; split <;> simp]
    exact map_add _ _ _
  map_smul' t a := by
    rw [show only (t • a) = t • only a by funext z; simp only [only,Pi.smul_apply]; split <;> simp]
    exact map_smul _ _ _

lemma Clean.small (c : Clean w) (a : At (space X) 4) (h : small a) : volume w a = 0 := by
  apply c
  intro x _
  obtain ⟨U,o,i⟩ := h x
  refine ⟨U,o,?_⟩
  rintro ⟨n,z⟩ m
  by_cases e : n = 4
  · subst n
    simpa [only] using i z m
  · simp [only,e]

abbrev form (w : Weight X) := pairing (volume w)
lemma Stokes.skew (k : Stokes w univ) (a b : Co X) :
    form w (d a) b + form w a (d b) = 0 := by
  apply pair_skew
  intro x
  change w (only (cob x)) = 0
  rw [← d_only]
  exact k _ (subset_univ _)

lemma Matches.nonzero (l : Matches w s.label univ) (p : X) (i : p ∈ U)
    {g : Co X}
    (r : ∀ x, d x = 0 → supp x ⊆ U → ∃ t : ℚ, ∃ v, x - t • g = d v ∧ supp v ⊆ U) :
    w g ≠ 0 := by
  intro b
  obtain ⟨y,f,h⟩ := s.live p
  obtain ⟨t,v,j,_⟩ := r y f.closed (f.bound.trans (singleton_subset_iff.mpr i))
  have q := l.stokes v (subset_univ _)
  rw [← j,map_sub,map_smul,b,smul_zero,sub_zero,l.point p trivial y f] at q
  exact h q

lemma disk_pair [CompactSpace X] [T2Space X] (c : Clean w)
    (l : Matches w s.label univ) (o : IsOpen U) (e : U ≃ₜ Ball) :
    ExactAt (diff d (form w)) (outside foot U) := by
  let : ContractibleSpace U := e.toHomotopyEquiv.contractibleSpace
  let p := e.symm 0
  obtain ⟨g,h,r⟩ := disk o e p.1 p.2
  refine ball_pair _ _ _ _ l.stokes.skew (pair_local _ c.small U)
    (one (space X)) g d_one h.closed
    (supp_sub.mp (h.bound.trans (singleton_subset_iff.mpr p.2))) ?_ ?_ ?_
  · rw [form,pair_one]
    change -w (only (cut 4 g)) ≠ 0
    rw [h.graded]
    exact neg_ne_zero.mpr (l.nonzero p.1 p.2 r)
  · have j : IsOpenEmbedding (inc (U := U)) := o.isOpenEmbedding_subtypeVal
    intro x h
    rw [← inc_range U] at h ⊢
    exact ordinary j h
  · intro y k m
    obtain ⟨t,v,j,f⟩ := r y m (supp_sub.mpr k)
    exact ⟨t,v,supp_sub.mp f,by rw [← j]; abel⟩

lemma perfect [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E X] [T2Space X] [CompactSpace X] (n : finrank ℝ E = 4)
    (c : Clean w) (l : Matches w s.label univ) (o : IsOpen U) :
    ExactAt (diff d (form w)) (outside foot U) := by
  let m := (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := E) (F := Ball)
    (by simp [Ball,CapHomology.SphereCuts.R,n])).toHomeomorph
  have := ChartedSpace.secondCountable_of_sigmaCompact E X
  have h := rules foot d (form w) nonempty d_sq l.stokes.skew stable
    (pair_local _ c.small) null_acyclic
  exact h.all (m.trans (EuclideanSpace.equiv (Fin 4) ℝ).toHomeomorph)
    (fun _ i e => disk_pair c l i (e.trans m)) o

end Germ
end
noncomputable section
namespace Germ
open Set Module CategoryTheory CategoryTheory.Limits Simplicial
variable {K : SSet.{0}} {X : Type} [TopologicalSpace X] {n : ℕ}

lemma ev_smul (r : ℚ) (a : At K n) : ev (r • a) = r • ev a := by
  apply SSet.chainComplex_hom_ext
  intro z
  rw [ιev,Pi.smul_apply,Linear.comp_smul,ιev,smul_smul]
  rfl

def evL (n : ℕ) : At K n →ₗ[ℚ] Dual ℚ ((Cx K).X n) where
  toFun x := (ev x).hom
  map_add' x y := by
    have e := ev_sub (x+y) y
    rw [add_sub_cancel_right] at e
    rw [show ev (x+y) = ev x + ev y from (eq_sub_iff_add_eq.mp e).symm]
    rfl
  map_smul' r x := by rw [ev_smul]; rfl

lemma chooseCycles (K : SSet.{0}) (n : ℕ) :
    ∃ g : (Cx K).homology n →ₗ[ℚ] (Cx K).cycles n, ((Cx K).homologyπ n).hom.comp g = LinearMap.id :=
  LinearMap.exists_rightInverse_of_surjective _ (LinearMap.range_eq_top.mpr
    ((ModuleCat.epi_iff_surjective _).mp inferInstance))

abbrev H (X : Type) [TopologicalSpace X] (n : ℕ) := ((Cx (space X)).homology n)
def lift (X : Type) [TopologicalSpace X] (n : ℕ) :
    H X n →ₗ[ℚ] (Cx (space X)).X n :=
  ((Cx (space X)).iCycles n).hom.comp (chooseCycles (space X) n).choose

def cl (n : ℕ) : Co X →ₗ[ℚ] Dual ℚ (H X n) :=
  (lift X n).dualMap.comp ((evL n).comp (cut n))

lemma reads.cl {x : Co X} {p : Period (space X) n} (h : reads (cut n x) p) :
    Germ.cl n x = p.hom := by
  ext u
  let g := (chooseCycles (space X) n).choose
  have t : ((Cx (space X)).homologyπ n).hom (g u) = u :=
    LinearMap.congr_fun (chooseCycles _ _).choose_spec u
  change (ev (cut n x)).hom (((Cx (space X)).iCycles n).hom (g u)) = _
  exact (ConcreteCategory.congr_hom h (g u)).trans (congrArg p.hom t)

lemma reads_cl {x : Co X} (h : d x = 0) (n : ℕ) :
    reads (cut n x) (ModuleCat.ofHom (cl n x)) := by
  obtain ⟨p,e⟩ := reads.exists_of_closed _ (cob_cut h n)
  rw [e.cl]
  exact e

lemma cl_d (n : ℕ) (x : Co X) : cl (n+1) (d x) = 0 := by
  suffices reads (cut (n+1) (d x)) 0 from this.cl
  unfold reads
  rw [cut_d,ev_cob,← Category.assoc,HomologicalComplex.iCycles_d,
    Limits.zero_comp,Limits.comp_zero]

lemma cl_proj (n : ℕ) (x : Co X) : cl n (proj n x) = cl n x := by
  unfold cl
  simp only [LinearMap.comp_apply,proj_cut]

lemma cl_exact {x : Co X} (h : d x = 0) (k : cl (n+1) x = 0) :
    ∃ v, proj (n+1) x = d v := by
  have e := reads_cl h (n+1)
  rw [k] at e
  obtain ⟨a,b⟩ := reads.exact (show reads _ 0 from e)
  exact ⟨only a,by rw [d_only,b]; rfl⟩

lemma rep_exists (p : Dual ℚ (H X n)) :
    ∃ x : Co X, d x = 0 ∧ cl n x = p := by
  obtain ⟨a,e⟩ := reads.realize (ModuleCat.ofHom p)
  refine ⟨only a,by rw [d_only,e.closed,only_zero],?_⟩
  exact (show reads (cut n (only a)) (ModuleCat.ofHom p) by rwa [cut_only]).cl

abbrev Mid (X : Type) [TopologicalSpace X] := Dual ℚ (H X 2)

lemma selector (X : Type) [TopologicalSpace X] :
    ∃ r : Mid X →ₗ[ℚ] Co X, ∀ a, d (r a) = 0 ∧ cl 2 (r a) = a ∧ proj 2 (r a) = r a := by
  let S : Submodule ℚ (Co X) := LinearMap.ker d
  have t : Function.Surjective ((cl 2).comp S.subtype) := by
    intro p
    obtain ⟨x,h,e⟩ := rep_exists p
    exact ⟨⟨x,h⟩,e⟩
  obtain ⟨g,e⟩ := LinearMap.exists_rightInverse_of_surjective _ (LinearMap.range_eq_top.mpr t)
  refine ⟨(proj 2).comp (S.subtype.comp g),fun a =>
    ⟨proj_closed (g a).property _,?_,proj_idem _ _⟩⟩
  rw [LinearMap.comp_apply,cl_proj]
  exact LinearMap.congr_fun e a

def pick : Mid X →ₗ[ℚ] Co X := (selector X).choose
lemma selected (a : Mid X) : d (pick a) = 0 ∧ cl 2 (pick a) = a ∧ proj 2 (pick a) = pick a :=
  (selector X).choose_spec a
end Germ
end
noncomputable section
namespace Germ
open Set Module LinearMap
variable {X E : Type} [TopologicalSpace X] {s : Ori X} {w : Weight X}

lemma pair_mid (x y : Co X) : pair4 (proj 2 x) y = pair4 x (proj 2 y) := by
  funext z
  norm_num [pair4,proj,cut_only,cut_other]

lemma form_mid (w : Weight X) (x y : Co X) : form w (proj 2 x) y = form w x (proj 2 y) := by
  rw [form,pair_eq,pair_eq]
  change (2:ℚ)⁻¹ * (volume w (pair4 (proj 2 x) y) + volume w (pair4 y (proj 2 x))) = _
  rw [pair_mid,← pair_mid y x]; rfl

def middle (w : Weight X) : LinearMap.BilinForm ℚ (Mid X) := (form w).compl₁₂ pick pick
lemma middle_symm (w : Weight X) : (middle w).IsSymm :=
  ⟨fun _ _ => pair_symm _ _ _⟩

lemma Stokes.select (h : Stokes w univ) {x y : Co X} (e : d x = 0) (k : d y = 0) :
    form w (pick (cl 2 x)) y = form w (proj 2 x) y := by
  obtain ⟨i,j,t⟩ := selected (cl 2 x)
  obtain ⟨v,m⟩ := cl_exact (n := 1) (show d (pick (cl 2 x) - x) = 0 by rw [map_sub,i,e,sub_zero])
    (show cl 2 (pick (cl 2 x) - x) = 0 by rw [map_sub,j,sub_self])
  have q := h.skew v y
  change proj 2 _ = d v at m
  rw [← m,map_sub,t,map_sub,LinearMap.sub_apply,k,map_zero,add_zero,sub_eq_zero] at q
  exact q

lemma Stokes.middle (h : Stokes w univ) {x y : Co X} (e : d x = 0) (k : d y = 0) :
    Germ.middle w (cl 2 x) (cl 2 y) = form w (proj 2 x) y := by
  change form w (pick (cl 2 x)) (pick (cl 2 y)) = _
  rw [h.select e (selected _).1,form,pair_symm]
  rw [h.select k (proj_closed e _),form_mid,proj_idem,pair_symm]

def carried (U : Set X) : Submodule ℚ (Mid X) := (Cycles U).map (cl 2)
lemma mem_carried {U : Set X} {a : Mid X} :
    a ∈ carried U ↔ ∃ x, d x = 0 ∧ supp x ⊆ U ∧ cl 2 x = a := by
  simp only [carried,Submodule.mem_map,mem_cycles,and_assoc]

lemma carried_mono : Monotone (carried (X := X)) := by
  intro U V i a h
  obtain ⟨x,e,t,rfl⟩ := mem_carried.mp h
  exact mem_carried.mpr ⟨x,e,t.trans i,rfl⟩

lemma apart (c : Clean w) (l : Stokes w univ) {U V : Set X} (i : Disjoint U V)
    {a b : Mid X} (ha : a ∈ carried U) (hb : b ∈ carried V) : middle w a b = 0 := by
  obtain ⟨x,e,t,rfl⟩ := mem_carried.mp ha
  obtain ⟨y,k,m,rfl⟩ := mem_carried.mp hb
  rw [l.middle e k]
  apply pair_local _ c.small V _ _ _ (supp_sub.mp m)
  have u : supp (proj 2 x) ⊆ Vᶜ := (only_supp x 2).trans (t.trans (fun _ a b => disjoint_left.mp i a b))
  exact off_le _ (compl_compl V).ge (supp_sub.mp u)

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E X] [T2Space X] [CompactSpace X]
    (n : finrank ℝ E = 4) (c : Clean w) (l : Matches w s.label univ)

include n c l in
lemma cover {U V : Set X} (p : IsOpen V) (j : U ∪ V = univ) {a : Mid X}
    (h : ∀ b ∈ carried V, middle w b a = 0) : a ∈ carried U := by
  have t (x : Co X) (m : x ∈ off foot Vᶜ) (k : d x = 0) : form w (pick a) x = 0 := by
    have e := h _ (mem_carried.mpr ⟨x,k,supp_sub.mpr m,rfl⟩)
    rw [(middle_symm w).eq] at e
    convert e using 1
    have u := l.stokes.middle (selected a).1 k
    rw [(selected a).2.1,(selected a).2.2] at u
    exact u.symm
  obtain ⟨v,b⟩ := separate d (form w) _ _ (perfect n c l p) (pick a)
    (by rw [(selected a).1]; exact Submodule.zero_mem _) t
  have i : Uᶜ ⊆ V := fun x k => Or.resolve_left
    (show x ∈ U ∪ V by rw [j]; trivial) k
  refine mem_carried.mpr ⟨pick a - d v,?_,supp_sub.mpr (off_le _ i b),?_⟩
  · rw [map_sub,(selected a).1,d_sq,sub_zero]
  · rw [map_sub,(selected a).2.1,cl_d 1,sub_zero]

include n c l in
lemma onto : Function.Surjective (middle w) := by
  intro f
  let z : Cone (Co X) := (0,f.comp (cl 2))
  have e : diff d (form w) z ∈ outside foot univ := by
    refine ⟨by change d 0 ∈ _; rw [map_zero]; exact Submodule.zero_mem _,
      (Submodule.mem_dualAnnihilator _).mpr ?_⟩
    intro y _
    change form w 0 y + f (cl 2 (d y)) = 0
    rw [cl_d 1,map_zero,map_zero,add_zero]; rfl
  obtain ⟨⟨x,g⟩,h⟩ := perfect n c l isOpen_univ z e
  have hx := h.1
  change 0 - d x ∈ off foot univ at hx
  rw [zero_sub,Submodule.neg_mem_iff] at hx
  obtain ⟨y,k,_,t⟩ := correct hx
  refine ⟨cl 2 y,LinearMap.ext fun a => ?_⟩
  have j := (Submodule.mem_dualAnnihilator _).mp h.2 (pick a) (supp_sub.mp (subset_univ _))
  change f (cl 2 (pick a)) - (form w x (pick a) + g (d (pick a))) = 0 at j
  rw [(selected a).2.1,(selected a).1,map_zero,add_zero,sub_eq_zero] at j
  have m := pair_local _ c.small _ _ t (pick a) (supp_sub.mp (subset_univ _))
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero] at m
  change form w (pick (cl 2 y)) (pick a) = _
  rw [l.stokes.select k (selected a).1,form_mid,(selected a).2.2,j]
  exact m

include n c l in
lemma finite : FiniteDimensional ℚ (Mid X) := by
  by_contra h
  have r : Cardinal.aleph0 ≤ Module.rank ℚ (Mid X) := by
    rw [← not_lt,Module.rank_lt_aleph0_iff]
    exact h
  exact (rank_lt_rank_dual r).not_ge (LinearMap.rank_le_of_surjective _ (onto n c l))

include n c l in
lemma regular : (middle w).Nondegenerate := by
  have := finite n c l
  apply LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot.mpr
  refine eq_bot_iff.mpr fun a k => (show a = 0 from LinearMap.ext fun u => ?_)
  obtain ⟨b,h⟩ := onto n c l (Module.Dual.eval ℚ _ u)
  change Module.Dual.eval ℚ _ u a = 0
  rw [← h,(middle_symm w).eq,LinearMap.mem_ker.mp k]; rfl

include n c l in
def levels (f : X → ℝ) (hf : Continuous f) : Chiral.Level.Levels (middle w) where
  above t := carried {x | t < f x}
  below t := carried {x | f x < t}
  mono _ _ st := carried_mono fun _ hx => lt_of_le_of_lt st hx
  apart t _ hx _ hy := apart c l.stokes (U := {x | t < f x}) (V := {x | f x < t})
    (Set.disjoint_left.mpr fun _ a b => lt_asymm (show t < _ from a) b) hx hy
  cover _ _ st _ ha := cover n c l (isOpen_lt hf continuous_const)
    (Set.eq_univ_of_forall fun x => (lt_or_ge _ (f x)).imp id fun hx => lt_of_le_of_lt hx st) ha

end Germ
end
