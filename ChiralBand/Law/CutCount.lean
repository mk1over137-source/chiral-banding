-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import Mathlib
public import ChiralBand.Law.CubeRoot

@[expose] public section

/-! Counting signatures on the glued manifold.

`M` is a closed oriented manifold, `N` a triple cover of it, and `h` a function
on `M` such that the cover is trivial over `{h < 1}` (`Flat`). A `Model` is a
closed oriented manifold made of the part of `N` over `{-1 < h}` and three
reversed copies of `{-1 < h}`, glued over the collar. It carries a map to the
circle that agrees with a given map `θ` of the base on every piece. `Flat.low`,
`Model.high`, `Model.low` : the signatures carried by the parts of `N` and of the
glued manifold above and below a level. -/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Chiral.Carrier

open Module TopologicalSpace Topology

section Opens

variable {X : Type} [TopologicalSpace X]

/-- The part above a level. -/
def upper (f : C(X, ℝ)) (t : ℝ) : Opens X := ⟨{x | t < f x}, isOpen_lt continuous_const f.continuous⟩

/-- The part below a level. -/
def lower (f : C(X, ℝ)) (t : ℝ) : Opens X := ⟨{x | f x < t}, isOpen_lt f.continuous continuous_const⟩

/-- The inclusion of an open set. -/
def within (U : Opens X) : C(U, X) := ⟨Subtype.val, continuous_subtypeVal⟩

theorem within_open (U : Opens X) : IsOpenEmbedding (within U) := U.isOpenEmbedding'

theorem within_range (U : Opens X) : Set.range (within U) = U := Subtype.range_val

/-- The inclusion of an open set in a larger one. -/
def nest {U V : Opens X} (i : U ≤ V) : C(U, V) := ⟨Set.inclusion i, continuous_inclusion i⟩

theorem nest_open {U V : Opens X} (i : U ≤ V) : IsOpenEmbedding (nest i) :=
  Opens.isOpenEmbedding_of_le i

theorem upper_mono (f : C(X, ℝ)) {s t : ℝ} (h : s ≤ t) : upper f t ≤ upper f s :=
  fun _ hx ↦ lt_of_le_of_lt h hx

end Opens

variable {M N K E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [TopologicalSpace K] [T2Space K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E M] [ChartedSpace E N] [ChartedSpace E K]
  {n : ℕ} {π : C(N, M)}

/-- Over `{h < 1}` the cover has three continuous sections that cover it. -/
structure Flat (h : C(M, ℝ)) (π : C(N, M)) (s : Fin 3 → M → N) : Prop where
  cont : ∀ r, ContinuousOn (s r) {x | h x < 1}
  sec : ∀ r x, h x < 1 → π (s r x) = x
  one : ∀ r t x, h x < 1 → s r x = s t x → r = t
  all : ∀ y, h (π y) < 1 → ∃ r, s r (π y) = y

/-- The closed manifold glued from the cover over `{-1 < h}` and three copies
of `{-1 < h}` with the orientation reversed. -/
structure Model (hπ : IsLocalHomeomorph π) (o : TauCeti.HomologicalOrientation M E n)
    (h : C(M, ℝ)) (θ : M → Circle) (K : Type) [TopologicalSpace K] [T2Space K]
    [ChartedSpace E K] where
  a : C(upper (h.comp π) (-1), K)
  b : Fin 3 → C(upper h (-1), K)
  ha : IsOpenEmbedding a
  hb : ∀ r, IsOpenEmbedding (b r)
  one : ∀ r s x y, b r x = b s y → r = s
  f : C(K, ℝ)
  fa : ∀ y, f (a y) = h (π y)
  fb : ∀ r x, f (b r x) = -h x
  left : ∀ k, -1 < f k → ∃ y, a y = k
  right : ∀ k, f k < 1 → ∃ r x, b r x = k
  c : C(K, Circle)
  ca : ∀ y, c (a y) = θ (π y)
  cb : ∀ r x, c (b r x) = θ x
  u : TauCeti.HomologicalOrientation K E n
  ua : u.comap ha = (raise hπ o).comap (within_open _)
  ub : ∀ r, u.comap (hb r) = (-o).comap (within_open _)

section Flat

variable (o : TauCeti.HomologicalOrientation M E n) (hn : finrank ℝ E = n)
  {h : C(M, ℝ)} {s : Fin 3 → M → N}

/-- Over an open set below level one the signature triples. -/
theorem Flat.over (F : Flat h π s) (hπ : IsLocalHomeomorph π) {p : ℕ} (hp : p + p = n)
    (U : Opens M) (hU : U ≤ lower h 1) :
    Chiral.Level.sig (inter (raise hπ o) hn hp) (carried (raise hπ o) hn ℚ hp (π ⁻¹' U)) =
      3 * Chiral.Level.sig (inter o hn hp) (carried o hn ℚ hp (U : Set M)) := by
  have lt (x : U) : h x < 1 := hU x.2
  let j (r : Fin 3) : C(U, N) := ⟨fun x ↦ s r x,
    (F.cont r).comp_continuous continuous_subtypeVal lt⟩
  have pj (r) : π ∘ j r = within U := funext fun x ↦ F.sec r x (lt x)
  have hj (r) : IsOpenEmbedding (j r) :=
    hπ.isOpenEmbedding_of_comp (pj r ▸ within_open U) (j r).continuous
  have := triple o (raise hπ o) hn (i := within U) (within_open U) hj
    (fun r ↦ (raise_comap hπ o (hj r) (pj r ▸ within_open U)).trans (o.comap_congr _ _ (pj r)))
    (by
      intro r t rt
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      have e : (y : M) = x := (congrFun (pj t) y).symm.trans
        ((congrArg π hy).trans (congrFun (pj r) x))
      have hy : s t y = s r x := hy
      rw [e] at hy
      exact rt (F.one r t x (lt x) hy.symm)) hp
  have all : ⋃ r, Set.range (j r) = π ⁻¹' U := by
    ext y
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨r, x, rfl⟩
      change π (j r x) ∈ U
      rw [show π (j r x) = x from congrFun (pj r) x]
      exact x.2
    · intro hy
      obtain ⟨r, hr⟩ := F.all y (hU hy)
      exact ⟨r, ⟨π y, hy⟩, hr⟩
  rw [all, within_range] at this
  exact this

/-- Below a level less than one the signature triples. -/
theorem Flat.low (F : Flat h π s) (hπ : IsLocalHomeomorph π) {p : ℕ} (hp : p + p = n) {t : ℝ}
    (ht : t ≤ 1) :
    Chiral.Level.sig (inter (raise hπ o) hn hp)
        (carried (raise hπ o) hn ℚ hp {y | h (π y) < t}) =
      3 * Chiral.Level.sig (inter o hn hp) (carried o hn ℚ hp {x | h x < t}) :=
  F.over o hn hπ hp (lower h t) fun _ hx ↦ lt_of_lt_of_le hx ht

end Flat

namespace Model

variable {hπ : IsLocalHomeomorph π} {o : TauCeti.HomologicalOrientation M E n}
  {h : C(M, ℝ)} {θ : M → Circle} (G : Model hπ o h θ K) (hn : finrank ℝ E = n)
  {p : ℕ} (hp : p + p = n)

omit [CompactSpace M] in
/-- The upper part of the model is a piece of the cover. -/
theorem high {t : ℝ} (ht : -1 ≤ t) :
    Chiral.Level.sig (inter G.u hn hp) (carried G.u hn ℚ hp {k | t < G.f k}) =
      Chiral.Level.sig (inter (raise hπ o) hn hp)
        (carried (raise hπ o) hn ℚ hp {y | t < h (π y)}) := by
  let U := upper (h.comp π) t
  let i := nest (upper_mono (h.comp π) ht)
  have hj : IsOpenEmbedding (G.a.comp i) := G.ha.comp (nest_open _)
  have or : G.u.comap hj = (raise hπ o).comap (within_open U) := by
    rw [← G.u.comap_comap_of_comp_eq G.ha (nest_open (upper_mono (h.comp π) ht)) hj rfl, G.ua]
    exact (raise hπ o).comap_comap_of_comp_eq _ _ _ rfl
  have := single (raise hπ o) G.u hn (within_open U) hj or hp
  have all : Set.range (G.a.comp i) = {k | t < G.f k} := by
    ext k
    constructor
    · rintro ⟨y, rfl⟩
      exact lt_of_lt_of_eq y.2 (G.fa (i y)).symm
    · intro hk
      obtain ⟨y, rfl⟩ := G.left k (lt_of_le_of_lt ht hk)
      exact ⟨⟨y, lt_of_lt_of_eq hk (G.fa y)⟩, rfl⟩
  rw [within_range, all] at this
  exact this

omit [CompactSpace N] in
/-- The lower part of the model is three reversed pieces of the base. -/
theorem low {t : ℝ} (ht : t ≤ 1) :
    Chiral.Level.sig (inter G.u hn hp) (carried G.u hn ℚ hp {k | G.f k < t}) =
      3 * -Chiral.Level.sig (inter o hn hp) (carried o hn ℚ hp {x | -t < h x}) := by
  let U := upper h (-t)
  have le : U ≤ upper h (-1) := upper_mono h (neg_le_neg ht)
  have hj (r) : IsOpenEmbedding ((G.b r).comp (nest le)) := (G.hb r).comp (nest_open _)
  have or (r) : G.u.comap (hj r) = (-o).comap (within_open U) := by
    rw [← G.u.comap_comap_of_comp_eq (G.hb r) (nest_open le) (hj r) rfl, G.ub]
    exact (-o).comap_comap_of_comp_eq _ _ _ rfl
  have := triple (-o) G.u hn (within_open U) hj or (by
    intro r s rs
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact rs (G.one _ _ _ _ hy).symm) hp
  have all : ⋃ r, Set.range ((G.b r).comp (nest le)) = {k | G.f k < t} := by
    ext k
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨r, x, rfl⟩
      exact lt_of_eq_of_lt (G.fb r _) (neg_lt.1 x.2)
    · intro hk
      obtain ⟨r, x, rfl⟩ := G.right k (lt_of_lt_of_le hk ht)
      have hk : G.f (G.b r x) < t := hk
      rw [G.fb] at hk
      exact ⟨r, ⟨x, neg_lt.1 hk⟩, rfl⟩
  rw [within_range, flip, all] at this
  exact this

end Model

end Chiral.Carrier
