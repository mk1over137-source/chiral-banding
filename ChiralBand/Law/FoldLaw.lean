-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import Mathlib
public import ChiralBand.Law.Rules
public import ChiralBand.Law.DuoLaw

@[expose] public section

/-! Leaving out a region over which the cover is trivial.

`M` is a closed manifold, `N` a triple cover, `h` a height on `M` such that the
cover is trivial over `{h < 1}`, and `K` the closed manifold glued from the part
of `N` over `{-1 < h}` and three mirror copies of `{-1 < h}`. The crease map
`K → {0 ≤ h}` folds `K` along the seam. The cover `N` is pulled back along it
(`Sheet`), and if the signature law holds for the pulled back cover of `K`, it
holds for `N → M` (`Model.back`). -/

set_option backward.isDefEq.respectTransparency false

set_option linter.unusedSectionVars false

noncomputable section

namespace Chiral.Carrier

open Module TopologicalSpace Topology TauCeti

variable {M N K E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [TopologicalSpace K] [T2Space K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E M] [ChartedSpace E N] [ChartedSpace E K]
  {n : ℕ} {π : C(N, M)} {h : C(M, ℝ)} {s : Fin 3 → M → N} {ρ : M → M}
  {o : HomologicalOrientation M E n} {θ : M → Circle}

/-- The pieces of the glued manifold meet along the gluing map. -/
def Meets (hπ : IsLocalHomeomorph π) (G : Model hπ o h θ K) (s : Fin 3 → M → N) (ρ : M → M) :
    Prop :=
  ∀ y r x, G.a y = G.b r x → h x < 1 ∧ (y : N) = s r (ρ x)

variable {hπ : IsLocalHomeomorph π} (G : Model hπ o h θ K)

/-- Every point of the glued manifold is in one of the pieces. -/
theorem sides_of (k : K) : (∃ y, G.a y = k) ∨ ∃ r x, G.b r x = k := by
  by_cases c : -1 < G.f k
  · exact Or.inl (G.left k c)
  · exact Or.inr (G.right k (by linarith [not_lt.1 c]))

theorem b_inj {r t : Fin 3} {x y : upper h (-1)} (e : G.b r x = G.b t y) : x = y := by
  obtain rfl := G.one _ _ _ _ e
  exact (G.hb r).injective e

open Classical in
/-- The glued manifold folded along the seam. -/
def crease (ρ : M → M) (k : K) : M :=
  if a : ∃ y, G.a y = k then fold h ρ (π a.choose) else
    fold h ρ ((sides_of G k).resolve_left a).choose_spec.choose

variable (F : Flat h π s) (Q : Mirror h o ρ)

theorem crease_a (y : upper (h.comp π) (-1)) : crease G ρ (G.a y) = fold h ρ (π y) := by
  have a : ∃ x, G.a x = G.a y := ⟨y, rfl⟩
  rw [crease, dite_eq_left a, G.ha.injective a.choose_spec]

include F Q in
theorem crease_b (m : Meets hπ G s ρ) (r : Fin 3) (x : upper h (-1)) :
    crease G ρ (G.b r x) = fold h ρ x := by
  by_cases a : ∃ y, G.a y = G.b r x
  · rw [crease, dite_eq_left a]
    obtain ⟨lt, e⟩ := m _ _ _ a.choose_spec
    have hx : (x : M) ∈ collar h := ⟨x.2, lt⟩
    rw [e, F.sec _ _ (Q.maps hx).2]
    exact fold_even Q hx
  · rw [crease, dite_eq_right a]
    exact congrArg (fun x : upper h (-1) ↦ fold h ρ x)
      (b_inj G ((sides_of G (G.b r x)).resolve_left a).choose_spec.choose_spec)

include F Q in
theorem crease_cont (m : Meets hπ G s ρ) : Continuous (crease G ρ) := by
  rw [continuous_iff_continuousAt]
  intro k
  obtain ⟨y, rfl⟩ | ⟨r, x, rfl⟩ := sides_of G k
  · rw [← G.ha.continuousAt_iff]
    have : crease G ρ ∘ G.a = fun y : upper (h.comp π) (-1) ↦ fold h ρ (π y) := funext (crease_a G)
    rw [this]
    exact ((fold_cont Q).comp_continuous (π.continuous.comp continuous_subtypeVal)
      fun y ↦ y.2).continuousAt
  · rw [← (G.hb r).continuousAt_iff]
    have : crease G ρ ∘ G.b r = fun x : upper h (-1) ↦ fold h ρ x :=
      funext (crease_b G F Q m r)
    rw [this]
    exact ((fold_cont Q).comp_continuous continuous_subtypeVal fun y ↦ y.2).continuousAt

include Q in
theorem fold_height {x : M} (hx : -1 < h x) : h (fold h ρ x) = |h x| := by
  rw [fold]
  split_ifs with c
  · exact (abs_of_nonneg c).symm
  · have c := lt_of_not_ge c
    rw [Q.odd _ ⟨hx, c.trans one_pos⟩, abs_of_neg c]

include F Q in
theorem crease_height (m : Meets hπ G s ρ) (k : K) : h (crease G ρ k) = |G.f k| := by
  obtain ⟨y, rfl⟩ | ⟨r, x, rfl⟩ := sides_of G k
  · rw [crease_a, G.fa, fold_height Q y.2]
  · rw [crease_b G F Q m, G.fb, abs_neg, fold_height Q x.2]

include Q in
/-- The fold on the cover is injective on the fibres. -/
theorem fold'_inj {y x : N} (hy : -1 < h (π y)) (e : π y = π x)
    (eq : fold' F ρ y = fold' F ρ x) : y = x := by
  rw [fold', fold', e] at eq
  split_ifs at eq with c
  · exact eq
  · have lt : h (π x) < 1 := (lt_of_not_ge c).trans one_pos
    have := F.one _ _ _ (Q.maps ⟨e ▸ hy, lt⟩).2 eq
    rw [← F.name_spec (y := y) (e ▸ lt), ← F.name_spec (y := x) lt, this, e]

include Q in
/-- Every point over the fold of a point is the fold of a point over it. -/
theorem fold'_all {x : M} (hx : -1 < h x) {z : N} (e : π z = fold h ρ x) :
    ∃ y, π y = x ∧ fold' F ρ y = z := by
  rw [fold] at e
  split_ifs at e with c
  · exact ⟨z, e, by rw [fold', ite_eq_left (e.symm ▸ c)]⟩
  · have lt : h x < 1 := (lt_of_not_ge c).trans one_pos
    have lz : h (π z) < 1 := e ▸ (Q.maps ⟨hx, lt⟩).2
    refine ⟨s (F.name z) x, F.sec _ _ lt, ?_⟩
    rw [fold', F.sec _ _ lt, ite_eq_right c, F.name_eq lt, ← e, F.name_spec lz]

/-- The cover pulled back to the glued manifold. -/
abbrev Sheet (ρ : M → M) : Type := Function.Pullback π (crease G ρ)

include F Q in
theorem sheet_local (m : Meets hπ G s ρ) : IsLocalHomeomorph fun l : Sheet G ρ ↦ l.1.2 :=
  hπ.pullback_snd (crease_cont G F Q m)

include F Q in
theorem sheet_compact (m : Meets hπ G s ρ) : CompactSpace (Sheet G ρ) :=
  isCompact_iff_compactSpace.1 (isClosed_eq (π.continuous.comp continuous_fst)
    ((crease_cont G F Q m).comp continuous_snd)).isCompact

section Count

variable (m : Meets hπ G s ρ) {σ : Fin 3 → N → N} (R : Turns π σ) [ChartedSpace E (Sheet G ρ)]
  [CompactSpace (Sheet G ρ)]
  (hn : finrank ℝ E = n) {p : ℕ} (hp : p + p = n)

include F Q m R in
/-- The upper part of the pulled back cover is three pieces of `N`. -/
theorem sheet_high {t : ℝ} (ht : -1 ≤ t) :
    Chiral.Level.sig (inter (raise (sheet_local G F Q m) G.u) hn hp)
        (carried (raise (sheet_local G F Q m) G.u) hn ℚ hp {l | t < G.f l.1.2}) =
      3 * Chiral.Level.sig (inter (raise hπ o) hn hp)
        (carried (raise hπ o) hn ℚ hp {y | t < h (π y)}) := by
  let U := upper (h.comp π) t
  let i := nest (upper_mono (h.comp π) ht)
  have lt (y : U) : -1 < h (π y) := lt_of_le_of_lt ht y.2
  have rt (r) (y : U) : π (σ r (fold' F ρ y)) = crease G ρ (G.a (i y)) := by
    rw [R.foot, crease_a, fold'_foot F Q (lt y)]
    rfl
  have ct (r) : Continuous fun y : U ↦ (σ r (fold' F ρ y), G.a (i y)) :=
    ((R.cont r).comp ((fold'_cont F hπ Q).comp_continuous continuous_subtypeVal lt)).prodMk
      (G.a.comp i).continuous
  let j (r : Fin 3) : C(U, Sheet G ρ) :=
    ⟨fun y ↦ ⟨(σ r (fold' F ρ y), G.a (i y)), rt r y⟩, (ct r).subtype_mk (rt r)⟩
  have hc : IsOpenEmbedding (G.a.comp i) := G.ha.comp (nest_open _)
  have hj (r) : IsOpenEmbedding (j r) :=
    (sheet_local G F Q m).isOpenEmbedding_of_comp (f := j r) hc (j r).continuous
  have or (r) : (raise (sheet_local G F Q m) G.u).comap (hj r) =
      (raise hπ o).comap (within_open U) := by
    have or : G.u.comap hc = (raise hπ o).comap (within_open U) := by
      rw [← G.u.comap_comap_of_comp_eq G.ha (nest_open (upper_mono (h.comp π) ht)) hc rfl, G.ua]
      exact (raise hπ o).comap_comap_of_comp_eq _ _ _ rfl
    exact (raise_comap (sheet_local G F Q m) G.u (hj r) hc).trans or
  have := triple (raise hπ o) (raise (sheet_local G F Q m) G.u) hn (within_open U) hj or (by
    intro r r' rs
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    have e : y = x := hc.injective (congrArg (fun l : Sheet G ρ ↦ l.1.2) hy)
    subst e
    exact rs (R.one _ _ _ (congrArg (fun l : Sheet G ρ ↦ l.1.1) hy)).symm) hp
  have all : ⋃ r, Set.range (j r) = {l : Sheet G ρ | t < G.f l.1.2} := by
    ext l
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨r, y, rfl⟩
      exact lt_of_lt_of_eq y.2 (G.fa (i y)).symm
    · intro hk
      obtain ⟨y, hy⟩ := G.left l.1.2 (lt_of_le_of_lt ht hk)
      have ht : t < h (π y) := by
        rw [← G.fa, hy]
        exact hk
      obtain ⟨r, hr⟩ := R.all (fold' F ρ y) l.1.1 (by
        rw [fold'_foot F Q y.2, ← crease_a G, hy]
        exact l.2.symm)
      exact ⟨r, ⟨y, ht⟩, Subtype.ext (Prod.ext hr hy)⟩
  rw [within_range, all] at this
  exact this

include F Q m in
/-- The lower part of the pulled back cover is three reversed pieces of `N`. -/
theorem sheet_low {t : ℝ} (ht : t ≤ 1) :
    Chiral.Level.sig (inter (raise (sheet_local G F Q m) G.u) hn hp)
        (carried (raise (sheet_local G F Q m) G.u) hn ℚ hp {l | G.f l.1.2 < t}) =
      3 * -Chiral.Level.sig (inter (raise hπ o) hn hp)
        (carried (raise hπ o) hn ℚ hp {y | -t < h (π y)}) := by
  let U := upper (h.comp π) (-t)
  have lt (y : U) : -1 < h (π y) := lt_of_le_of_lt (neg_le_neg ht) y.2
  let q : C(U, upper h (-1)) := ⟨fun y ↦ ⟨π y, lt y⟩,
    (π.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  have hw : IsLocalHomeomorph (π ∘ within U) := hπ.comp (within_open U).isLocalHomeomorph
  have hq : IsLocalHomeomorph q :=
    IsLocalHomeomorph.of_comp (g := within (upper h (-1))) (f := q) hw
      (within_open _).isLocalHomeomorph q.continuous
  have rt (r) (y : U) : π (fold' F ρ y) = crease G ρ (G.b r (q y)) := by
    rw [crease_b G F Q m, fold'_foot F Q (lt y)]
    rfl
  have ct (r) : Continuous fun y : U ↦ (fold' F ρ y, G.b r (q y)) :=
    ((fold'_cont F hπ Q).comp_continuous continuous_subtypeVal lt).prodMk
      ((G.b r).comp q).continuous
  let j (r : Fin 3) : C(U, Sheet G ρ) :=
    ⟨fun y ↦ ⟨(fold' F ρ y, G.b r (q y)), rt r y⟩, (ct r).subtype_mk (rt r)⟩
  have hc (r) : IsLocalHomeomorph ((fun l : Sheet G ρ ↦ l.1.2) ∘ j r) :=
    (G.hb r).isLocalHomeomorph.comp hq
  have eq (r r') (x y : U) (e : j r x = j r' y) : r = r' ∧ x = y := by
    have e₂ : G.b r (q x) = G.b r' (q y) := congrArg (fun l : Sheet G ρ ↦ l.1.2) e
    obtain rfl := G.one _ _ _ _ e₂
    exact ⟨rfl, Subtype.ext (fold'_inj F Q (lt x) (congrArg Subtype.val ((G.hb r).injective e₂))
      (congrArg (fun l : Sheet G ρ ↦ l.1.1) e))⟩
  have hj (r) : IsOpenEmbedding (j r) :=
    ((hc r).of_comp (sheet_local G F Q m) (j r).continuous).isOpenEmbedding_of_injective
      fun x y e ↦ (eq r r x y e).2
  have or (r) : (raise (sheet_local G F Q m) G.u).comap (hj r) =
      (-raise hπ o).comap (within_open U) := by
    have hi := (within_open U).isLocalHomeomorph
    have hv := (within_open (upper h (-1))).isLocalHomeomorph
    calc (raise (sheet_local G F Q m) G.u).comap (hj r)
        = raise (hj r).isLocalHomeomorph (raise (sheet_local G F Q m) G.u) :=
          (raise_eq (hj r) _).symm
      _ = raise ((sheet_local G F Q m).comp (hj r).isLocalHomeomorph) G.u := raise_raise _ _ _
      _ = raise ((G.hb r).isLocalHomeomorph.comp hq) G.u := raise_congr _ _ rfl _
      _ = raise hq (raise (G.hb r).isLocalHomeomorph G.u) := (raise_raise _ _ _).symm
      _ = raise hq (raise hv (-o)) := by rw [raise_eq (G.hb r), G.ub, raise_eq (within_open _)]
      _ = raise (hv.comp hq) (-o) := raise_raise _ _ _
      _ = raise (hπ.comp hi) (-o) := raise_congr _ _ rfl _
      _ = raise hi (raise hπ (-o)) := (raise_raise _ _ _).symm
      _ = (-raise hπ o).comap (within_open U) := by rw [raise_neg, raise_eq (within_open _)]
  have := triple (-raise hπ o) (raise (sheet_local G F Q m) G.u) hn (within_open U) hj or (by
    intro r r' rs
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact rs (eq _ _ _ _ hy).1.symm) hp
  have all : ⋃ r, Set.range (j r) = {l : Sheet G ρ | G.f l.1.2 < t} := by
    ext l
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨r, y, rfl⟩
      exact lt_of_eq_of_lt (G.fb r _) (neg_lt.1 y.2)
    · intro hk
      obtain ⟨r, x, hx⟩ := G.right l.1.2 (lt_of_lt_of_le hk ht)
      have hk : G.f l.1.2 < t := hk
      rw [← hx, G.fb] at hk
      obtain ⟨y, hy, hz⟩ := fold'_all F Q x.2 (z := l.1.1) (by
        rw [← crease_b G F Q m r x, hx]
        exact l.2)
      refine ⟨r, ⟨y, ?_⟩, Subtype.ext (Prod.ext hz ?_)⟩
      · change -t < h (π y)
        rw [hy]
        exact neg_lt.1 hk
      · refine Eq.trans (congrArg (G.b r) (Subtype.ext ?_)) hx
        exact hy
  rw [within_range, flip, all] at this
  exact this

include F Q m R in
/-- The law for the glued manifold gives the law for the base. -/
theorem Model.back (ep : Even p)
    (law : Chiral.Level.total (inter (raise (sheet_local G F Q m) G.u) hn hp) =
      3 * Chiral.Level.total (inter G.u hn hp)) :
    Chiral.Level.total (inter (raise hπ o) hn hp) = 3 * Chiral.Level.total (inter o hn hp) := by
  let v := raise (sheet_local G F Q m) G.u
  have := finite o hn ℚ hp
  have := finite (raise hπ o) hn ℚ hp
  have := finite G.u hn ℚ hp
  have := finite v hn ℚ hp
  obtain ⟨t, l, r, e₁, e₂, e₃, e₄⟩ := Chiral.Level.four
    (inter_symm o hn hp ep) (inter_nondegenerate o hn hp)
    (levels o hn hp (fun x ↦ -h x) h.continuous.neg)
    (inter_symm (raise hπ o) hn hp ep) (inter_nondegenerate (raise hπ o) hn hp)
    (levels (raise hπ o) hn hp (fun y ↦ -h (π y)) (h.comp π).continuous.neg)
    (inter_symm G.u hn hp ep) (inter_nondegenerate G.u hn hp)
    (levels G.u hn hp G.f G.f.continuous)
    (inter_symm v hn hp ep) (inter_nondegenerate v hn hp)
    (levels v hn hp (fun l ↦ G.f l.1.2) (G.f.continuous.comp (by fun_prop)))
    (a := -1) (b := 1) (by norm_num)
  simp only [levels] at e₁ e₂ e₃ e₄
  simp only [lt_neg, neg_lt (b := t)] at e₁ e₂
  rw [G.high hn hp l.le, G.low hn hp r.le] at e₃
  rw [sheet_high G F Q m R hn hp l.le, sheet_low G F Q m hn hp r.le] at e₄
  rw [F.low o hn hπ hp (by linarith)] at e₂
  change Chiral.Level.total (inter v hn hp) = _ at law
  linarith

end Count

end Chiral.Carrier
