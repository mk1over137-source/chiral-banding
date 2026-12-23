-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import Mathlib
public import ChiralBand.Law.Join

@[expose] public section

/-! The signature of three copies joined along a framed surface. -/

set_option backward.isDefEq.respectTransparency false

set_option linter.unusedSectionVars false

noncomputable section

namespace Chiral.Carrier

open Module TopologicalSpace Topology TauCeti ComplexConjugate

section Null

variable {M X E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [TopologicalSpace X]
  [T2Space X] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E M] [ChartedSpace E X] {n : ℕ} (o : HomologicalOrientation M E n)
  (hn : finrank ℝ E = n)

/-- An open piece with a symmetry that reverses the orientation has signature zero. -/
theorem null {i : C(X, M)} (hi : IsOpenEmbedding i) (r : X ≃ₜ X)
    (rev : (o.comap hi).comap r.isOpenEmbedding = -o.comap hi) {p : ℕ} (hp : p + p = n) :
    Chiral.Level.sig (inter o hn hp) (carried o hn ℚ hp (Set.range i)) = 0 := by
  let j : C(X, M) := ⟨i ∘ r, hi.continuous.comp r.continuous⟩
  have hj : IsOpenEmbedding j := hi.comp r.isOpenEmbedding
  have or : (-o).comap hj = o.comap hi := by
    rw [HomologicalOrientation.comap_neg, ← o.comap_comap hi r.isOpenEmbedding, rev, neg_neg]
  have key := single o (-o) hn hi hj or hp
  have eq : Set.range j = Set.range i := r.surjective.range_comp i
  rw [flip, eq] at key
  linarith

/-- The symmetry of an open set that is preserved by a symmetry of the space. -/
def keep (r : X ≃ₜ X) (U : Opens X) (h : ∀ x, x ∈ U ↔ r x ∈ U) : U ≃ₜ U :=
  r.subtype h

theorem keep_rev (u : HomologicalOrientation X E n) (r : X ≃ₜ X)
    (rev : u.comap r.isOpenEmbedding = -u) (U : Opens X) (h : ∀ x, x ∈ U ↔ r x ∈ U) :
    (u.comap (within_open U)).comap (keep r U h).isOpenEmbedding = -u.comap (within_open U) := by
  have k : IsOpenEmbedding (r ∘ within U) := r.isOpenEmbedding.comp (within_open U)
  rw [u.comap_comap_of_comp_eq (within_open U) (keep r U h).isOpenEmbedding k rfl,
    ← u.comap_comap r.isOpenEmbedding (within_open U), rev, HomologicalOrientation.comap_neg]

end Null

variable {Y S E V : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [ChartedSpace E Y] [ChartedSpace V S] [ChartedSpace E (S × ℂ)] {n : ℕ}
  {τ : S × ℂ → Y} {U : C(S, Circle)}

/-- The complement of the closed tube, as an open set. -/
abbrev Outer (hτ : IsOpenEmbedding τ) : Opens Y := ⟨outer τ, outer_open hτ⟩

/-- An orientation of the joined space that agrees with the given one on every
sheet and on the middle part. -/
structure Trio [ChartedSpace E (Join τ U)] (hτ : IsOpenEmbedding τ)
    (o : HomologicalOrientation Y E n) (u : HomologicalOrientation (Join τ U) E n) : Prop where
  mid : u.comap (core_open (U := U) hτ) = (o.comap hτ).comap (within_open (hole S))
  top : ∀ r, u.comap (sheet_open (U := U) hτ r) = o.comap (within_open (Outer hτ))

omit [CompactSpace S] in
theorem slot_open' {A : Type} [TopologicalSpace A] (r : Fin 3) :
    IsOpenEmbedding fun x : A ↦ (x, r) :=
  fst_local.isOpenEmbedding_of_comp (f := fun x : A ↦ (x, r)) IsOpenEmbedding.id (by fun_prop)

/-- The joined space is a closed oriented manifold. -/
theorem join (hτ : IsOpenEmbedding τ) (hV : finrank ℝ V + 2 = n)
    (o : HomologicalOrientation Y E n) :
    ∃ (_ : ChartedSpace E (Join τ U)) (u : HomologicalOrientation (Join τ U) E n),
      Trio hτ o u := by
  let A := hole S
  let B := Outer hτ × Fin 3
  let i : A → Join τ U := core_map τ U
  let j : B → Join τ U := fun k ↦ sheet_map hτ k.2 k.1
  have hi : IsOpenEmbedding i := core_open hτ
  have hj : IsOpenEmbedding j := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
    · exact continuous_prod_of_discrete_right.2 fun r ↦ (sheet_open hτ r).continuous
    · rintro ⟨k, r⟩ ⟨l, s⟩ e
      obtain rfl := sheet_disj hτ e
      exact Prod.ext ((sheet_open hτ r).injective e) rfl
    · intro O hO
      have : j '' O = ⋃ r, sheet_map hτ r '' {k | (k, r) ∈ O} := by
        ext z
        rw [Set.mem_iUnion]
        constructor
        · rintro ⟨⟨k, r⟩, h, rfl⟩
          exact ⟨r, k, h, rfl⟩
        · rintro ⟨r, k, h, rfl⟩
          exact ⟨(k, r), h, rfl⟩
      rw [this]
      exact isOpen_iUnion fun r ↦ (sheet_open hτ r).isOpenMap _ (hO.preimage (by fun_prop))
  let _ : ChartedSpace E B := charts fst_local
  let _ : ChartedSpace E (Join τ U) := made fun z ↦ by
    obtain ⟨p, rfl⟩ | ⟨k, rfl⟩ := join_all hτ z
    · refine ⟨(hi.isLocalHomeomorph.localInverseAt p).trans (chartAt E p), ?_⟩
      simp [i]
    · refine ⟨(hj.isLocalHomeomorph.localInverseAt k).trans (chartAt E k), ?_⟩
      simp [j]
  let u := (o.comap hτ).comap (within_open A)
  let v := raise (fst_local (M := Outer hτ)) (o.comap (within_open (Outer hτ)))
  have agree (a : A) (b : B) (k : i a = j b) :
      k ▸ hi.localOrientationEquiv a n (u a) = hj.localOrientationEquiv b n (v b) := by
    obtain ⟨⟨x, q⟩, hq⟩ := a
    obtain ⟨⟨l, hl⟩, r⟩ := b
    have e₁ : τ (x, pant (U x) q) = l := congrArg (fun z : Join τ U ↦ z.1.1) k
    subst e₁
    have big := (mem_outer hτ.injective).1 hl
    have e₂ : (q : OnePoint ℂ) = spot τ U r (τ (x, pant (U x) q)) :=
      congrArg (fun z : Join τ U ↦ z.1.2) k
    rw [spot_on hτ] at e₂
    have e₂ := OnePoint.coe_injective e₂
    -- The part of the product where the sheets are.
    let W : Opens (S × ℂ) := ⟨{p | 3 < ‖p.2‖}, isOpen_lt continuous_const (by fun_prop)⟩
    let f' (s : Fin 3) : W → A := fun p ↦ ⟨(p.1.1, leaf (U p.1.1) s p.1.2), leaf_holes _ _ p.2.le⟩
    let f : W → A := f' r
    let g : W → B := fun p ↦ (⟨τ p.1, (mem_outer hτ.injective).2 p.2⟩, r)
    have nz (p : W) : p.1.2 ≠ 0 := fun h ↦ by
      have := p.2
      change 3 < ‖p.1.2‖ at this
      rw [h] at this
      norm_num at this
    have hf (s : Fin 3) : IsOpenEmbedding (within A ∘ f' s) ∧
        ∀ h : IsOpenEmbedding (within A ∘ f' s), (o.comap hτ).comap h =
          (o.comap hτ).comap (within_open W) := by
      have sub : W ≤ off S := fun p hp ↦ nz ⟨p, hp⟩
      have two (ε : ℝ) (h : within A ∘ f' s = hop S (3 / 4) U ε ∘ nest sub) :
          IsOpenEmbedding (within A ∘ f' s) ∧ ∀ h : IsOpenEmbedding (within A ∘ f' s),
            (o.comap hτ).comap h = (o.comap hτ).comap (within_open W) := by
        have ho := hop_open (X := S) (c := 3 / 4) (by norm_num) U ε
        refine ⟨h ▸ ho.comp (nest_open sub), fun k ↦ ?_⟩
        rw [(o.comap hτ).comap_congr k (ho.comp (nest_open sub)) h,
          ← (o.comap hτ).comap_comap ho (nest_open sub), hop_same (V := V) hV (by norm_num) U ε]
        exact (o.comap hτ).comap_comap_of_comp_eq _ _ _ rfl
      match s with
      | 0 =>
        have : within A ∘ f' 0 = within W := rfl
        exact ⟨this ▸ within_open W, fun h ↦ (o.comap hτ).comap_congr _ _ this⟩
      | 1 =>
        refine two 1 (funext fun p ↦ Prod.ext rfl ?_)
        change (1 + (3 / 4 : ℝ) * (U p.1.1 : ℂ) * (p.1.2)⁻¹ : ℂ) = ((1 : ℝ) : ℂ) + _
        rw [Complex.ofReal_one]
        rfl
      | 2 =>
        refine two (-1) (funext fun p ↦ Prod.ext rfl ?_)
        change (-1 + (3 / 4 : ℝ) * (U p.1.1 : ℂ) * (p.1.2)⁻¹ : ℂ) = ((-1 : ℝ) : ℂ) + _
        rw [Complex.ofReal_neg, Complex.ofReal_one]
        rfl
    have hf := hf r
    have cf : Continuous f := continuous_induced_rng.2 hf.1.continuous
    have hf' : IsOpenEmbedding f :=
      (within_open A).isLocalHomeomorph.isOpenEmbedding_of_comp hf.1 cf
    let g₀ : W → Outer hτ := fun p ↦ ⟨τ p.1, (mem_outer hτ.injective).2 p.2⟩
    have hw : IsOpenEmbedding (within (Outer hτ) ∘ g₀) := hτ.comp (within_open W)
    have hg₀ : IsOpenEmbedding g₀ := (within_open _).isLocalHomeomorph.isOpenEmbedding_of_comp hw
      (continuous_induced_rng.2 hw.continuous)
    have hg : IsOpenEmbedding g := (slot_open' r).comp hg₀
    have fg : i ∘ f = j ∘ g := funext fun p ↦ Subtype.ext (meet hτ r p.1.1 p.2.le)
    have or : u.comap hf' = v.comap hg := by
      calc u.comap hf' = (o.comap hτ).comap hf.1 := (o.comap hτ).comap_comap_of_comp_eq _ _ _ rfl
        _ = (o.comap hτ).comap (within_open W) := hf.2 _
        _ = o.comap hw := o.comap_comap_of_comp_eq _ _ _ rfl
        _ = (o.comap (within_open (Outer hτ))).comap hg₀ :=
          (o.comap_comap_of_comp_eq _ _ _ rfl).symm
        _ = v.comap hg := (raise_comap fst_local _ hg hg₀).symm
    have key := overlap hi hj u v hf' hg fg or ⟨(x, pant (U x) q), big⟩
    have fa : f ⟨(x, pant (U x) q), big⟩ = ⟨(x, q), hq⟩ := Subtype.ext (Prod.ext rfl e₂.symm)
    rw [fa] at key
    exact key k
  obtain ⟨w, wa, wb⟩ := joint hi hj (join_all hτ) u v agree
  refine ⟨inferInstance, w, wa, fun r ↦ ?_⟩
  have := w.comap_comap_of_comp_eq hj (slot_open' (A := Outer hτ) r) (sheet_open hτ r) rfl
  rw [← this, wb]
  refine (raise_comap fst_local _ (slot_open' r) IsOpenEmbedding.id).trans ?_
  exact HomologicalOrientation.comap_id _

/-- The size of the normal coordinate, squeezed into the unit interval. -/
def ratio (r : ℝ) : ℝ := r / (1 + r)

theorem ratio_mono {r s : ℝ} (hr : 0 ≤ r) (h : r ≤ s) : ratio r ≤ ratio s := by
  rw [ratio, ratio, div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

/-- The size of the normal coordinate, one off the tube. -/
def rad (τ : S × ℂ → Y) : Y → ℝ := Function.extend τ (fun p ↦ ratio ‖p.2‖) fun _ ↦ 1

theorem rad_on (hτ : IsOpenEmbedding τ) (p : S × ℂ) : rad τ (τ p) = ratio ‖p.2‖ :=
  hτ.injective.extend_apply _ _ _

theorem rad_off {k : Y} (h : k ∉ Set.range τ) : rad τ k = 1 := Function.extend_apply' _ _ _ h

theorem rad_cont (hτ : IsOpenEmbedding τ) : Continuous (rad τ) := by
  refine continuous_iff_continuousAt.2 fun k ↦ ?_
  by_cases h : k ∈ Set.range τ
  · obtain ⟨p, rfl⟩ := h
    have : Continuous fun p : S × ℂ ↦ ‖p.2‖ := by fun_prop
    exact extend_on hτ _ (this.div (continuous_const.add this)
      fun p ↦ (by positivity : 1 + ‖p.2‖ ≠ 0)).continuousAt
  · refine extend_off hτ h fun O hO ↦ ?_
    obtain ⟨ε, hε, sub⟩ := Metric.mem_nhds_iff.1 hO
    refine ⟨ε⁻¹, fun p hp ↦ sub ?_⟩
    have pos : 0 < ‖p.2‖ := (inv_pos.2 hε).trans hp
    rw [Metric.mem_ball, dist_eq_norm, ratio, div_sub_one (by linarith), Real.norm_eq_abs, abs_div,
      abs_of_pos (show 0 < 1 + ‖p.2‖ by linarith), div_lt_iff₀ (by linarith),
      show ‖p.2‖ - (1 + ‖p.2‖) = -1 by ring, abs_neg, abs_one]
    have := (inv_lt_iff_one_lt_mul₀ hε).1 hp
    linarith

variable (hτ : IsOpenEmbedding τ) (o : HomologicalOrientation Y E n) (hn : finrank ℝ E = n)

include hτ in
/-- Below every level the tube carries no signature. -/
theorem tube_null (hV : finrank ℝ V + 2 = n) {p : ℕ} (hp : p + p = n) {t : ℝ} (ht : t ≤ 1) :
    Chiral.Level.sig (inter o hn hp) (carried o hn ℚ hp {k | rad τ k < t}) = 0 := by
  let W : Opens (S × ℂ) := ⟨{p | ratio ‖p.2‖ < t}, by
    have : Continuous fun p : S × ℂ ↦ ‖p.2‖ := by fun_prop
    exact isOpen_lt (this.div (continuous_const.add this)
      fun p ↦ (by positivity : 1 + ‖p.2‖ ≠ 0)) continuous_const⟩
  let i : C(W, Y) := ⟨fun p ↦ τ p, hτ.continuous.comp continuous_subtypeVal⟩
  have hi : IsOpenEmbedding i := hτ.comp (within_open W)
  have hW (p : S × ℂ) : p ∈ W ↔ bar S p ∈ W := by
    change ratio ‖p.2‖ < t ↔ ratio ‖conj p.2‖ < t
    rw [Complex.norm_conj]
  have e : o.comap hi = (o.comap hτ).comap (within_open W) :=
    (o.comap_comap_of_comp_eq hτ (within_open W) hi rfl).symm
  have key := null o hn hi (keep (bar S) W hW)
    (e ▸ keep_rev (o.comap hτ) (bar S) (bar_rev (V := V) hV _) W hW) hp
  have all : Set.range i = {k | rad τ k < t} := by
    ext k
    constructor
    · rintro ⟨p, rfl⟩
      change rad τ (τ p) < t
      rw [rad_on hτ]
      exact p.2
    · intro hk
      by_cases h : k ∈ Set.range τ
      · obtain ⟨p, rfl⟩ := h
        have hk : rad τ (τ p) < t := hk
        rw [rad_on hτ] at hk
        exact ⟨⟨p, hk⟩, rfl⟩
      · have hk : rad τ k < t := hk
        rw [rad_off h] at hk
        exact absurd hk (not_lt.2 ht)
  rwa [all] at key

variable [ChartedSpace E (Join τ U)] {u : HomologicalOrientation (Join τ U) E n}

/-- The first coordinate of the joined space. -/
def under (τ : S × ℂ → Y) (U : C(S, Circle)) : C(Join τ U, Y) :=
  ⟨fun z ↦ z.1.1, continuous_fst.comp continuous_subtypeVal⟩

namespace Trio

variable (T : Trio hτ o u)

include T

theorem low (hV : finrank ℝ V + 2 = n) [CompactSpace (Join τ U)] {p : ℕ} (hp : p + p = n) {t : ℝ}
    (ht : t ≤ 1) :
    Chiral.Level.sig (inter u hn hp) (carried u hn ℚ hp {z | rad τ (under τ U z) < t}) = 0 := by
  have cr : Continuous fun p : hole S ↦ ratio ‖pant (U p.1.1) p.1.2‖ := by
    have : Continuous fun p : hole S ↦ ‖pant (U p.1.1) p.1.2‖ :=
      (pant_cont.comp_continuous (f := fun p : hole S ↦ (U p.1.1, p.1.2)) (by fun_prop)
        fun p ↦ p.2).norm
    exact this.div (continuous_const.add this) fun p ↦ by positivity
  let W : Opens (S × ℂ) := ⟨{p | p.2 ∈ Holes ∧ ratio (size p.2) < t}, by
    have := (hole S).isOpenEmbedding'.isOpenMap _ (isOpen_lt cr (continuous_const (y := t)))
    convert this using 1
    ext p
    constructor
    · rintro ⟨a, b⟩
      refine ⟨⟨p, a⟩, ?_, rfl⟩
      change ratio ‖pant (U p.1) p.2‖ < t
      rwa [pant_norm]
    · rintro ⟨⟨q, a⟩, b, rfl⟩
      have b : ratio ‖pant (U q.1) q.2‖ < t := b
      rw [pant_norm] at b
      exact ⟨a, b⟩⟩
  have sub : W ≤ hole S := fun p hp ↦ hp.1
  let i : C(W, Join τ U) := ⟨fun p ↦ core_map τ U (nest sub p),
    (core_open hτ).continuous.comp (nest sub).continuous⟩
  have hi : IsOpenEmbedding i := (core_open hτ).comp (nest_open sub)
  have hW (p : S × ℂ) : p ∈ W ↔ bar S p ∈ W := by
    change (p.2 ∈ Holes ∧ ratio (size p.2) < t) ↔ (conj p.2 ∈ Holes ∧ ratio (size (conj p.2)) < t)
    rw [size_conj]
    refine and_congr_left fun _ ↦ ?_
    change (p.2 ≠ 1 ∧ p.2 ≠ -1) ↔ (conj p.2 ≠ 1 ∧ conj p.2 ≠ -1)
    have a : conj p.2 = 1 ↔ p.2 = 1 := by
      rw [← map_one conj, (starRingEnd ℂ).injective.eq_iff, map_one]
    have b : conj p.2 = -1 ↔ p.2 = -1 := by
      rw [← (starRingEnd ℂ).injective.eq_iff, map_neg, map_one, Complex.conj_conj]
    rw [Ne, Ne, Ne, Ne, a, b]
  have e : u.comap hi = (o.comap hτ).comap (within_open W) := by
    refine (u.comap_comap_of_comp_eq (core_open hτ) (nest_open sub) hi rfl).symm.trans ?_
    rw [T.mid]
    exact (o.comap hτ).comap_comap_of_comp_eq _ _ _ rfl
  have key := null u hn hi (keep (bar S) W hW)
    (e ▸ keep_rev (o.comap hτ) (bar S) (bar_rev (V := V) hV _) W hW) hp
  have all : Set.range i = {z | rad τ (under τ U z) < t} := by
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      change rad τ (τ (p.1.1, pant (U p.1.1) p.1.2)) < t
      rw [rad_on hτ, pant_norm]
      exact p.2.2
    · intro hz
      have hz : rad τ z.1.1 < t := hz
      obtain ⟨p, rfl⟩ | ⟨⟨k, r⟩, rfl⟩ := join_all hτ z
      · have hz : rad τ (τ (p.1.1, pant (U p.1.1) p.1.2)) < t := hz
        rw [rad_on hτ, pant_norm] at hz
        exact ⟨⟨p.1, p.2, hz⟩, rfl⟩
      · have hz : rad τ k < t := hz
        by_cases h : (k : Y) ∈ Set.range τ
        · obtain ⟨⟨x, v⟩, h⟩ := h
          have hv : 3 < ‖v‖ := (mem_outer hτ.injective).1 (h.symm ▸ k.2)
          rw [← h, rad_on hτ] at hz
          have hs : ratio (size (leaf (U x) r v)) < t := by
            rwa [← pant_norm (U x), pant_leaf _ _ hv.le]
          have same : middle τ U (x, leaf (U x) r v) = plate τ U r k := by
            rw [meet hτ r x hv.le, h]
          exact ⟨⟨(x, leaf (U x) r v), leaf_holes _ _ hv.le, hs⟩, Subtype.ext same⟩
        · rw [rad_off h] at hz
          exact absurd hz (not_lt.2 ht)
  rwa [all] at key

theorem high [CompactSpace (Join τ U)] {p : ℕ} (hp : p + p = n) {t : ℝ} (ht : 3 / 4 ≤ t) :
    Chiral.Level.sig (inter u hn hp) (carried u hn ℚ hp {z | t < rad τ (under τ U z)}) =
      3 * Chiral.Level.sig (inter o hn hp) (carried o hn ℚ hp {k | t < rad τ k}) := by
  let W : Opens Y := ⟨{k | t < rad τ k}, isOpen_lt continuous_const (rad_cont hτ)⟩
  have sub : W ≤ Outer hτ := by
    intro k hk
    by_cases h : k ∈ Set.range τ
    · obtain ⟨p, rfl⟩ := h
      refine (mem_outer hτ.injective).2 (not_le.1 fun c ↦ ?_)
      have hk : t < rad τ (τ p) := hk
      rw [rad_on hτ] at hk
      have := ratio_mono (norm_nonneg _) c
      rw [show ratio 3 = 3 / 4 by norm_num [ratio]] at this
      linarith
    · exact outer_off h
  let j (r : Fin 3) : C(W, Join τ U) := ⟨fun k ↦ sheet_map hτ r (nest sub k),
    (sheet_open hτ r).continuous.comp (nest sub).continuous⟩
  have hj (r) : IsOpenEmbedding (j r) := (sheet_open hτ r).comp (nest_open sub)
  have or (r) : u.comap (hj r) = o.comap (within_open W) := by
    refine (u.comap_comap_of_comp_eq (sheet_open hτ r) (nest_open sub) (hj r) rfl).symm.trans ?_
    rw [T.top]
    exact o.comap_comap_of_comp_eq _ _ _ rfl
  have key := triple o u hn (within_open W) hj or (fun r s rs ↦ by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨k, rfl⟩ ⟨l, h⟩
    exact rs (sheet_disj hτ h).symm) hp
  have all : ⋃ r, Set.range (j r) = {z | t < rad τ (under τ U z)} := by
    ext z
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨r, k, rfl⟩
      exact k.2
    · intro hz
      obtain ⟨r, hr⟩ := on_plate hτ z.2 (sub hz)
      exact ⟨r, ⟨z.1.1, hz⟩, Subtype.ext hr⟩
  rw [all, within_range] at key
  exact key

/-- The signature of three copies joined along a framed surface. -/
theorem law (hV : finrank ℝ V + 2 = n) [CompactSpace (Join τ U)] {p : ℕ} (hp : p + p = n)
    (ep : Even p) :
    Chiral.Level.total (inter u hn hp) = 3 * Chiral.Level.total (inter o hn hp) := by
  obtain ⟨t, l, r, e₁, e₂⟩ := additive o hn u hn hp hp ep ep (rad τ) (rad_cont hτ)
    (fun z ↦ rad τ (under τ U z)) ((rad_cont hτ).comp (under τ U).continuous)
    (a := 3 / 4) (b := 1) (by norm_num)
  rw [tube_null (V := V) hτ o hn hV hp r.le] at e₁
  rw [T.low (V := V) hτ o hn hV hp r.le, T.high hτ o hn hp l.le] at e₂
  linarith

end Trio

end Chiral.Carrier
