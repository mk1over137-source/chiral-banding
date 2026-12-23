-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import Mathlib
public import ChiralBand.Law.FoldLaw
public import ChiralBand.Law.Loose
public import ChiralBand.Law.Atlas

@[expose] public section

/-! The signature law from local conditions.

`N → M` is a triple cover of a closed oriented manifold of dimension four that
is trivial over `{h < 1}`. The functions `z` and `w` on `N` turn with the sheets
and have no common zero over `{0 ≤ h}`. Near the zeros of `z` over `{0 ≤ h}`
there are charts of class `C¹` in which `v = z / w` is a submersion, and near
those on the wall `{h = 0}` the reflection `ρ` is of class `C¹` and keeps `v`.
Then the signature of `N` is three times that of `M` (`Local.law`). -/

set_option backward.isDefEq.respectTransparency false

set_option linter.unusedSectionVars false

noncomputable section

namespace Chiral.Carrier

open Module TopologicalSpace Topology TauCeti ComplexConjugate

variable {M N K E V : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [TopologicalSpace K] [T2Space K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [ChartedSpace E M] [ChartedSpace E N] [ChartedSpace E K]
  {n : ℕ} {π : C(N, M)} {h : C(M, ℝ)} {s : Fin 3 → M → N} {ρ : M → M}
  {o : HomologicalOrientation M E n} {θ : M → Circle} {σ : Fin 3 → N → N}
  {𝒜 : (V → M) → V → Prop} {z w : C(N, ℂ)} {v : M → ℂ} {ω : ℂ}

/-- The local conditions of the signature law. -/
structure Local (π : C(N, M)) (h : C(M, ℝ)) (ρ : M → M) (σ : Fin 3 → N → N) (ω : ℂ)
    (𝒜 : (V → M) → V → Prop) (z w : C(N, ℂ)) (v : M → ℂ) : Prop where
  soft : Soft 𝒜
  surj : Function.Surjective π
  turns : Turns π σ
  root : IsPrimitiveRoot ω 3
  turn_z : ∀ j y, z (σ j y) = ω ^ (j : ℕ) * z y
  turn_w : ∀ j y, w (σ j y) = ω ^ (j : ℕ) * w y
  ne : ∀ y, 0 ≤ h (π y) → z y ≠ 0 ∨ w y ≠ 0
  quot : ∀ y, v (π y) = z y / w y
  reg : ∀ y, 0 ≤ h (π y) → z y = 0 → ∃ q u, 𝒜 q u ∧ q u = π y ∧ ContDiffAt ℝ 1 (v ∘ q) u ∧
    Function.Surjective (fderiv ℝ (v ∘ q) u)
  wall : ∀ y, h (π y) = 0 → z y = 0 → ∀ᶠ x in 𝓝 (π y), Fits 𝒜 ρ x ∧ v (ρ x) = v x

namespace Local

variable (H : Local π h ρ σ ω 𝒜 z w v)

include H

theorem pow_ne (j : ℕ) : ω ^ j ≠ 0 := pow_ne_zero _ (H.root.ne_zero (by norm_num))

theorem pow_root (j : ℕ) : (ω ^ j) ^ 3 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, H.root.pow_eq_one, one_pow]

theorem pow_inj {i j : Fin 3} (e : ω ^ (i : ℕ) = ω ^ (j : ℕ)) : i = j :=
  Fin.ext (H.root.pow_inj i.2 j.2 e)

/-- The two functions on the pulled back cover. -/
theorem duo {K' : Type} [TopologicalSpace K'] {c : K' → M} (hc : ∀ k, 0 ≤ h (c k))
    {πL : C(Function.Pullback π c, K')} (e : ∀ l, πL l = l.1.2) {zL wL : C(Function.Pullback π c, ℂ)}
    (hz : ∀ l, zL l = z l.1.1) (hw : ∀ l, wL l = w l.1.1) : Duo πL zL wL := by
  refine ⟨fun k ↦ ?_, fun l ↦ ?_, fun l a ha ↦ ?_, fun l l' k ↦ ?_, fun l l' k k₁ k₂ ↦ ?_⟩
  · obtain ⟨y, hy⟩ := H.surj (c k)
    exact ⟨⟨(y, k), hy⟩, e _⟩
  · rw [hz, hw]
    refine H.ne _ ?_
    rw [show π l.1.1 = c l.1.2 from l.2]
    exact hc _
  · obtain ⟨j, hj, rfl⟩ := H.root.eq_pow_of_pow_eq_one ha
    refine ⟨⟨(σ ⟨j, hj⟩ l.1.1, l.1.2), (H.turns.foot _ _).trans l.2⟩, ?_, ?_, ?_⟩
    · rw [e, e]
    · rw [hz, hz, H.turn_z]
    · rw [hw, hw, H.turn_w]
  · rw [e, e] at k
    obtain ⟨j, hj⟩ := H.turns.all l.1.1 l'.1.1 (by
      rw [show π l.1.1 = c l.1.2 from l.2, show π l'.1.1 = c l'.1.2 from l'.2, k])
    exact ⟨ω ^ (j : ℕ), H.pow_root _, by rw [hz, hz, ← hj, H.turn_z],
      by rw [hw, hw, ← hj, H.turn_w]⟩
  · rw [e, e] at k
    obtain ⟨j, hj⟩ := H.turns.all l.1.1 l'.1.1 (by
      rw [show π l.1.1 = c l.1.2 from l.2, show π l'.1.1 = c l'.1.2 from l'.2, k])
    obtain ⟨i, hi⟩ := H.turns.all l.1.1 l.1.1 rfl
    have ij : ω ^ (i : ℕ) = ω ^ (j : ℕ) := by
      rw [hz, hz] at k₁
      rw [hw, hw] at k₂
      have a := H.turn_z i l.1.1
      have b := H.turn_w i l.1.1
      have a' := H.turn_z j l.1.1
      have b' := H.turn_w j l.1.1
      rw [hi] at a b
      rw [hj] at a' b'
      have : z l.1.1 ≠ 0 ∨ w l.1.1 ≠ 0 := by
        refine H.ne _ ?_
        rw [show π l.1.1 = c l.1.2 from l.2]
        exact hc _
      rcases this with t | t
      · exact mul_right_cancel₀ t (by rw [← a, ← a', k₁])
      · exact mul_right_cancel₀ t (by rw [← b, ← b', k₂])
    have : l.1.1 = l'.1.1 := by rw [← hi, ← hj, H.pow_inj ij]
    exact Subtype.ext (Prod.ext this k)

/-- Values of `w` over nearby points agree up to a cube root of one. -/
theorem close {K' : Type} [TopologicalSpace K'] (hπ : IsLocalHomeomorph π) {c : K' → M}
    (hc : Continuous c) {k : K'} (hk : ∀ y, π y = c k → w y ≠ 0) :
    ∀ᶠ p in 𝓝 (k, k), ∀ y y', π y = c p.1 → π y' = c p.2 →
      ∃ a : ℂ, a ^ 3 = 1 ∧ ‖w y' - a * w y‖ ≤ 1 / 8 * ‖w y‖ := by
  obtain ⟨y₀, h₀⟩ := H.surj (c k)
  have w₀ := norm_pos_iff.2 (hk y₀ h₀)
  let U : Set N := {y | ‖w y - w y₀‖ < ‖w y₀‖ / 20}
  have hU : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have nb : π '' U ∈ 𝓝 (c k) :=
    (hπ.isOpenMap _ hU).mem_nhds ⟨y₀, by simp [U, norm_pos_iff.1 w₀], h₀⟩
  have t₁ : ∀ᶠ p in 𝓝 (k, k), c p.1 ∈ π '' U :=
    (hc.comp continuous_fst).continuousAt.eventually_mem nb
  have t₂ : ∀ᶠ p in 𝓝 (k, k), c p.2 ∈ π '' U :=
    (hc.comp continuous_snd).continuousAt.eventually_mem nb
  filter_upwards [t₁, t₂] with p ⟨y₁, h₁, e₁⟩ ⟨y₂, h₂, e₂⟩ y y' hy hy'
  obtain ⟨j, rfl⟩ := H.turns.all y₁ y (e₁.trans hy.symm)
  obtain ⟨i, rfl⟩ := H.turns.all y₂ y' (e₂.trans hy'.symm)
  refine ⟨ω ^ (i : ℕ) * (ω ^ (j : ℕ))⁻¹, ?_, ?_⟩
  · rw [mul_pow, inv_pow, H.pow_root, H.pow_root, inv_one, one_mul]
  · rw [H.turn_w, H.turn_w]
    have := H.pow_ne j
    have e : ω ^ (i : ℕ) * w y₂ - ω ^ (i : ℕ) * (ω ^ (j : ℕ))⁻¹ * (ω ^ (j : ℕ) * w y₁) =
        ω ^ (i : ℕ) * ((w y₂ - w y₀) - (w y₁ - w y₀)) := by
      field_simp
      ring
    rw [e, norm_mul, norm_mul, unit_norm (H.pow_root i), unit_norm (H.pow_root j), one_mul, one_mul]
    have a := norm_sub_le (w y₂ - w y₀) (w y₁ - w y₀)
    have b : ‖w y₀‖ ≤ ‖w y₁‖ + ‖w y₁ - w y₀‖ := by
      have := norm_sub_le (w y₁) (w y₁ - w y₀)
      rwa [sub_sub_cancel] at this
    have h₁ : ‖w y₁ - w y₀‖ < ‖w y₀‖ / 20 := h₁
    have h₂ : ‖w y₂ - w y₀‖ < ‖w y₀‖ / 20 := h₂
    linarith

end Local

section Glued

variable {hπ : IsLocalHomeomorph π} (G : Model hπ o h θ K)

/-- The reflection is `C¹` at the point and at its mirror image. -/
def Good (𝒜 : (V → M) → V → Prop) (ρ : M → M) (x : M) : Prop := Fits 𝒜 ρ x ∧ Fits 𝒜 ρ (ρ x)

/-- The partial homeomorphisms from the glued manifold to the base. -/
def Leaves (𝒜 : (V → M) → V → Prop) (ρ : M → M) : Set (OpenPartialHomeomorph K M) :=
  {J | (∀ k ∈ J.source, 0 < G.f k ∧ ∃ y, G.a y = k ∧ J k = π y) ∨
    ∃ r, ∀ k ∈ J.source, ∃ x, G.b r x = k ∧ J k = x ∧ (0 < h x ∨ Good 𝒜 ρ x)}

variable (F : Flat h π s) (Q : Mirror h o ρ) (m : Meets hπ G s ρ)

include F Q m in
theorem leaves_fit (A : Soft 𝒜) : Soft (Over 𝒜 (Leaves G 𝒜 ρ)) := by
  refine soft_over A fun J hJ J' hJ' k h₁ h₂ ⟨q, u, a, e⟩ ↦ ?_
  have near : ∀ᶠ x in 𝓝 (J k), x ∈ J.target ∧ J.symm x ∈ J'.source := by
    have a₁ : ∀ᶠ x in 𝓝 (J k), x ∈ J.target := J.open_target.mem_nhds (J.map_source h₁)
    have a₂ : ∀ᶠ x in 𝓝 (J k), J.symm x ∈ J'.source :=
      (J.continuousAt_symm (J.map_source h₁)).eventually_mem
        (J'.open_source.mem_nhds (by rwa [J.left_inv h₁]))
    exact a₁.and a₂
  have same (S : ∀ k ∈ J.source, k ∈ J'.source → J' k = J k) :
      Fits 𝒜 (fun x ↦ J' (J.symm x)) (J k) := by
    rw [← e]
    refine (Fits.refl a).congr A ?_
    rw [e]
    filter_upwards [near] with x hx
    rw [S _ (J.map_target hx.1) hx.2, J.right_inv hx.1]
    rfl
  have flip (S : ∀ k ∈ J.source, k ∈ J'.source → J' k = ρ (J k)) (f : Fits 𝒜 ρ (J k)) :
      Fits 𝒜 (fun x ↦ J' (J.symm x)) (J k) := by
    refine f.congr A ?_
    filter_upwards [near] with x hx
    rw [S _ (J.map_target hx.1) hx.2, J.right_inv hx.1]
  have cross {y : upper (h.comp π) (-1)} {r : Fin 3} {x : upper h (-1)} (e : G.a y = G.b r x) :
      π y = ρ x ∧ ρ (π y) = x := by
    obtain ⟨lt, e⟩ := m _ _ _ e
    have hx : (x : M) ∈ collar h := ⟨x.2, lt⟩
    have : π y = ρ x := by rw [e, F.sec _ _ (Q.maps hx).2]
    exact ⟨this, by rw [this, Q.inv _ hx]⟩
  have good {k : K} {r : Fin 3} {x : upper h (-1)} (e : G.b r x = k) (pos : 0 < G.f k)
      (g : 0 < h x ∨ Good 𝒜 ρ x) : Good 𝒜 ρ x := by
    refine g.resolve_left fun c ↦ ?_
    rw [← e, G.fb] at pos
    linarith
  rcases hJ with hJ | ⟨r, hJ⟩ <;> rcases hJ' with hJ' | ⟨r', hJ'⟩
  · refine same fun k h₁ h₂ ↦ ?_
    obtain ⟨-, y, e₁, e₂⟩ := hJ k h₁
    obtain ⟨-, y', e₃, e₄⟩ := hJ' k h₂
    rw [e₂, e₄, G.ha.injective (e₁.trans e₃.symm)]
  · refine flip (fun k h₁ h₂ ↦ ?_) ?_
    · obtain ⟨-, y, e₁, e₂⟩ := hJ k h₁
      obtain ⟨x, e₃, e₄, -⟩ := hJ' k h₂
      rw [e₂, e₄, (cross (e₁.trans e₃.symm)).2]
    · obtain ⟨p, y, e₁, e₂⟩ := hJ k h₁
      obtain ⟨x, e₃, e₄, g⟩ := hJ' k h₂
      rw [e₂, (cross (e₁.trans e₃.symm)).1]
      exact (good e₃ p g).2
  · refine flip (fun k h₁ h₂ ↦ ?_) ?_
    · obtain ⟨x, e₃, e₄, -⟩ := hJ k h₁
      obtain ⟨-, y, e₁, e₂⟩ := hJ' k h₂
      rw [e₂, e₄, (cross (e₁.trans e₃.symm)).1]
    · obtain ⟨x, e₃, e₄, g⟩ := hJ k h₁
      obtain ⟨p, y, e₁, e₂⟩ := hJ' k h₂
      rw [e₄]
      exact (good e₃ p g).1
  · refine same fun k h₁ h₂ ↦ ?_
    obtain ⟨x, e₁, e₂, -⟩ := hJ k h₁
    obtain ⟨x', e₃, e₄, -⟩ := hJ' k h₂
    rw [e₂, e₄, b_inj G (e₁.trans e₃.symm)]

variable (H : Local π h ρ σ ω 𝒜 z w v)

/-- A chart of the base and a leaf give a chart of the glued manifold. -/
theorem chart_of (A : Soft 𝒜) {𝒥 : Set (OpenPartialHomeomorph K M)} {J : OpenPartialHomeomorph K M}
    (hJ : J ∈ 𝒥) {k : K} (hk : k ∈ J.source) {q : V → M} {u : V} (a : 𝒜 q u) (e : q u = J k)
    {v : M → ℂ} {v' : K → ℂ} (c : ContDiffAt ℝ 1 (v ∘ q) u)
    (d : Function.Surjective (fderiv ℝ (v ∘ q) u)) (near : ∀ᶠ l in 𝓝 k, v' l = v (J l)) :
    ∃ q u, Over 𝒜 𝒥 q u ∧ q u = k ∧ ContDiffAt ℝ 1 (v' ∘ q) u ∧
      Function.Surjective (fderiv ℝ (v' ∘ q) u) := by
  have t : q u ∈ J.target := e ▸ J.map_source hk
  have e' : J.symm (q u) = k := by rw [e, J.left_inv hk]
  have ct : Filter.Tendsto (fun x ↦ J.symm (q x)) (𝓝 u) (𝓝 k) := by
    have : ContinuousAt (fun x ↦ J.symm (q x)) u := (J.continuousAt_symm t).comp (A.cont a)
    rwa [ContinuousAt, e'] at this
  have eq : v' ∘ (fun x ↦ J.symm (q x)) =ᶠ[𝓝 u] v ∘ q := by
    filter_upwards [ct.eventually near, (A.cont a).eventually_mem (J.open_target.mem_nhds t)]
      with x h₁ h₂
    simp only [Function.comp_apply, h₁, J.right_inv h₂]
  refine ⟨fun x ↦ J.symm (q x), u, ⟨q, J, hJ, a, t, Filter.Eventually.of_forall fun _ ↦ rfl⟩, e',
    c.congr_of_eventuallyEq eq, ?_⟩
  rw [eq.fderiv_eq]
  exact d

include F Q m H in
/-- At the zeros of the folded function there are charts in which it is a submersion. -/
theorem glued_reg {k : K} (hk : ∃ y, π y = crease G ρ k ∧ z y = 0) :
    ∃ q u, Over 𝒜 (Leaves G 𝒜 ρ) q u ∧ q u = k ∧ ContDiffAt ℝ 1 ((v ∘ crease G ρ) ∘ q) u ∧
      Function.Surjective (fderiv ℝ ((v ∘ crease G ρ) ∘ q) u) := by
  obtain ⟨y, hy, hz⟩ := hk
  have h₀ : 0 ≤ h (π y) := by
    rw [hy, crease_height G F Q m]
    exact abs_nonneg _
  obtain ⟨q, u, a, b, c, d⟩ := H.reg y h₀ hz
  by_cases pos : 0 < G.f k
  · obtain ⟨y₀, rfl⟩ := G.left k (by linarith)
    have hc : IsLocalHomeomorph (π ∘ within (upper (h.comp π) (-1))) :=
      hπ.comp (within_open _).isLocalHomeomorph
    obtain ⟨e, he, ee⟩ := hc y₀
    have : Nonempty (upper (h.comp π) (-1)) := ⟨y₀⟩
    let J := ((G.ha.toOpenPartialHomeomorph G.a).symm.trans e).restr {k | 0 < G.f k}
    have op : IsOpen {k | 0 < G.f k} := isOpen_lt continuous_const G.f.continuous
    have src {l : K} (hl : l ∈ J.source) : 0 < G.f l ∧ ∃ y, G.a y = l ∧ J l = π y := by
      have h₂ : 0 < G.f l := interior_subset (s := {k | 0 < G.f k}) hl.2
      obtain ⟨y, rfl⟩ := G.left l (by linarith)
      refine ⟨h₂, y, rfl, ?_⟩
      change e ((G.ha.toOpenPartialHomeomorph G.a).symm (G.a y)) = _
      rw [G.ha.toOpenPartialHomeomorph_left_inv]
      exact (congrFun ee y).symm
    have hJ : J ∈ Leaves G 𝒜 ρ := Or.inl fun l hl ↦ src hl
    have mem : G.a y₀ ∈ J.source := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp
      · change (G.ha.toOpenPartialHomeomorph G.a).symm (G.a y₀) ∈ e.source
        rw [G.ha.toOpenPartialHomeomorph_left_inv]
        exact he
      · rw [op.interior_eq]
        exact pos
    have key {l : K} (hl : l ∈ J.source) : crease G ρ l = J l := by
      obtain ⟨p, y, rfl, e₂⟩ := src hl
      rw [G.fa] at p
      rw [crease_a, e₂, fold, ite_eq_left p.le]
    exact chart_of H.soft hJ mem a (by rw [b, hy, key mem]) c d
      (Filter.eventually_of_mem (J.open_source.mem_nhds mem) fun l hl ↦ congrArg v (key hl))
  · obtain ⟨r, x, rfl⟩ := G.right k (by linarith)
    have hx : 0 ≤ h x := by
      rw [G.fb] at pos
      linarith
    have cx : crease G ρ (G.b r x) = x := by
      rw [crease_b G F Q m, fold, ite_eq_left hx]
    have : Nonempty (upper h (-1)) := ⟨x⟩
    let W : Set (upper h (-1)) := {x | 0 < h x ∨ ∀ᶠ t in 𝓝 (x : M), Good 𝒜 ρ t}
    have oW : IsOpen W := by
      have a : IsOpen {x : upper h (-1) | 0 < h x} :=
        isOpen_lt continuous_const (h.continuous.comp continuous_subtypeVal)
      have b : IsOpen {x : upper h (-1) | ∀ᶠ t in 𝓝 (x : M), Good 𝒜 ρ t} :=
        (isOpen_setOfPred_eventually_nhds (p := Good 𝒜 ρ)).preimage continuous_subtypeVal
      exact a.union b
    have oS : IsOpen (G.b r '' W) := (G.hb r).isOpenMap _ oW
    let J := (((G.hb r).toOpenPartialHomeomorph (G.b r)).symm.trans
      ((within_open (upper h (-1))).toOpenPartialHomeomorph _)).restr (G.b r '' W)
    have val (x : upper h (-1)) : J (G.b r x) = x := by
      change ((G.hb r).toOpenPartialHomeomorph (G.b r)).symm (G.b r x) = (x : M)
      rw [(G.hb r).toOpenPartialHomeomorph_left_inv]
    have src {l : K} (hl : l ∈ J.source) : ∃ x ∈ W, G.b r x = l :=
      interior_subset (s := G.b r '' W) hl.2
    have near : 0 = h x → ∀ᶠ t in 𝓝 (x : M), Good 𝒜 ρ t ∧ v (ρ t) = v t := by
      intro h₁
      have hy' : π y = x := hy.trans cx
      have wl := H.wall y (by rw [hy', ← h₁]) hz
      rw [hy'] at wl
      have ct : Filter.Tendsto ρ (𝓝 (x : M)) (𝓝 (x : M)) := by
        have hxc : (x : M) ∈ collar h := ⟨x.2, show h x < 1 by linarith⟩
        have := (Q.cont.continuousAt ((collar h).isOpen.mem_nhds hxc)).tendsto
        rwa [Q.fix _ h₁.symm] at this
      filter_upwards [wl, ct.eventually wl] with t h₂ h₃
      exact ⟨⟨h₂.1, h₃.1⟩, h₂.2⟩
    have hJ : J ∈ Leaves G 𝒜 ρ := Or.inr ⟨r, fun l hl ↦ by
      obtain ⟨x, hW, rfl⟩ := src hl
      exact ⟨x, rfl, val x, hW.imp id fun h ↦ h.self_of_nhds⟩⟩
    have xW : x ∈ W := by
      rcases eq_or_lt_of_le hx with h₁ | h₁
      · exact Or.inr ((near h₁).mono fun t h ↦ h.1)
      · exact Or.inl h₁
    have mem : G.b r x ∈ J.source := by
      refine ⟨⟨by simp, ?_⟩, ?_⟩
      · exact Set.mem_univ _
      · rw [oS.interior_eq]
        exact ⟨x, xW, rfl⟩
    refine chart_of H.soft hJ mem a (by rw [b, hy, cx, val]) c d ?_
    rw [← (G.hb r).map_nhds_eq, Filter.eventually_map]
    have fd (t : upper h (-1)) : (v ∘ crease G ρ) (G.b r t) = v (fold h ρ t) :=
      congrArg v (crease_b G F Q m r t)
    rcases eq_or_lt_of_le hx with h₁ | h₁
    · filter_upwards [continuousAt_subtypeVal.eventually (near h₁)] with t ht
      rw [fd, val, fold]
      split_ifs
      · rfl
      · exact ht.2
    · have : ∀ᶠ t : upper h (-1) in 𝓝 x, 0 < h t :=
        (isOpen_lt continuous_const (h.continuous.comp continuous_subtypeVal)).mem_nhds h₁
      filter_upwards [this] with t ht
      rw [fd, val, fold, ite_eq_left (le_of_lt ht)]

end Glued

/-- **The signature law from local conditions.** -/
theorem Local.law {o : HomologicalOrientation M E 4} (H : Local π h ρ σ ω 𝒜 z w v)
    (hπ : IsLocalHomeomorph π) (F : Flat h π s) (Q : Mirror h o ρ) (hn : finrank ℝ E = 4)
    (hV : finrank ℝ V = 4) :
    Chiral.Level.total (inter (raise hπ o) hn (show 2 + 2 = 4 from rfl)) =
      3 * Chiral.Level.total (inter o hn (show 2 + 2 = 4 from rfl)) := by
  by_cases ne : ∃ y : N, -1 < h (π y)
  · obtain ⟨y₀, h₀⟩ := ne
    obtain ⟨K, _, _, _, _, G, m⟩ := build_meet F hπ Q ⟨(π y₀, 0), h₀⟩ ⟨y₀, h₀⟩
      (θ := fun _ ↦ 1) continuousOn_const fun _ _ ↦ rfl
    let _ : ChartedSpace E (Sheet G ρ) := charts (sheet_local G F Q m)
    have := sheet_compact G F Q m
    have cc := crease_cont G F Q m
    have pos (k : K) : 0 ≤ h (crease G ρ k) := by
      rw [crease_height G F Q m]
      exact abs_nonneg _
    refine G.back F Q m H.turns hn rfl even_two ?_
    let πL : C(Sheet G ρ, K) := ⟨fun l ↦ l.1.2, by fun_prop⟩
    let zL : C(Sheet G ρ, ℂ) := ⟨fun l ↦ z l.1.1, by fun_prop⟩
    let wL : C(Sheet G ρ, ℂ) := ⟨fun l ↦ w l.1.1, by fun_prop⟩
    have D : Duo πL zL wL := H.duo pos (fun _ ↦ rfl) (fun _ ↦ rfl) fun _ ↦ rfl
    let v' : K → ℂ := v ∘ crease G ρ
    let O : Set K := {k | ∀ y, π y = crease G ρ k → w y ≠ 0}
    have im (f : C(N, ℂ)) : IsClosed {k | ∃ y, π y = crease G ρ k ∧ f y = 0} := by
      have : IsClosed {l : Sheet G ρ | f l.1.1 = 0} := isClosed_eq (by fun_prop) continuous_const
      have := (this.isCompact.image πL.continuous).isClosed
      convert this using 1
      ext k
      constructor
      · rintro ⟨y, h₁, h₂⟩
        exact ⟨⟨(y, k), h₁⟩, h₂, rfl⟩
      · rintro ⟨l, h₁, rfl⟩
        exact ⟨l.1.1, l.2, h₁⟩
    have hO : IsOpen O := by
      have := (im w).isOpen_compl
      convert this using 1
      ext k
      simp only [O, Set.mem_ofPred_eq, Set.mem_compl_iff, not_exists, not_and]
    have zero {k : K} (hk : k ∈ O) : v' k = 0 ↔ ∃ y, π y = crease G ρ k ∧ z y = 0 := by
      constructor
      · intro e
        obtain ⟨y, hy⟩ := H.surj (crease G ρ k)
        refine ⟨y, hy, ?_⟩
        change v (crease G ρ k) = 0 at e
        rw [← hy, H.quot] at e
        exact (div_eq_zero_iff.1 e).resolve_right (hk y hy)
      · rintro ⟨y, hy, hz⟩
        change v (crease G ρ k) = 0
        rw [← hy, H.quot, hz, zero_div]
    have inO {k : K} (hk : ∃ y, π y = crease G ρ k ∧ z y = 0) : k ∈ O := by
      obtain ⟨y, hy, hz⟩ := hk
      intro y' hy' hw'
      obtain ⟨j, rfl⟩ := H.turns.all y y' (hy.trans hy'.symm)
      rw [H.turn_w] at hw'
      exact (H.ne y (by rw [hy]; exact pos k)).elim (fun t ↦ t hz) fun t ↦
        t ((mul_eq_zero.1 hw').resolve_left (H.pow_ne _))
    have hF : IsCompact {k | k ∈ O ∧ v' k = 0} := by
      have := (im z).isCompact
      convert this using 1
      ext k
      exact ⟨fun h ↦ (zero h.1).1 h.2, fun h ↦ ⟨inO h, (zero (inO h)).2 h⟩⟩
    have sub : ∀ k ∈ O, v' k = 0 → ∃ q u, Over 𝒜 (Leaves G 𝒜 ρ) q u ∧ q u = k ∧
        ContDiffAt ℝ 1 (v' ∘ q) u ∧ Function.Surjective (fderiv ℝ (v' ∘ q) u) :=
      fun k h₁ h₂ ↦ glued_reg G F Q m H ((zero h₁).1 h₂)
    have A := leaves_fit G F Q m H.soft
    obtain ⟨τ, t₁, t₂, t₃, t₄⟩ := tube A hO hF sub
      (𝒬 := fun k k' ↦ ∀ y y', π y = crease G ρ k → π y' = crease G ρ k' →
        ∃ a : ℂ, a ^ 3 = 1 ∧ ‖w y' - a * w y‖ ≤ 1 / 8 * ‖w y‖)
      fun k h₁ _ ↦ H.close hπ cc h₁
    have dim : finrank ℝ V = finrank ℝ ℂ + finrank ℝ ℂ := by
      rw [hV, Complex.finrank_real_complex]
    let _ : ChartedSpace ℂ (Zeros O v') := made (surface A dim hO sub)
    let _ : ChartedSpace E (Zeros O v' × ℂ) := charts t₁.isLocalHomeomorph
    have : CompactSpace (Zeros O v') := isCompact_iff_compactSpace.1 hF
    have nw (l : Sheet G ρ) (p : Zeros O v' × ℂ) (e : πL l = τ p) : wL l ≠ 0 := by
      intro h₁
      obtain ⟨y, hy⟩ := H.surj (crease G ρ p.1)
      obtain ⟨a, ha, h₂⟩ := t₃ p.1 p.2 y l.1.1 hy (by rw [← e]; exact l.2)
      have wy := norm_pos_iff.2 (p.1.2.1 y hy)
      rw [show w l.1.1 = 0 from h₁, zero_sub, norm_neg, norm_mul, unit_norm ha, one_mul] at h₂
      linarith
    have T : Slack πL zL wL τ := by
      refine ⟨t₁, fun l e ↦ ?_, fun l s e ↦ ?_, nw, fun l s q e hq ↦ ?_, fun l l' s q e₁ e₂ ↦ ?_⟩
      · have : ∃ y, π y = crease G ρ (πL l) ∧ z y = 0 := ⟨l.1.1, l.2, e⟩
        exact ⟨⟨πL l, inO this, (zero (inO this)).2 this⟩, (t₂ ⟨πL l, _⟩).symm⟩
      · have k : v' (πL l) = zL l / wL l := by
          change v (crease G ρ l.1.2) = _
          rw [← l.2]
          exact H.quot _
        have : v' (πL l) = 0 := by
          rw [e, t₂]
          exact s.2.2
        rw [k] at this
        exact (div_eq_zero_iff.1 this).resolve_right (nw l _ e)
      · have k : v' (πL l) = zL l / wL l := by
          change v (crease G ρ l.1.2) = _
          rw [← l.2]
          exact H.quot _
        have := t₄ s q hq
        rw [← e, k, Complex.inner, mul_comm] at this
        exact this
      · rw [t₂] at e₂
        exact t₃ s q l'.1.1 l.1.1 (by rw [← e₂]; exact l'.2) (by rw [← e₁]; exact l.2)
    exact D.slack T (sheet_local G F Q m) G.u hn (by rw [Complex.finrank_real_complex]) rfl even_two
  · push Not at ne
    have hp : 2 + 2 = 4 := rfl
    have ne (x : M) : h x ≤ -1 := by
      obtain ⟨y, rfl⟩ := H.surj x
      exact ne y
    have := finite o hn ℚ hp
    have := finite (raise hπ o) hn ℚ hp
    exact Chiral.Level.circle (inter_symm o hn hp even_two) (inter_nondegenerate o hn hp)
      (levels o hn hp h h.continuous) (inter_symm _ hn hp even_two) (inter_nondegenerate _ hn hp)
      (levels (raise hπ o) hn hp (h.comp π) (h.comp π).continuous) (a := -1) (b := 1)
      (by norm_num)
      (fun t _ _ ↦ F.over o hn hπ hp (upper h t) fun x _ ↦
        show h x < 1 from lt_of_le_of_lt (ne x) (by norm_num))
      (fun t _ lt ↦ F.low o hn hπ hp lt.le)

end Chiral.Carrier
