-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Law.Tube

@[expose] public section

/-! The section over the trace, matched at both ends, and the product around its zeros. -/

noncomputable section

namespace Chiral.Fit

open Topology LensTower LensTower.Cyclic FreePlug GlueCover DoubleCyl Chiral.Cap Chiral.Cap.Principal
  Chiral.Carrier Chiral.Generic Chiral.Begin Dual
open scoped ComplexConjugate unitInterval

variable (R : SmoothData) {b : R.surgery.trace.W}
  (χ : FundamentalGroup R.surgery.trace.W b →* Deck) (hs : Function.Surjective χ)

/-- Everything that the wall is built from. -/
structure Stage where
  ω : ℂ
  root : IsPrimitiveRoot ω 3
  g : Fin 2 → G
  hg : ∀ m x, seamHom R χ hs m generator • x = spin (g m) x
  c : Fin 2 → ℂ ≃L[ℝ] ℂ
  hc : ∀ m v, c m ((((g m).val : ℂˣ) : ℂ) ^ 3 * v) = ω * c m v
  cm : ∀ m x y, c m (x * y) = c m x * c m y
  (b z w f k : Fin 2 → Pl → ℂ)
  ε : Fin 2 → ℝ
  N : ∀ m, Neck ω (b m) (ε m) (z m) (w m) (f m) (k m)
  u : C(Total χ, ℂ)
  hu : ∀ x, u (shift R χ generator x) = ω * u x
  F : Type
  [top : TopologicalSpace F]
  [cpt : CompactSpace F]
  charts : ChartedSpace ℝ F
  j : Fin 2 → C(F × ℂ, L9)
  p : C((F × ℂ) × I, R.surgery.trace.W)
  p0 : ∀ q, p (q, 0) = both (bottom R.surgery.trace) (0, j 0 q)
  p1 : ∀ q, p (q, 1) = both (bottom R.surgery.trace) (1, j 1 q)
  p_inj : Function.Injective p
  j_inj : ∀ m, Function.Injective (j m)
  i : Fin 2 → C(F × ℂ, L3)
  l : C((F × ℂ) × I, Total χ)
  l0 : ∀ q, l (q, 0) = both (ends R χ hs) (0, i 0 q)
  l1 : ∀ q, l (q, 1) = both (ends R χ hs) (1, i 1 q)
  hi : ∀ m q, Begin.lens (i m q) = j m q
  hl : ∀ q, drop R.surgery.trace χ (l q) = p q
  zero_in : ∀ y, u y = 0 → ∃ a t, drop R.surgery.trace χ y = p ((a, 0), t)
  zero_end : ∀ m (x : S3) (s : ℝ), 0 ≤ s → s ≤ 1 →
    ((1 - s : ℝ) : ℂ) * u (ends R χ hs m (q3 x)) + (s : ℂ) * c m (f m (spot x)) = 0 →
    ∃ a q, ‖q‖ < 1 / 2 ∧ q9 x = j m (a, q)

/-- The change of the values at an end. -/
theorem tune {ω η : ℂ} (h : IsPrimitiveRoot ω 3) (h' : IsPrimitiveRoot η 3) :
    ∃ c : ℂ ≃L[ℝ] ℂ, (∀ v, c (η * v) = ω * c v) ∧ ∀ x y, c (x * y) = c x * c y := by
  obtain ⟨k, hk, e⟩ := h.eq_pow_of_pow_eq_one h'.pow_eq_one
  have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases this with rfl | rfl | rfl
  · exact absurd (e.symm.trans (pow_zero _)) (h'.ne_one (by decide))
  · exact ⟨.refl ℝ ℂ, fun v ↦ by rw [← e, pow_one]; rfl, fun _ _ ↦ rfl⟩
  · refine ⟨Complex.conjCLE, fun v ↦ ?_, fun x y ↦ map_mul (starRingEnd ℂ) x y⟩
    have n : ‖ω‖ = 1 := Complex.norm_eq_one_of_pow_eq_one h.pow_eq_one (by decide)
    have m : ω * conj ω = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, n]; simp
    have m2 : conj η = ω := by
      rw [← e, map_pow]
      linear_combination (ω * (ω * conj ω + 1)) * m - conj ω ^ 2 * h.pow_eq_one
    change conj (η * v) = ω * conj v
    rw [map_mul, m2]

/-- The free part of the second lens space around the transported zero curve. -/
theorem far_end {F : Type} [TopologicalSpace F] {τ : C(F × ℂ, L9)} (oτ : IsOpenEmbedding τ)
    {x : C(F × ℂ, R.surgery.X)} (hx : ∀ q, R.surgery.F.i (x q) = τ q)
    (off : ∀ q, τ q ∉ Set.range R.surgery.F.a) {r : ℝ} (hr : 0 < r) (u : C(L3, ℂ))
    (hu : ∀ y, u y = 0 → ∃ a, Begin.lens y = R.surgery.G.i (x (a, 0))) :
    ∃ ε > 0, ∀ y, ‖u y‖ < ε → ∃ a q, ‖q‖ < r ∧ Begin.lens y = R.surgery.G.i (x (a, q)) := by
  let W : Set R.surgery.X := R.surgery.F.i ⁻¹' (τ '' {q | ‖q.2‖ < r})
  have oW : IsOpen W := (oτ.isOpenMap _ (isOpen_lt continuous_snd.norm continuous_const)).preimage
    R.surgery.F.i.continuous
  let D : Set L9 := R.surgery.G.i '' Wᶜ ∪ Set.range R.surgery.G.a
  have cD : IsClosed D := by
    refine IsClosed.union ?_ (isCompact_range R.surgery.G.a.continuous).isClosed
    exact (oW.isClosed_compl.isCompact.image R.surgery.G.i.continuous).isClosed
  have inW {y : R.surgery.X} (hy : y ∈ W) : ∃ a q, ‖q‖ < r ∧ y = x (a, q) := by
    obtain ⟨⟨a, q⟩, hq, e⟩ := hy
    exact ⟨a, q, hq, R.surgery.F.inj (e.symm.trans (hx _).symm)⟩
  have good {y : L9} (hy : y ∉ D) : ∃ a q, ‖q‖ < r ∧ y = R.surgery.G.i (x (a, q)) := by
    rcases R.surgery.G.cover y with ⟨v, rfl⟩ | h
    · have : v ∈ W := by
        by_contra k
        exact hy (.inl ⟨v, k, rfl⟩)
      obtain ⟨a, q, hq, rfl⟩ := inW this
      exact ⟨a, q, hq, rfl⟩
    · exact absurd (.inr h) hy
  have nD (q : F × ℂ) (hq : ‖q.2‖ < r) : R.surgery.G.i (x q) ∉ D := by
    rintro (⟨v, hv, e⟩ | ⟨⟨⟨m, d⟩, s⟩, e⟩)
    · obtain rfl := R.surgery.G.inj e
      exact hv ⟨q, hq, (hx q).symm⟩
    · obtain ⟨⟨s', r'⟩, rfl⟩ := standard.onto d
      obtain rfl : m = 0 := Subsingleton.elim _ _
      obtain ⟨e', -⟩ := (R.surgery.G.seam (x q) s' s r').1 e.symm
      refine off q ⟨((0, standard.q (s, 1)), s'), ?_⟩
      rw [← hx q]
      exact ((R.surgery.F.seam (x q) s s' 1).2 ⟨e', rfl⟩).symm
  let P : Set L3 := Begin.lens ⁻¹' D
  have cP : IsCompact P := (cD.preimage Begin.lens.continuous).isCompact
  have nz : ∀ y ∈ P, u y ≠ 0 := by
    intro y hy e
    obtain ⟨a, ha⟩ := hu y e
    exact nD (a, 0) (by simpa using hr) (ha ▸ hy)
  obtain ⟨ε, ε0, hε⟩ : ∃ ε > 0, ∀ y ∈ P, ε ≤ ‖u y‖ := by
    rcases P.eq_empty_or_nonempty with k | k
    · exact ⟨1, one_pos, by simp [k]⟩
    · obtain ⟨y, hy, my⟩ := cP.exists_isMinOn k (f := fun x ↦ ‖u x‖) (by fun_prop)
      exact ⟨‖u y‖, norm_pos_iff.2 (nz y hy), my⟩
  exact ⟨ε, ε0, fun y hy ↦ good fun k ↦ hy.not_ge (hε y k)⟩

theorem pow_weight {g : G} (hg : IsPrimitiveRoot (((g.val : ℂˣ) : ℂ) ^ 3) 3) {u : L3 → ℂ}
    (hu : ∀ x, u (spin g x) = ((g.val : ℂˣ) : ℂ) ^ 3 * u x) (h : G) (x : L3) :
    u (spin h x) = ((h.val : ℂˣ) : ℂ) ^ 3 * u x := by
  obtain ⟨k, e1, e2⟩ := spin_pow hg h x
  rw [e1, e2]
  clear e1 e2
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', hu, ih, ← mul_assoc, ← pow_succ' (((g.val : ℂˣ) : ℂ) ^ 3)]

theorem stage : Nonempty (Stage R χ hs) := by
  obtain ⟨g0, r0, hg0⟩ := seam_root R χ hs 0
  obtain ⟨g1, r1, hg1⟩ := seam_root R χ hs 1
  have := traceHaus R
  have := traceCompact R
  have := topHaus R.surgery.trace χ
  have := topCompact R.surgery.trace χ
  let A := R.surgery.first
  obtain ⟨b0, z0, w0, f0, k0, ε0, N0, K, Z, t, O⟩ :=
    section_over r0 rfl (data R χ hs hg0) (drop_onto R χ)
  have Kd (x : L3) (t : I) : drop R.surgery.trace χ (K (x, t)) = A.collar (Begin.lens x, t) := O.foot x t
  obtain ⟨F, top, cpt, ⟨ch⟩, τ, s, oτ, ls, off, zF⟩ := tube_zero N0 O.weight r0
    (C := Set.range R.surgery.F.a) (isCompact_range R.surgery.F.a.continuous).isClosed O.slit
    (fun x hx ⟨z, hz⟩ ↦ O.off x hx z hz)
  have eF : IsEmbedding R.surgery.F.i :=
    (R.surgery.F.i.continuous.isClosedEmbedding R.surgery.F.inj).isEmbedding
  have ex (q : F × ℂ) : ∃ v, R.surgery.F.i v = τ q :=
    (R.surgery.F.cover (τ q)).resolve_right (off q)
  choose x hx using ex
  have cx : Continuous x := eF.continuous_iff.2 (by
    rw [show ⇑R.surgery.F.i ∘ x = τ from funext hx]; exact τ.continuous)
  let X : C(F × ℂ, R.surgery.X) := ⟨x, cx⟩
  -- the second end
  obtain ⟨c1, hc1, mc1⟩ := tune r0 r1
  have flip (v : R.surgery.X) (t : I) : A.collar (R.surgery.F.i v, t) =
      R.surgery.second.collar (R.surgery.G.i v, unitInterval.symm t) := by
    rw [R.surgery.exterior_paths, unitInterval.symm_symm]
  let u1 : C(L3, ℂ) := ⟨fun y ↦ c1.symm (Z (ends R χ hs 1 y)), by fun_prop⟩
  have u1z (y : L3) (hy : u1 y = 0) : ∃ a, Begin.lens y = R.surgery.G.i (X (a, 0)) := by
    have hy' : Z (ends R χ hs 1 y) = 0 := by
      have := congrArg c1 hy
      rwa [map_zero, show c1 (u1 y) = _ from c1.apply_symm_apply _] at this
    obtain ⟨x', t', e0, e1⟩ := O.zero _ hy'
    obtain ⟨a, ha⟩ := zF x' e0
    have e2 := (edge R χ hs 1).comm y
    rw [e1, Kd, ha, ← hx (a, 0), flip] at e2
    exact ⟨a, (Prod.mk.inj (R.surgery.second.embedded e2)).1⟩
  obtain ⟨ε1, ε10, far⟩ := far_end R oτ (x := X) hx off (r := 1 / 2) (by norm_num) u1 u1z
  have u1w (y : L3) : u1 (spin g1 y) = ((g1.val : ℂˣ) : ℂ) ^ 3 * u1 y := by
    apply c1.injective
    change c1 (c1.symm (Z (ends R χ hs 1 (spin g1 y)))) = c1 (_ * c1.symm (Z (ends R χ hs 1 y)))
    rw [c1.apply_symm_apply, hc1, c1.apply_symm_apply, ← hg1, end_shift, O.turn]
  obtain ⟨b1, z1, w1, f1, k1, N1, near⟩ := fine r0 u1 (pow_weight r1 u1w) ε10
  -- the lifts
  have pe (q : F × ℂ) : bottom R.surgery.trace 1 (R.surgery.G.i (x q)) =
      drop R.surgery.trace χ (K (s q, 1)) := by
    rw [Kd, ls, ← hx, flip, unitInterval.symm_one]
    rfl
  let E := (edge R χ hs 1).equiv Begin.lens.continuous.isProperMap
  have hE (y : L3) : (E y).1 = (Begin.lens y, ends R χ hs 1 y) := rfl
  let s1 : C(F × ℂ, L3) := ⟨fun q ↦ E.symm ⟨(R.surgery.G.i (x q), K (s q, 1)), pe q⟩, by
    refine E.symm.continuous.comp (Continuous.subtype_mk ?_ _)
    fun_prop⟩
  have es (q : F × ℂ) : (Begin.lens (s1 q), ends R χ hs 1 (s1 q)) = (R.surgery.G.i (x q), K (s q, 1)) := by
    rw [← hE]; exact congrArg Subtype.val (E.apply_symm_apply _)
  exact ⟨{
    ω := _
    root := r0
    g := ![g0, g1]
    hg := Fin.forall_fin_two.2 ⟨hg0, hg1⟩
    c := ![.refl ℝ ℂ, c1]
    hc := Fin.forall_fin_two.2 ⟨fun v ↦ rfl, hc1⟩
    cm := Fin.forall_fin_two.2 ⟨fun _ _ ↦ rfl, mc1⟩
    b := ![b0, b1]
    z := ![z0, z1]
    w := ![w0, w1]
    f := ![f0, f1]
    k := ![k0, k1]
    ε := ![ε0, ε1]
    N := Fin.forall_fin_two.2 ⟨N0, N1⟩
    u := Z
    hu := O.turn
    F := F
    charts := ch
    j := ![τ, R.surgery.G.i.comp X]
    p := A.collar.comp (τ.prodMap (.id I))
    p0 := fun q ↦ rfl
    p1 := fun q ↦ by
      change A.collar (τ q, 1) = R.surgery.second.collar (R.surgery.G.i (x q), 0)
      rw [← hx, flip, unitInterval.symm_one]
    p_inj := fun q q' e ↦ by
      obtain ⟨e1, e2⟩ := Prod.mk.inj (A.embedded e)
      exact Prod.ext (oτ.injective e1) e2
    j_inj := Fin.forall_fin_two.2 ⟨oτ.injective, fun q q' e ↦ oτ.injective (by
      rw [← hx, ← hx]; exact congrArg _ (R.surgery.G.inj e))⟩
    i := ![s, s1]
    l := ⟨fun q ↦ K (s q.1, q.2), by fun_prop⟩
    l0 := fun q ↦ O.init _
    l1 := fun q ↦ (Prod.mk.inj (es q)).2.symm
    hi := Fin.forall_fin_two.2 ⟨ls, fun q ↦ (Prod.mk.inj (es q)).1⟩
    hl := fun q ↦ by
      change drop R.surgery.trace χ (K (s q.1, q.2)) = A.collar (τ q.1, q.2)
      rw [Kd, ls]
    zero_in := fun y hy ↦ by
      obtain ⟨x', t', e0, rfl⟩ := O.zero _ hy
      obtain ⟨a, ha⟩ := zF x' e0
      refine ⟨a, t', ?_⟩
      change _ = A.collar (τ (a, 0), t')
      rw [Kd, ha]
    zero_end := Fin.forall_fin_two.2 ⟨fun y r _ _ e ↦ by
      have e1 : Z (ends R χ hs 0 (q3 y)) = f0 (spot y) := by
        rw [← O.init, O.collar]; rfl
      have e2 : ((1 - r : ℝ) : ℂ) * Z (ends R χ hs 0 (q3 y)) + (r : ℂ) * f0 (spot y) = 0 := e
      rw [e1] at e2
      have e3 : f0 (spot y) = 0 := by
        rw [← e2]; push_cast; ring
      obtain ⟨a, ha⟩ := zF (q3 y) e3
      exact ⟨a, 0, by norm_num, ha⟩, fun y r r0' r1' e ↦ by
      have e2 : ((1 - r : ℝ) : ℂ) * Z (ends R χ hs 1 (q3 y)) + (r : ℂ) * c1 (f1 (spot y)) = 0 := e
      have e3 : u1 (q3 y) = r • (u1 (q3 y) - f1 (spot y)) := by
        apply c1.injective
        have k : c1 (u1 (q3 y)) = Z (ends R χ hs 1 (q3 y)) := c1.apply_symm_apply _
        rw [map_smul, map_sub, k, Complex.real_smul]
        rw [← sub_eq_zero, ← e2]; push_cast; ring
      obtain ⟨a, q, hq, h⟩ := far (q3 y) (by
        rw [e3, norm_smul, Real.norm_of_nonneg r0']
        rw [norm_sub_rev]
        calc r * _ ≤ 1 * ‖f1 (spot y) - u1 (q3 y)‖ := by gcongr
          _ < ε1 := by rw [one_mul]; exact near y)
      exact ⟨a, q, hq, h⟩⟩ }⟩

end Chiral.Fit
