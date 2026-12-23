-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Law.Hep

@[expose] public section

/-! A solid torus of admissible values contracts through admissible values. -/

noncomputable section

namespace Chiral.Hep

open Topology Module Metric
open scoped unitInterval

/-- The admissible pairs: where the first vanishes, the cube of the second is off the cut. -/
def Ok : Set Two := {v | v.1 ≠ 0 ∨ v.2 ^ 3 ∈ Complex.slitPlane}

theorem Ok.open : IsOpen Ok :=
  (isOpen_ne_fun continuous_fst continuous_const).union
    (Complex.isOpen_slitPlane.preimage (continuous_snd.pow 3))

theorem Ok.smul {ω : ℂ} (h3 : ω ^ 3 = 1) : ∀ v ∈ Ok, ω • v ∈ Ok := by
  have w0 : ω ≠ 0 := by rintro rfl; norm_num at h3
  rintro v (hv | hv)
  · exact .inl (mul_ne_zero w0 hv)
  · right
    change (ω * v.2) ^ 3 ∈ _
    rwa [mul_pow, h3, one_mul]

/-- The inadmissible pairs lie on three lines. -/
theorem not_ok {ω : ℂ} (h : IsPrimitiveRoot ω 3) {v : Two} (hv : v ∉ Ok) :
    ∃ (k : Fin 3) (x : ℝ), v = (0, ω ^ (k : ℕ) * x) := by
  have hv' : ¬ (v.1 ≠ 0 ∨ v.2 ^ 3 ∈ Complex.slitPlane) := hv
  push Not at hv'
  obtain ⟨a, b⟩ := hv'
  rw [Complex.mem_slitPlane_iff] at b
  push Not at b
  have e : v.2 ^ 3 = (((v.2 ^ 3).re : ℝ) : ℂ) := Complex.ext rfl b.2
  let s : ℝ := (-(v.2 ^ 3).re) ^ ((1 : ℝ) / 3)
  have s3 : s ^ 3 = -(v.2 ^ 3).re := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith [b.1])]
    norm_num
  have c : v.2 ^ 3 = ((-s : ℝ) : ℂ) ^ 3 := by
    rw [e, ← Complex.ofReal_pow, Odd.neg_pow (by decide), s3, neg_neg]
  by_cases s0 : s = 0
  · refine ⟨0, 0, Prod.ext a ?_⟩
    rw [s0] at c
    simpa using c
  · have q : (v.2 / ((-s : ℝ) : ℂ)) ^ 3 = 1 := by
      rw [div_pow, c, div_self (pow_ne_zero _ (Complex.ofReal_ne_zero.2 (neg_ne_zero.2 s0)))]
    obtain ⟨k, hk, e⟩ := h.eq_pow_of_pow_eq_one q
    exact ⟨⟨k, hk⟩, -s, Prod.ext a (by
      change v.2 = ω ^ k * _
      rw [e, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 (neg_ne_zero.2 s0))])⟩

/-- A generic cone over a smooth loop misses the inadmissible pairs. -/
theorem cone {ω : ℂ} (h : IsPrimitiveRoot ω 3) {b : ℝ → Two} (hb : ContDiff ℝ 1 b)
    (ok : ∀ s, b s ∈ Ok) :
    ∃ c : Two, c.1 ≠ 0 ∧ ∀ (t : I) s, (1 - (t : ℝ)) • b s + (t : ℝ) • c ∈ Ok := by
  let G (k : Fin 3) (p : ℝ × ℝ × ℝ) : Two := ((0 : ℂ), ω ^ (k : ℕ) * (p.1 : ℂ)) - p.2.1 • b p.2.2
  have cG (k : Fin 3) : ContDiff ℝ 1 (G k) := by
    refine ContDiff.sub (contDiff_const.prodMk (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp contDiff_fst))) ?_
    exact (contDiff_fst.comp contDiff_snd).smul (hb.comp (contDiff_snd.comp contDiff_snd))
  have dn : Dense (⋃ k, Set.range (G k))ᶜ := by
    refine dense_compl_of_dimH_lt_finrank ?_
    rw [dimH_iUnion]
    have m : finrank ℝ Two = 4 := by simp [Two]
    rw [m]
    refine lt_of_le_of_lt (iSup_le fun k ↦ (cG k).dimH_range_le) ?_
    have : finrank ℝ (ℝ × ℝ × ℝ) = 3 := by simp
    rw [this]; norm_num
  obtain ⟨c, h1, h2⟩ := dn.exists_mem_open
    (isOpen_ne_fun continuous_fst continuous_const : IsOpen {v : Two | v.1 ≠ 0}) ⟨(1, 0), one_ne_zero⟩
  refine ⟨c, h2, fun t s ↦ by_contra fun bad ↦ ?_⟩
  obtain ⟨k, x, e⟩ := not_ok h bad
  by_cases t0 : (t : ℝ) = 0
  · refine bad ?_
    rw [t0, sub_zero, one_smul, zero_smul, add_zero]
    exact ok s
  · refine h1 (Set.mem_iUnion.2 ⟨k, ((t : ℝ)⁻¹ * x, (t : ℝ)⁻¹ * (1 - t), s), ?_⟩)
    have e' : (t : ℝ) • c = (0, ω ^ (k : ℕ) * (x : ℂ)) - (1 - (t : ℝ)) • b s :=
      eq_sub_of_add_eq' e
    have : c = (t : ℝ)⁻¹ • ((t : ℝ) • c) := by rw [smul_smul, inv_mul_cancel₀ t0, one_smul]
    rw [this, e', smul_sub, smul_smul]
    change ((0 : ℂ), ω ^ (k : ℕ) * (((t : ℝ)⁻¹ * x : ℝ) : ℂ)) - _ = _
    congr 1
    refine Prod.ext (by simp) ?_
    change _ = (t : ℝ)⁻¹ • (ω ^ (k : ℕ) * (x : ℂ))
    rw [Complex.real_smul]; push_cast; ring

/-- The unit circle. -/
abbrev Circ := ↥(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)

/-- Smooth angle. -/
def ang (s : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[Real.cos s, Real.sin s]

theorem ang_smooth : ContDiff ℝ 1 ang := by
  rw [contDiff_euclidean]
  intro i; fin_cases i
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin

theorem ang_norm (s : ℝ) : ang s ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [ang]

theorem ang_onto (x : Circ) : ∃ s, ang s = x := by
  have h := mem_sphere_zero_iff_norm.1 x.2
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_eq_one, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs] at h
  have n : ‖(⟨x.1 0, x.1 1⟩ : ℂ)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
    linear_combination h
  refine ⟨Complex.arg ⟨x.1 0, x.1 1⟩, ?_⟩
  ext i; fin_cases i
  · have := Complex.norm_mul_cos_arg (⟨x.1 0, x.1 1⟩ : ℂ)
    rw [n, one_mul] at this; exact this
  · have := Complex.norm_mul_sin_arg (⟨x.1 0, x.1 1⟩ : ℂ)
    rw [n, one_mul] at this; exact this

/-- Admissible homotopies. -/
def Way {X : Type} [TopologicalSpace X] (f g : C(X, Two)) : Prop :=
  ∃ H : C(I × X, Two), (∀ x, H (0, x) = f x) ∧ (∀ x, H (1, x) = g x) ∧ ∀ p, H p ∈ Ok

theorem Way.trans {X : Type} [TopologicalSpace X] {f g k : C(X, Two)} (a : Way f g)
    (b : Way g k) : Way f k := by
  obtain ⟨H, h0, h1, h⟩ := a
  obtain ⟨K, k0, k1, k⟩ := b
  let H' : ContinuousMap.Homotopy f g := ⟨H, h0, h1⟩
  let K' : ContinuousMap.Homotopy g _ := ⟨K, k0, k1⟩
  refine ⟨(H'.trans K').toContinuousMap, (H'.trans K').map_zero_left,
    (H'.trans K').map_one_left, fun p ↦ ?_⟩
  obtain ⟨t, x⟩ := p
  change (H'.trans K') (t, x) ∈ Ok
  rw [ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · exact h _
  · exact k _

/-- A loop of admissible pairs contracts to a pair with nonzero first entry. -/
theorem loop {ω : ℂ} (h : IsPrimitiveRoot ω 3) (f : C(Circ, Two)) (ok : ∀ x, f x ∈ Ok) :
    ∃ c : Two, c.1 ≠ 0 ∧ Way f (.const _ c) := by
  have cK : IsCompact (Set.range f) := isCompact_range f.continuous
  obtain ⟨δ, dp, hδ⟩ := cK.exists_thickening_subset_open Ok.open
    (by rintro _ ⟨x, rfl⟩; exact ok x)
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq
    (isClosed_sphere : IsClosed (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) f
  have hg' (x : Circ) : g x = f x := congrArg (fun k : C(Circ, Two) ↦ k x) hg
  obtain ⟨k, ks, kn⟩ := (ContinuousMap.dense_setOfPred_contDiff (E := EuclideanSpace ℝ (Fin 2))
    (F := Two)).inter_nhds_nonempty (x := g) <|
      (nhds_basis_uniformity uniformity_basis_dist.compactConvergenceUniformity).mem_of_mem
        (i := (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, δ)) ⟨isCompact_sphere _ _, dp⟩
  have kn' (x : Circ) : dist (k x) (f x) < δ := by rw [← hg' x]; exact kn x x.2
  have line (t : I) (x : Circ) : (1 - (t : ℝ)) • f x + (t : ℝ) • k x ∈ Ok := by
    refine hδ (mem_thickening_iff.2 ⟨f x, ⟨x, rfl⟩, ?_⟩)
    have e : (1 - (t : ℝ)) • f x + (t : ℝ) • k x = f x + (t : ℝ) • (k x - f x) := by
      rw [smul_sub, sub_smul, one_smul]; abel
    rw [e, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg t.2.1, ← dist_eq_norm]
    exact lt_of_le_of_lt (mul_le_of_le_one_left dist_nonneg t.2.2) (kn' x)
  have kok (x : Circ) : k x ∈ Ok := by simpa using line 1 x
  have kc : ContDiff ℝ 1 (k : EuclideanSpace ℝ (Fin 2) → Two) := 
    ContDiff.of_le (show ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞)) _ from ks) (by exact_mod_cast le_top)
  obtain ⟨c, c1, hc⟩ := cone h (kc.comp ang_smooth) fun s ↦ kok ⟨ang s, ang_norm s⟩
  refine ⟨c, c1, Way.trans (g := k.comp ⟨Subtype.val, continuous_subtypeVal⟩)
    ⟨⟨fun p ↦ (1 - (p.1 : ℝ)) • f p.2 + (p.1 : ℝ) • k p.2, by fun_prop⟩, fun x ↦ ?_, fun x ↦ ?_,
      fun p ↦ line p.1 p.2⟩
    ⟨⟨fun p ↦ (1 - (p.1 : ℝ)) • k p.2 + (p.1 : ℝ) • c, by fun_prop⟩, fun x ↦ ?_, fun x ↦ ?_,
      fun p ↦ ?_⟩⟩
  · simp
  · simp
  · simp
  · simp
  · obtain ⟨s, e⟩ := ang_onto p.2
    have := hc p.1 s
    rw [Function.comp_apply, e] at this
    exact this

/-- The same for a solid torus. -/
theorem torus {ω : ℂ} (h : IsPrimitiveRoot ω 3) (f : C((Fin 1 × (I × I)) × Circ, Two))
    (ok : ∀ x, f x ∈ Ok) : ∃ c : Two, c.1 ≠ 0 ∧ Way f (.const _ c) := by
  let f0 : C(Circ, Two) := ⟨fun s ↦ f ((0, (0, 0)), s), by fun_prop⟩
  obtain ⟨c, c1, H, h0, h1, hH⟩ := loop h f0 fun s ↦ ok _
  refine ⟨c, c1, Way.trans (g := f0.comp ⟨Prod.snd, continuous_snd⟩)
    ⟨⟨fun p ↦ f ((p.2.1.1, (σ p.1 * p.2.1.2.1, σ p.1 * p.2.1.2.2)), p.2.2), by fun_prop⟩,
      fun x ↦ ?_, fun x ↦ ?_, fun p ↦ ok _⟩
    ⟨⟨fun p ↦ H (p.1, p.2.2), by fun_prop⟩, fun x ↦ h0 _, fun x ↦ h1 _, fun p ↦ hH _⟩⟩
  · simp
  · obtain ⟨⟨i, d⟩, s⟩ := x
    have : i = 0 := Subsingleton.elim _ _
    subst this
    simp [f0]

end Chiral.Hep
