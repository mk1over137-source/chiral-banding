-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Law.Gno
public import ChiralBand.Law.Glob
public import ChiralBand.Law.Lifts

@[expose] public section

/-! The first section, before and after smoothing. -/

noncomputable section

namespace Chiral.Begin

open Topology LensTower FreePlug Chiral.Carrier Chiral.Generic Chiral.Hep
open CapHomology.RealHandle (Face)
open scoped ComplexConjugate unitInterval

/-- The projection of the lens spaces. -/
abbrev lens : C(L3, L9) := Chiral.Cap.lens

theorem q3_cont : Continuous q3 := covering3.toIsQuotientMap.continuous

/-- Turning by a ninth root of unity. -/
def spin (g : G) : C(L3, L3) :=
  ⟨rotate g, covering3.toIsQuotientMap.continuous_iff.2 (q3_cont.comp (continuous_const_smul g))⟩

theorem spin_q3 (g : G) (x : S3) : spin g (q3 x) = q3 (g • x) := rfl

theorem spin_lens (g : G) (x : L3) : lens (spin g x) = lens x := by
  obtain ⟨x, rfl⟩ := covering3.toIsQuotientMap.surjective x
  exact covering9.map_smul g

theorem spin_mul (g h : G) (x : L3) : spin g (spin h x) = spin (g * h) x := by
  obtain ⟨x, rfl⟩ := covering3.toIsQuotientMap.surjective x
  exact congrArg q3 (mul_smul g h x).symm

theorem spin_one (x : L3) : spin 1 x = x := by
  obtain ⟨x, rfl⟩ := covering3.toIsQuotientMap.surjective x
  exact congrArg q3 (one_smul G x)

theorem mem_H (g : G) : g ∈ H ↔ ((g.val : ℂˣ) : ℂ) ^ 3 = 1 := by
  rw [H, Subgroup.mem_subgroupOf, mem_rootsOfUnity]
  exact Units.ext_iff.trans (by push_cast; rfl)

theorem spin_fix (g : G) (x : L3) : spin g x = x ↔ ((g.val : ℂˣ) : ℂ) ^ 3 = 1 := by
  have := rotate_eq_iff g 1 x
  rw [show rotate 1 x = x from spin_one x, QuotientGroup.eq_iff_div_mem, div_one, mem_H] at this
  exact this

theorem spin_three (g : G) (x : L3) : spin g (spin g (spin g x)) = x := by
  rw [spin_mul, spin_mul, spin_fix]
  have := mem_nine g
  push_cast
  linear_combination this

/-- Every turn is a power of one that moves points. -/
theorem spin_pow {g : G} (hg : IsPrimitiveRoot (((g.val : ℂˣ) : ℂ) ^ 3) 3) (h : G) (x : L3) :
    ∃ k : ℕ, spin h x = (spin g)^[k] x ∧ ((h.val : ℂˣ) : ℂ) ^ 3 = (((g.val : ℂˣ) : ℂ) ^ 3) ^ k := by
  have h3 : (((h.val : ℂˣ) : ℂ) ^ 3) ^ 3 = 1 := by rw [← pow_mul]; exact mem_nine h
  obtain ⟨k, -, e⟩ := hg.eq_pow_of_pow_eq_one h3
  have it (k : ℕ) : (spin g)^[k] x = spin (g ^ k) x := by
    induction k with
    | zero => rw [pow_zero, spin_one]; rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, spin_mul, pow_succ']
  refine ⟨k, ?_, e.symm⟩
  rw [it]
  refine (rotate_eq_iff _ _ _).2 (QuotientGroup.eq_iff_div_mem.2 ((mem_H _).2 ?_))
  have g0 : ((g.val : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  push_cast
  rw [div_pow, ← e, ← pow_mul, ← pow_mul, mul_comm, div_self (pow_ne_zero _ g0)]

/-- The first pair of functions. -/
def seed (p : Pl) : Two := (p.1 ^ 3 + conj p.2 ^ 6, -(p.1 * p.2 ^ 2))

theorem seed_rot {a : ℂ} (h : a ^ 9 = 1) (p : Pl) : seed (rot a p) = a ^ 3 • seed p := by
  have c : a * conj a = 1 := unit_mul h
  have c6 : conj a ^ 6 = a ^ 3 := by
    have : (a * conj a) ^ 6 = 1 := by rw [c, one_pow]
    rw [mul_pow] at this
    linear_combination (a ^ 3) * this - conj a ^ 6 * h
  refine Prod.ext ?_ ?_
  · change (a * p.1) ^ 3 + conj (a * p.2) ^ 6 = a ^ 3 * (p.1 ^ 3 + conj p.2 ^ 6)
    rw [map_mul]
    linear_combination conj p.2 ^ 6 * c6
  · change -(a * p.1 * (a * p.2) ^ 2) = a ^ 3 * -(p.1 * p.2 ^ 2)
    ring

theorem seed_ok {p : Pl} (h : p ≠ 0) : seed p ∈ Ok := by
  by_cases z : p.1 ^ 3 + conj p.2 ^ 6 = 0
  · right
    have b : p.2 ≠ 0 := by
      intro b
      rw [b, map_zero, zero_pow (by decide), add_zero] at z
      exact h (Prod.ext (pow_eq_zero_iff (by decide) |>.1 z) b)
    have e : (-(p.1 * p.2 ^ 2)) ^ 3 = ((‖p.2‖ ^ 12 : ℝ) : ℂ) := by
      have n : p.2 * conj p.2 = ((‖p.2‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have : (‖p.2‖ ^ 12 : ℝ) = (‖p.2‖ ^ 2) ^ 6 := by ring
      rw [this, Complex.ofReal_pow, ← n]
      linear_combination -(p.2 ^ 6) * z
    change (-(p.1 * p.2 ^ 2)) ^ 3 ∈ _
    rw [e]
    exact Complex.ofReal_mem_slitPlane.2 (pow_pos (norm_pos_iff.2 b) _)
  · exact .inl z

/-- The first pair on the cover. -/
def seed3 : C(L3, Two) := by
  refine ⟨Quotient.lift (fun x : S3 ↦ seed (spot x)) ?_, ?_⟩
  · rintro x y ⟨g, rfl⟩
    have a3 : ((g.val.val : ℂˣ) : ℂ) ^ 3 = 1 := root_cube g
    change seed (spot (g.val • y)) = seed (spot y)
    rw [spot_smul, seed_rot (mem_nine _), a3, one_smul]
  · refine covering3.toIsQuotientMap.continuous_iff.2 ?_
    change Continuous fun x : S3 ↦ seed (spot x)
    have := spot_cont
    unfold seed
    fun_prop

theorem seed3_spin (g : G) (x : L3) : seed3 (spin g x) = ((g.val : ℂˣ) : ℂ) ^ 3 • seed3 x := by
  obtain ⟨x, rfl⟩ := covering3.toIsQuotientMap.surjective x
  change seed (spot (g • x)) = _ • seed (spot x)
  rw [spot_smul, seed_rot (mem_nine _)]

theorem seed3_ok (x : L3) : seed3 x ∈ Ok := by
  obtain ⟨x, rfl⟩ := covering3.toIsQuotientMap.surjective x
  exact seed_ok (spot_ne x)

/-- An admissible equivariant pair that is constant on a lifted solid torus. -/
theorem calm {g : G} (hg : IsPrimitiveRoot (((g.val : ℂˣ) : ℂ) ^ 3) 3) {a : C(Face 1, L3)}
    (ha : Function.Injective fun z ↦ lens (a z)) :
    ∃ (c : Two) (F : C(L3, Two)), c.1 ≠ 0 ∧
      (∀ (h : G) x, F (spin h x) = ((h.val : ℂˣ) : ℂ) ^ 3 • F x) ∧ (∀ x, F x ∈ Ok) ∧
      ∀ z, F (a z) = c := by
  obtain ⟨c, c1, H, h0, h1, hH⟩ := Hep.torus hg (seed3.comp a) fun z ↦ seed3_ok _
  have ne : ((g.val : ℂˣ) : ℂ) ^ 3 ≠ 1 := hg.ne_one (by decide)
  have ne2 : (((g ^ 2 : G).val : ℂˣ) : ℂ) ^ 3 ≠ 1 := by
    push_cast
    rw [← pow_mul, mul_comm, pow_mul]
    exact hg.pow_ne_one_of_pos_of_lt (by decide) (by decide)
  obtain ⟨F, e, ok, v⟩ := extend hg.pow_eq_one (spin g) (spin_three g) Ok.open
    (Ok.smul hg.pow_eq_one) seed3 (seed3_spin g) seed3_ok a (fun x y k ↦ ha (congrArg lens k))
    (fun x y k ↦ by
      obtain rfl : x = y := ha ((spin_lens g (a x)).symm.trans (congrArg lens k))
      exact ne ((spin_fix _ _).1 k))
    (fun x y k ↦ by
      have k' : spin (g ^ 2) (a x) = a y := by rw [pow_two, ← spin_mul]; exact k
      obtain rfl : x = y := ha ((spin_lens _ (a x)).symm.trans (congrArg lens k'))
      exact ne2 ((spin_fix _ _).1 k')) H h0 hH
  refine ⟨c, F, c1, fun h x ↦ ?_, ok, fun z ↦ (v z).trans (h1 z)⟩
  obtain ⟨k, e1, e2⟩ := spin_pow hg h x
  rw [e1, e2]
  clear e1 e2
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', e, ih, smul_smul, ← pow_succ' (((g.val : ℂˣ) : ℂ) ^ 3)]

/-- A homogeneous function of weight three, on the lens space. -/
def down {f : Pl → ℂ} (w : Weight f) (c : ContinuousOn f {p | p ≠ 0}) : C(L3, ℂ) := by
  refine ⟨Quotient.lift (fun x : S3 ↦ f (spot x)) ?_, ?_⟩
  · rintro x y ⟨g, rfl⟩
    have a3 : ((g.val.val : ℂˣ) : ℂ) ^ 3 = 1 := root_cube g
    change f (spot (g.val • y)) = f (spot y)
    rw [spot_smul]
    exact (w _ (mem_nine _) _).trans (by rw [a3, one_mul])
  · exact covering3.toIsQuotientMap.continuous_iff.2 (c.comp_continuous spot_cont spot_ne)

theorem down_q3 {f : Pl → ℂ} (w : Weight f) (c : ContinuousOn f {p | p ≠ 0}) (x : S3) :
    down w c (q3 x) = f (spot x) := rfl

theorem down_spin {f : Pl → ℂ} (w : Weight f) (c : ContinuousOn f {p | p ≠ 0}) (g : G) (x : L3) :
    down w c (spin g x) = ((g.val : ℂˣ) : ℂ) ^ 3 * down w c x := by
  obtain ⟨x, rfl⟩ := covering3.toIsQuotientMap.surjective x
  change f (spot (g • x)) = _ * f (spot x)
  rw [spot_smul]
  exact w _ (mem_nine _) _

theorem len_spot (x : S3) : len (spot x) = 1 := by
  rw [len, quad_eq]
  have := (Puncture.sphere_iff _).1 x.2
  exact (congrArg Real.sqrt this).trans Real.sqrt_one

theorem dir_spot (x : S3) : dir (spot x) = x := by
  have := dir_place x one_pos
  rwa [place, dir_pos (spot_ne x) (place_scale x one_pos)] at this

theorem spot_dir {p : Pl} (h : p ≠ 0) : spot (dir p) = (len p)⁻¹ • p := by
  refine Prod.ext ?_ ?_
  · change (dir p).val 0 = _
    rw [dir_zero h]; simp
  · change (dir p).val 1 = _
    rw [dir_one h]; simp

/-- A function on the lens space, extended to the plane. -/
theorem spread (F : C(L3, ℂ)) : ∃ g : Pl → ℂ, Continuous g ∧ ∀ p, p ≠ 0 →
    g p = (len p : ℂ) * F (q3 (dir p)) := by
  have lc : Continuous len := by unfold len quad; fun_prop
  have l0 : len 0 = 0 := by simp [len, quad]
  refine ⟨fun p ↦ (len p : ℂ) * F (q3 (dir p)), continuous_iff_continuousAt.2 fun p ↦ ?_,
    fun p _ ↦ rfl⟩
  by_cases h : p = 0
  · subst h
    obtain ⟨C, hC⟩ := (isCompact_univ (X := L3)).exists_bound_of_continuousOn F.continuous.continuousOn
    have b : ∀ p, ‖(len p : ℂ) * F (q3 (dir p))‖ ≤ |len p| * C := fun p ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hC _ trivial) (abs_nonneg _)
    change Filter.Tendsto _ _ (𝓝 _)
    simp only [l0, Complex.ofReal_zero, zero_mul]
    refine squeeze_zero_norm b ?_
    have : Continuous fun p ↦ |len p| * C := by fun_prop
    simpa [l0] using this.tendsto 0
  · have d : ContinuousAt dir p := dir_cont.continuousAt ((isOpen_ne).mem_nhds h)
    exact (Complex.continuous_ofReal.continuousAt.comp lc.continuousAt).mul
      ((F.continuous.comp q3_cont).continuousAt.comp d)

/-- The generic pair close to a given function on the lens space. -/
theorem fine {ω : ℂ} (h : IsPrimitiveRoot ω 3) (F : C(L3, ℂ))
    (hF : ∀ (g : G) x, F (spin g x) = ((g.val : ℂˣ) : ℂ) ^ 3 * F x) {ε : ℝ} (hε : 0 < ε) :
    ∃ g z w f k, Neck ω g ε z w f k ∧ ∀ x : S3, ‖f (spot x) - F (q3 x)‖ < ε := by
  obtain ⟨g, gc, ge⟩ := spread F
  have ne {p : Pl} (l : len p = 1) : p ≠ 0 := by
    rintro rfl
    simp [len, quad] at l
  obtain ⟨z, w, f, k, N⟩ := neck h gc (fun a ha p l ↦ by
    obtain ⟨b, rfl⟩ := nine_mem ha
    have p0 := ne l
    have r0 : rot (b.val : ℂˣ) p ≠ 0 := by
      have := place_ne (b • dir p) (t := 8 * clock p) (by have := clock_pos p0; linarith)
      rwa [place_smul, place_dir p0] at this
    have lr : len (rot (b.val : ℂˣ) p) = 1 := by
      have n := nine_norm ha
      rw [len, quad_eq] at l ⊢
      rw [← l]; simp [rot, n]
    change g (rot (b.val : ℂˣ) p) = _
    rw [ge _ r0, ge _ p0, lr, l, dir_smul p0, ← spin_q3, hF]
    ring) hε
  refine ⟨g, z, w, f, k, N, fun x ↦ ?_⟩
  have := N.near (spot x) (spot_ne x)
  have u : unit (spot x) = spot x := by rw [unit, len_spot, inv_one, one_smul]
  rwa [u, ge _ (spot_ne x), len_spot, dir_spot, Complex.ofReal_one, one_mul] at this

end Chiral.Begin
