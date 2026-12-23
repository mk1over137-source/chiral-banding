-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Law.Cover
public import ChiralBand.Law.Slab
public import ChiralBand.Law.Frame

@[expose] public section

/-! The tube around the zero curve of the first section. -/

noncomputable section

namespace Chiral.Fit

open Topology LensTower FreePlug Chiral.Carrier Chiral.Generic Chiral.Begin Module
open scoped ComplexConjugate

theorem one_spot (x : S3) : One (spot x) := by
  have := (Puncture.sphere_iff _).1 x.2
  change x.val 0 * conj (x.val 0) + x.val 1 * conj (x.val 1) = 1
  rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  rw [← Complex.ofReal_add, this, Complex.ofReal_one]

theorem spin_cases {g : G} (hg : IsPrimitiveRoot (((g.val : ℂˣ) : ℂ) ^ 3) 3) {x y : L3}
    (h : Begin.lens x = Begin.lens y) : x = y ∨ x = spin g y ∨ x = spin g (spin g y) := by
  obtain ⟨a, rfl⟩ := lens_eq h
  obtain ⟨k, e, -⟩ := spin_pow hg a y
  have per : Function.IsPeriodicPt (spin g) 3 y := spin_three g y
  rw [← per.iterate_mod_apply k] at e
  have : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases this with j | j | j <;> rw [j] at e
  · exact .inl e
  · exact .inr (.inl e)
  · exact .inr (.inr e)

theorem lens_local : IsLocalHomeomorph Begin.lens := lensCover.isCoveringMap.isLocalHomeomorph

variable {ω : ℂ} {b z w f k : Pl → ℂ} {ε : ℝ}

/-- The section of the first end, on the threefold cover. -/
abbrev sec (N : Neck ω b ε z w f k) : C(L3, ℂ) :=
  down N.weight_f fun p hp ↦ (N.smooth_f p hp).continuousAt.continuousWithinAt

theorem sec_dir (N : Neck ω b ε z w f k) {p : Pl} (hp : p ≠ 0) : sec N (q3 (dir p)) = f p := by
  refine (down_q3 _ _ _).trans ?_
  rw [spot_dir hp]
  exact N.hom_f _ (inv_pos.2 (len_pos hp)) p

/-- In the charts of the lens space the section is a submersion at its zeros. -/
theorem sec_reg (N : Neck ω b ε z w f k) {O : Set L9} (hO : IsOpen O) {s : L9 → L3}
    (cs : ContinuousOn s O) (hs : ∀ y ∈ O, Begin.lens (s y) = y) {y : L9} (hy : y ∈ O)
    (z0 : sec N (s y) = 0) :
    ∃ q u, Lens3 q u ∧ q u = y ∧ ContDiffAt ℝ 1 ((fun y ↦ sec N (s y)) ∘ q) u ∧
      Function.Surjective (fderiv ℝ ((fun y ↦ sec N (s y)) ∘ q) u) := by
  obtain ⟨x, rfl⟩ := covering9.toIsQuotientMap.surjective y
  have o := one_spot x
  have g0 : gno (spot x) 0 = spot x := by simp [gno]
  have q0 : lens3 (spot x) 0 = q9 x := by rw [lens3, g0, dir_spot]
  let r (t : Tri) : L3 := q3 (dir (gno (spot x) t))
  have cr : Continuous r := q3_cont.comp (dir_gno_cont o)
  have lr (t : Tri) : Begin.lens (r t) = lens3 (spot x) t := rfl
  have cq : Continuous (lens3 (spot x)) := Begin.lens.continuous.comp cr
  obtain ⟨a, ha⟩ := lens_eq (((hs _ hy).trans q0.symm).trans (lr 0).symm)
  have near : ∀ᶠ t in 𝓝 (0 : Tri), s (lens3 (spot x) t) = spin a (r t) := by
    obtain ⟨φ, hφ, eφ⟩ := lens_local (s (q9 x))
    have c1 : ContinuousAt (fun t ↦ s (lens3 (spot x) t)) 0 := by
      have : ContinuousAt s (lens3 (spot x) 0) := by
        rw [q0]; exact cs.continuousAt (hO.mem_nhds hy)
      exact this.comp cq.continuousAt
    have c2 : ContinuousAt (fun t ↦ spin a (r t)) 0 := ((spin a).continuous.comp cr).continuousAt
    have m1 := c1 (φ.open_source.mem_nhds (by simp only [q0]; exact hφ))
    have m2 := c2 (φ.open_source.mem_nhds (by change spin a (r 0) ∈ _; rw [← ha]; exact hφ))
    have m3 : ∀ᶠ t in 𝓝 (0 : Tri), lens3 (spot x) t ∈ O :=
      cq.continuousAt (hO.mem_nhds (by rw [q0]; exact hy))
    filter_upwards [m1, m2, m3] with t h1 h2 h3
    refine φ.injOn h1 h2 ?_
    rw [← eφ, hs _ h3, spin_lens]
    rfl
  let α : ℂ := ((a.val : ℂˣ) : ℂ) ^ 3
  have α0 : α ≠ 0 := pow_ne_zero _ (Units.ne_zero _)
  have form : ((fun y ↦ sec N (s y)) ∘ lens3 (spot x)) =ᶠ[𝓝 0] fun t ↦ α * f (gno (spot x) t) := by
    filter_upwards [near] with t ht
    change sec N (s (lens3 (spot x) t)) = _
    rw [ht]
    refine (down_spin _ _ a (r t)).trans ?_
    rw [show down _ _ (r t) = _ from sec_dir N (gno_ne o t)]
  have p0 := gno_ne o 0
  have fz : f (gno (spot x) 0) = 0 := by
    have := form.self_of_nhds
    change sec N (s (lens3 (spot x) 0)) = _ at this
    rw [q0, z0] at this
    exact (mul_eq_zero.1 this.symm).resolve_left α0
  have sf := N.smooth_f _ p0
  have sg : ContDiffAt ℝ 1 (fun t ↦ f (gno (spot x) t)) 0 :=
    ContDiffAt.comp (f := gno (spot x)) 0 (sf.of_le (by norm_num)) (gno_smooth _).contDiffAt
  refine ⟨lens3 (spot x), 0, ⟨spot x, o, rfl⟩, q0,
    (contDiffAt_const.mul sg).congr_of_eventuallyEq form, ?_⟩
  rw [form.fderiv_eq]
  have back : f =ᶠ[𝓝 (gno (spot x) 0)] fun p ↦ f (gno (spot x) (cog (spot x) p)) := by
    have c : Continuous fun p ↦ (pair (spot x) p).re :=
      Complex.continuous_re.comp (pair_smooth _).continuous
    have : ∀ᶠ p in 𝓝 (gno (spot x) 0), 0 < (pair (spot x) p).re :=
      c.continuousAt.eventually (lt_mem_nhds (by change 0 < (pair _ _).re; rw [gno_re o]; exact one_pos))
    filter_upwards [this] with p hp
    conv_lhs => rw [← gno_cog o hp.ne']
    exact N.hom_f _ hp _
  intro v
  obtain ⟨d, hd⟩ := N.onto_f _ p0 fz (α⁻¹ * v)
  have cd := (cog_smooth (s := spot x) (x := gno (spot x) 0) (by rw [gno_re o]; exact one_ne_zero)).differentiableAt one_ne_zero
  have c0 : cog (spot x) (gno (spot x) 0) = 0 := cog_gno o 0
  have dg : DifferentiableAt ℝ (fun t ↦ f (gno (spot x) t)) (cog (spot x) (gno (spot x) 0)) := by
    rw [c0]; exact sg.differentiableAt one_ne_zero
  have e1 := back.fderiv_eq (𝕜 := ℝ)
  rw [show (fun p ↦ f (gno (spot x) (cog (spot x) p))) =
    (fun t ↦ f (gno (spot x) t)) ∘ cog (spot x) from rfl, fderiv_comp _ dg cd, c0] at e1
  rw [e1] at hd
  refine ⟨fderiv ℝ (cog (spot x)) (gno (spot x) 0) d, ?_⟩
  rw [fderiv_const_mul (sg.differentiableAt one_ne_zero)]
  change α * _ = v
  exact (congrArg (α * ·) hd).trans (mul_inv_cancel_left₀ α0 v)

/-- A tube around the zero curve, in the complement of a closed set, lifted to the cover. -/
theorem tube_zero (N : Neck ω b ε z w f k) {t : C(L3, ℂ)}
    (tw : ∀ (a : G) x, t (spin a x) = ((a.val : ℂˣ) : ℂ) ^ 3 * t x)
    {g : G} (hg : IsPrimitiveRoot (((g.val : ℂˣ) : ℂ) ^ 3) 3) {C : Set L9} (hC : IsClosed C)
    (slit : ∀ x, sec N x = 0 → t x ^ 3 ∈ Complex.slitPlane)
    (off : ∀ x, sec N x = 0 → Begin.lens x ∉ C) :
    ∃ (F : Type) (_ : TopologicalSpace F) (_ : CompactSpace F) (_ : Nonempty (ChartedSpace ℝ F))
      (τ : C(F × ℂ, L9)) (s : C(F × ℂ, L3)), IsOpenEmbedding τ ∧ (∀ q, Begin.lens (s q) = τ q) ∧
      (∀ q, τ q ∉ C) ∧ (∀ x, sec N x = 0 → ∃ a, Begin.lens x = τ (a, 0)) := by
  let bad : Set L3 := (({x : L3 | t x ^ 3 ∈ Complex.slitPlane} : Set L3))ᶜ
  have cb : IsClosed bad := (Complex.isOpen_slitPlane.preimage (t.continuous.pow 3)).isClosed_compl
  let O : Set L9 := (Begin.lens '' bad)ᶜ ∩ Cᶜ
  have hO : IsOpen O := ((Begin.lens.continuous.isClosedMap _ cb).isOpen_compl).inter hC.isOpen_compl
  have cube (a : G) : (((a.val : ℂˣ) : ℂ) ^ 3) ^ 3 = 1 := by rw [← pow_mul]; exact mem_nine a
  have inO {x : L3} (hx : sec N x = 0) : Begin.lens x ∈ O := by
    refine ⟨?_, off x hx⟩
    rintro ⟨y, hy, e⟩
    obtain ⟨a, rfl⟩ := lens_eq e
    refine hy ?_
    change t (spin a x) ^ 3 ∈ Complex.slitPlane
    rw [tw, mul_pow, cube, one_mul]
    exact slit x hx
  obtain ⟨S, cS, lS, -, -⟩ := slit_sheets (π := Begin.lens) (σ := spin g) (U := O) lens_local lens_onto
    hg (spin_lens g) (fun x y e ↦ spin_cases hg e) t (tw g) fun x hx ↦ by
      by_contra k
      exact hx.1 ⟨x, k, rfl⟩
  let v (y : L9) : ℂ := sec N (S 0 y)
  have vz (x : L3) (hx : sec N x = 0) : v (Begin.lens x) = 0 := by
    obtain ⟨a, ha⟩ := lens_eq (lS 0 _ (inO hx))
    change sec N (S 0 (Begin.lens x)) = 0
    rw [ha]
    exact (down_spin _ _ a x).trans (by rw [show down _ _ x = 0 from hx, mul_zero])
  have sub : ∀ y ∈ O, v y = 0 → ∃ q u, Lens3 q u ∧ q u = y ∧ ContDiffAt ℝ 1 (v ∘ q) u ∧
      Function.Surjective (fderiv ℝ (v ∘ q) u) :=
    fun y hy e ↦ sec_reg N hO (cS 0) (lS 0) hy e
  have set_eq : {y | y ∈ O ∧ v y = 0} = Begin.lens '' {x | sec N x = 0} := by
    ext y
    constructor
    · rintro ⟨hy, e⟩; exact ⟨S 0 y, e, lS 0 y hy⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨inO hx, vz x hx⟩
  have cF : IsCompact {y | y ∈ O ∧ v y = 0} := by
    rw [set_eq]
    exact ((isClosed_singleton.preimage (sec N).continuous).isCompact).image Begin.lens.continuous
  obtain ⟨τ, oτ, τ0, τO, -⟩ := Chiral.Carrier.tube Lens3.soft hO cF sub (𝒬 := fun _ p ↦ p ∈ O) fun y hy _ ↦
    (continuousAt_snd (p := (y, y))) (hO.mem_nhds hy)
  refine ⟨Chiral.Carrier.Zeros O v, inferInstance, isCompact_iff_compactSpace.1 cF,
    ⟨Slab.charted (Chiral.Carrier.surface Lens3.soft (B := ℝ) (by simp) hO sub)⟩, ⟨τ, oτ.continuous⟩,
    ⟨fun q ↦ S 0 (τ q), (cS 0).comp_continuous oτ.continuous fun q ↦ τO q.1 q.2⟩, oτ,
    fun q ↦ lS 0 _ (τO q.1 q.2), fun q ↦ (τO q.1 q.2).2, fun x hx ↦ ?_⟩
  exact ⟨⟨Begin.lens x, inO hx, vz x hx⟩, (τ0 ⟨Begin.lens x, inO hx, vz x hx⟩).symm⟩

end Chiral.Fit
