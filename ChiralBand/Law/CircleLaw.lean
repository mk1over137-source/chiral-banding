-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import Mathlib
public import ChiralBand.Law.CoverLaw

@[expose] public section

/-! The signature law for a triple cover pulled back from the circle.

`Cube` : `N` is the set of pairs of a point of `M` and a cube root of `θ` there.
`pieces` : over an open set with a continuous cube root of `θ`, the cover is
three disjoint copies of that set.
`circle` : for closed oriented topological manifolds of dimension divisible by
four, the signature of such a cover is three times the signature of the base. -/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Chiral.Carrier

open Module TopologicalSpace Topology

section Roots

/-- A primitive cube root of one on the circle. -/
theorem primitive : IsPrimitiveRoot (Circle.exp (2 * Real.pi / 3)) 3 := by
  apply IsPrimitiveRoot.of_map_of_injective (f := Circle.coeHom) ?_ Circle.coe_injective
  have := Complex.isPrimitiveRoot_exp 3 (by decide)
  convert this using 1
  change Complex.exp _ = _
  push_cast
  ring_nf

/-- Two cube roots of one number differ by a cube root of one. -/
theorem roots {z w : Circle} (h : z ^ 3 = w ^ 3) :
    ∃ r : Fin 3, z = Circle.exp (2 * Real.pi / 3) ^ (r : ℕ) * w := by
  have one : (z / w) ^ 3 = 1 := by rw [div_pow, h, div_self']
  have prim := primitive.map_of_injective (f := Circle.coeHom) Circle.coe_injective
  obtain ⟨r, hr, e⟩ := prim.eq_pow_of_pow_eq_one (ξ := Circle.coeHom (z / w))
    (by rw [← map_pow, one, map_one])
  refine ⟨⟨r, hr⟩, ?_⟩
  rw [← map_pow] at e
  rw [show Circle.exp (2 * Real.pi / 3) ^ r = z / w from Circle.coe_injective e, div_mul_cancel]

theorem distinct {r s : Fin 3} {w : Circle}
    (h : Circle.exp (2 * Real.pi / 3) ^ (r : ℕ) * w = Circle.exp (2 * Real.pi / 3) ^ (s : ℕ) * w) :
    r = s :=
  Fin.ext (primitive.pow_inj r.2 s.2 (mul_right_cancel h))

/-- Away from minus one, a point of the circle has a continuous argument. -/
theorem slit {z : Circle} (h : -1 < (z : ℂ).re) : (z : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra hc
  push Not at hc
  have := Circle.normSq_coe z
  rw [Complex.normSq_apply, hc.2] at this
  nlinarith [hc.1]

theorem cube (z : Circle) : Circle.exp (Complex.arg z / 3) ^ 3 = z := by
  rw [← Circle.exp_nsmul, nsmul_eq_mul]
  convert Circle.exp_arg z using 2
  push_cast
  ring

/-- A continuous cube root of a map that avoids minus one. -/
theorem lift {X : Type} [TopologicalSpace X] (f : C(X, Circle)) (h : ∀ x, -1 < (f x : ℂ).re) :
    ∃ r : C(X, Circle), ∀ x, r x ^ 3 = f x := by
  refine ⟨⟨fun x ↦ Circle.exp (Complex.arg (f x) / 3), ?_⟩, fun x ↦ cube _⟩
  refine Circle.exp.continuous.comp (Continuous.div_const ?_ _)
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  exact ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg (slit (h x)))
    (continuous_subtypeVal.comp f.continuous).continuousAt

/-- A continuous cube root of a map that avoids one. -/
theorem lift' {X : Type} [TopologicalSpace X] (f : C(X, Circle)) (h : ∀ x, (f x : ℂ).re < 1) :
    ∃ r : C(X, Circle), ∀ x, r x ^ 3 = f x := by
  have two : Circle.exp Real.pi * Circle.exp Real.pi = 1 := by
    rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
  have neg (z : Circle) : ((Circle.exp Real.pi * z : Circle) : ℂ) = -z := by
    rw [Circle.coe_mul, Circle.coe_exp, Complex.exp_pi_mul_I, neg_one_mul]
  obtain ⟨r, hr⟩ := lift (f := ⟨fun x ↦ Circle.exp Real.pi * f x,
    continuous_const.mul f.continuous⟩) fun x ↦ by
      change -1 < ((Circle.exp Real.pi * f x : Circle) : ℂ).re
      rw [neg, Complex.neg_re]
      linarith [h x]
  refine ⟨⟨fun x ↦ Circle.exp Real.pi * r x, continuous_const.mul r.continuous⟩, fun x ↦ ?_⟩
  change (Circle.exp Real.pi * r x) ^ 3 = f x
  rw [mul_pow, hr]
  change Circle.exp Real.pi ^ 3 * (Circle.exp Real.pi * f x) = f x
  have four : Circle.exp Real.pi ^ 3 * Circle.exp Real.pi = 1 := by
    rw [pow_succ, pow_two, two, one_mul, two]
  rw [← mul_assoc, four, one_mul]

end Roots

variable {M N E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E M] [ChartedSpace E N]
  {n : ℕ} (o : TauCeti.HomologicalOrientation M E n) (w : TauCeti.HomologicalOrientation N E n)
  (hn : finrank ℝ E = n)

/-- `N` is the triple cover of `M` pulled back from cubing on the circle. -/
structure Cube (θ : C(M, Circle)) (π : C(N, M)) (φ : C(N, Circle)) : Prop where
  root : ∀ y, φ y ^ 3 = θ (π y)
  inj : ∀ y z, π y = π z → φ y = φ z → y = z
  all : ∀ x z, z ^ 3 = θ x → ∃ y, π y = x ∧ φ y = z

/-- The orientation of `N` is lifted from `M`: every local section of the
projection over an open set preserves it. -/
def Lifted (π : C(N, M)) : Prop :=
  ∀ (U : Opens M) (s : C(U, N)) (hs : IsOpenEmbedding s), (∀ x, π (s x) = x) →
    w.comap hs = o.comap U.isOpenEmbedding'

variable {θ : C(M, Circle)} {π : C(N, M)} {φ : C(N, Circle)}

omit [CompactSpace M] [T2Space N] in
/-- Over an open set with a continuous cube root of `θ`, the cover is three
disjoint copies of the set. -/
theorem pieces (c : Cube θ π φ) (U : Opens M) (ρ : C(U, Circle))
    (hρ : ∀ x, ρ x ^ 3 = θ x) :
    ∃ j : Fin 3 → C(U, N), (∀ r, IsOpenEmbedding (j r)) ∧ (∀ r x, π (j r x) = x) ∧
      (∀ r s, r ≠ s → Disjoint (Set.range (j r)) (Set.range (j s))) ∧
      ⋃ r, Set.range (j r) = π ⁻¹' U := by
  let a (r : Fin 3) : Circle := Circle.exp (2 * Real.pi / 3) ^ (r : ℕ)
  have ha (r) : a r ^ 3 = 1 := by
    rw [← pow_mul, mul_comm (r : ℕ), pow_mul, primitive.pow_eq_one, one_pow]
  have ex (r : Fin 3) (x : U) : ∃ y, π y = x ∧ φ y = a r * ρ x :=
    c.all x _ (by rw [mul_pow, ha, one_mul, hρ])
  choose g gp gf using ex
  -- The pair of maps embeds `N`, so the sections are continuous.
  have emb : IsClosedEmbedding fun y ↦ (π y, φ y) :=
    (π.continuous.prodMk φ.continuous).isClosedEmbedding fun y z h ↦
      c.inj y z (congrArg Prod.fst h) (congrArg Prod.snd h)
  have cg (r) : Continuous (g r) := by
    rw [emb.isInducing.continuous_iff]
    have : (fun y ↦ (π y, φ y)) ∘ g r = fun x : U ↦ ((x : M), a r * ρ x) :=
      funext fun x ↦ Prod.ext (gp r x) (gf r x)
    rw [this]
    exact continuous_subtypeVal.prodMk (continuous_const.mul ρ.continuous)
  -- The image of one section is where the other two roots are avoided.
  have im (r) (y : N) (hy : π y ∈ U) : y ∈ Set.range (g r) ↔ φ y = a r * ρ ⟨π y, hy⟩ := by
    constructor
    · rintro ⟨x, rfl⟩
      rw [gf]
      congr 2
      exact Subtype.ext (gp r x).symm
    · intro h
      exact ⟨⟨π y, hy⟩, c.inj _ _ (gp r _) ((gf r _).trans h.symm)⟩
  have up (r) (y : N) (hy : y ∈ Set.range (g r)) : π y ∈ U := by
    obtain ⟨x, rfl⟩ := hy
    exact (gp r x).symm ▸ x.2
  have some (y : N) (hy : π y ∈ U) : ∃ r, y ∈ Set.range (g r) := by
    obtain ⟨r, hr⟩ := roots (z := φ y) (w := ρ ⟨π y, hy⟩) (by rw [c.root, hρ])
    exact ⟨r, (im r y hy).2 hr⟩
  have dis (r s) (rs : r ≠ s) : Disjoint (Set.range (g r)) (Set.range (g s)) := by
    refine Set.disjoint_left.2 fun y hr hs ↦ rs ?_
    exact distinct (((im r y (up r y hr)).1 hr).symm.trans ((im s y (up r y hr)).1 hs))
  have opn (r) : IsOpen (Set.range (g r)) := by
    have ho : IsOpen (π ⁻¹' (U : Set M)) := U.isOpen.preimage π.continuous
    have hs (s : Fin 3) : IsOpen {y : π ⁻¹' (U : Set M) | φ y ≠ a s * ρ ⟨π y, y.2⟩} :=
      isOpen_ne_fun (φ.continuous.comp continuous_subtypeVal)
        (continuous_const.mul (ρ.continuous.comp
          ((π.continuous.comp continuous_subtypeVal).subtype_mk _)))
    have hall : IsOpen (⋂ s ∈ {s : Fin 3 | s ≠ r},
        {y : π ⁻¹' (U : Set M) | φ y ≠ a s * ρ ⟨π y, y.2⟩}) :=
      (Set.toFinite _).isOpen_biInter fun s _ ↦ hs s
    convert ho.isOpenMap_subtypeVal _ hall using 1
    ext y
    constructor
    · intro hy
      refine ⟨⟨y, up r y hy⟩, Set.mem_iInter₂.2 fun s hs e ↦ ?_, rfl⟩
      exact Set.disjoint_left.1 (dis s r hs) ((im s y (up r y hy)).2 e) hy
    · rintro ⟨⟨y, hy⟩, h, rfl⟩
      obtain ⟨s, hs⟩ := some y hy
      by_cases e : s = r
      · exact e ▸ hs
      · exact absurd ((im s y hy).1 hs) (Set.mem_iInter₂.1 h s e)
  refine ⟨fun r ↦ ⟨g r, cg r⟩, fun r ↦ ⟨?_, opn r⟩, gp, dis, ?_⟩
  · refine IsEmbedding.of_comp (cg r) π.continuous ?_
    exact (funext (gp r) : π ∘ g r = Subtype.val) ▸ IsEmbedding.subtypeVal
  · ext y
    exact ⟨fun h ↦ by obtain ⟨r, hr⟩ := Set.mem_iUnion.1 h; exact up r y hr,
      fun h ↦ Set.mem_iUnion.2 (some y h)⟩

/-- Over an open set with a continuous cube root of `θ` the signature triples. -/
theorem triples (c : Cube θ π φ) (l : Lifted o w π) {p : ℕ} (h : p + p = n) (U : Opens M)
    (ρ : C(U, Circle)) (hρ : ∀ x, ρ x ^ 3 = θ x) :
    Chiral.Level.sig (inter w hn h) (carried w hn ℚ h (π ⁻¹' U)) =
      3 * Chiral.Level.sig (inter o hn h) (carried o hn ℚ h (U : Set M)) := by
  obtain ⟨j, hj, sec, dis, all⟩ := pieces c U ρ hρ
  have := triple o w hn (i := ⟨Subtype.val, continuous_subtypeVal⟩) U.isOpenEmbedding' hj
    (fun r ↦ l U (j r) (hj r) (sec r)) dis h
  rw [all] at this
  convert this using 4
  exact Subtype.range_val.symm

/-- The signature law for a triple cover pulled back from the circle. No smooth
structure, triangulation or transversality is used. -/
theorem circle (c : Cube θ π φ) (l : Lifted o w π) {p : ℕ} (h : p + p = n) (ep : Even p) :
    Chiral.Level.total (inter w hn h) = 3 * Chiral.Level.total (inter o hn h) := by
  have := finite o hn ℚ h
  have := finite w hn ℚ h
  let f : M → ℝ := fun x ↦ (θ x : ℂ).re
  have hf : Continuous f :=
    Complex.continuous_re.comp (continuous_subtypeVal.comp θ.continuous)
  refine Chiral.Level.circle (inter_symm o hn h ep) (inter_nondegenerate o hn h)
    (levels o hn h f hf) (inter_symm w hn h ep) (inter_nondegenerate w hn h)
    (levels w hn h (f ∘ π) (hf.comp π.continuous)) (a := -1) (b := 1) (by norm_num) ?_ ?_
  · intro t lt _
    obtain ⟨ρ, hρ⟩ := lift (θ.comp ⟨Subtype.val, continuous_subtypeVal⟩ : C({x | t < f x}, Circle))
      fun x ↦ lt.trans x.2
    exact triples o w hn c l h ⟨{x | t < f x}, isOpen_lt continuous_const hf⟩ ρ hρ
  · intro t _ lt
    obtain ⟨ρ, hρ⟩ := lift' (θ.comp ⟨Subtype.val, continuous_subtypeVal⟩ : C({x | f x < t}, Circle))
      fun x ↦ lt_trans x.2 lt
    exact triples o w hn c l h ⟨{x | f x < t}, isOpen_lt hf continuous_const⟩ ρ hρ

end Chiral.Carrier
