-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Law.NullSet

@[expose] public section

/-! General position for families of functions with all first derivatives.

`Fam O Ψ` : a real linear family of functions on `O` in which value and
derivative at each point can be prescribed.
`Fam.reg` : `z₀ + Ψ a` is a submersion at its zeros, for all but few `a`.
`Fam.apart` : in dimension three, `z₀ + Ψ a` and `w₀ + Ψ b` have no common zero.
`Fam.simple` : in dimension four, their common zeros are nondegenerate. -/

set_option linter.unusedSectionVars false

noncomputable section

namespace Chiral.Generic

open Module Topology MeasureTheory

variable {E P C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]

theorem partial_eq {F : E × P → C} {y : E} {a : P} (h : DifferentiableAt ℝ F (y, a)) (b : P) (c : C)
    (e : ∀ s : ℝ, F (y, a + s • b) = F (y, a) + s • c) : fderiv ℝ F (y, a) (0, b) = c := by
  have l : HasDerivAt (fun s : ℝ ↦ (y, a + s • b)) ((0 : E), b) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a
    rw [one_smul] at this
    exact (hasDerivAt_const (0 : ℝ) y).prodMk this
  have k : HasFDerivAt F (fderiv ℝ F (y, a)) (y, a + (0 : ℝ) • b) := by
    rw [zero_smul, add_zero]
    exact h.hasFDerivAt
  have d₁ := k.comp_hasDerivAt (0 : ℝ) l
  have d₂ : HasDerivAt (F ∘ fun s : ℝ ↦ (y, a + s • b)) c 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const c).const_add (F (y, a))
    rw [one_smul] at this
    exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall e)
  exact d₁.unique d₂

/-- The parameters of an overdetermined system that is affine in the parameters. -/
theorem affine_dim {F : E × P → C} {Y : Set E} (hF : ∀ y ∈ Y, ∀ a, ContDiffAt ℝ 1 F (y, a))
    (on : ∀ y ∈ Y, ∀ c, ∃ b, ∀ a, ∀ s : ℝ, F (y, a + s • b) = F (y, a) + s • c)
    (lt : finrank ℝ E < finrank ℝ C) (hP : 0 < finrank ℝ P) :
    dimH {a | ∃ y ∈ Y, F (y, a) = 0} < finrank ℝ P := by
  have := bad_dim (F := F) (Z := {x | x.1 ∈ Y ∧ F x = 0}) (fun x hx ↦ ⟨hx.2, _,
    (hF x.1 hx.1 x.2).hasStrictFDerivAt_fderiv one_ne_zero, fun c ↦ ?_⟩) lt hP
  · refine (dimH_mono ?_).trans_lt this
    rintro a ⟨y, hy, e⟩
    exact ⟨(y, a), ⟨hy, e⟩, rfl⟩
  · obtain ⟨b, hb⟩ := on x.1 hx.1 c
    exact ⟨b, partial_eq ((hF x.1 hx.1 x.2).differentiableAt one_ne_zero) b c (hb x.2)⟩

/-- A linear family of functions with all first jets. -/
structure Fam (O : Set E) (Ψ : P → E → ℂ) : Prop where
  isOpen : IsOpen O
  line : ∀ a b (s : ℝ) p, Ψ (a + s • b) p = Ψ a p + s • Ψ b p
  smooth : ∀ p ∈ O, ∀ a, ContDiffAt ℝ 2 (fun x : E × P ↦ Ψ x.2 x.1) (p, a)
  full : ∀ p ∈ O, ∀ (v : ℂ) (L : E →L[ℝ] ℂ), ∃ a, Ψ a p = v ∧ fderiv ℝ (Ψ a) p = L

variable {O : Set E} {Ψ : P → E → ℂ} (H : Fam O Ψ) {z₀ w₀ : E → ℂ}

namespace Fam

include H

theorem at_smooth {p : E} (hp : p ∈ O) (a : P) : ContDiffAt ℝ 2 (Ψ a) p := by
  have s : ContDiffAt ℝ 2 (fun q : E ↦ (q, a)) p := contDiffAt_id.prodMk contDiffAt_const
  exact ContDiffAt.comp (g := fun x : E × P ↦ Ψ x.2 x.1) p (H.smooth p hp a) s

theorem joint (hz : ∀ p ∈ O, ContDiffAt ℝ 2 z₀ p) {p : E} (hp : p ∈ O) (a : P) :
    ContDiffAt ℝ 2 (fun x : E × P ↦ z₀ x.1 + Ψ x.2 x.1) (p, a) :=
  ((hz p hp).comp (p, a) contDiffAt_fst).add (H.smooth p hp a)

theorem sum_smooth (hz : ∀ p ∈ O, ContDiffAt ℝ 2 z₀ p) {p : E} (hp : p ∈ O) (a : P) :
    ContDiffAt ℝ 2 (fun q ↦ z₀ q + Ψ a q) p := (hz p hp).add (H.at_smooth hp a)

/-- The derivative depends smoothly on the point and the parameter. -/
theorem slope (hz : ∀ p ∈ O, ContDiffAt ℝ 2 z₀ p) {p : E} (hp : p ∈ O) (a : P) :
    ContDiffAt ℝ 1 (fun x : E × P ↦ fderiv ℝ (fun q ↦ z₀ q + Ψ x.2 q) x.1) (p, a) := by
  refine ContDiffAt.fderiv (f := fun (x : E × P) q ↦ z₀ q + Ψ x.2 q) (g := fun x ↦ x.1) (n := 2)
    ?_ contDiffAt_fst (by norm_num)
  have : ContDiffAt ℝ 2 (fun y : (E × P) × E ↦ (y.2, y.1.2)) ((p, a), p) :=
    contDiffAt_snd.prodMk (contDiffAt_snd.comp _ contDiffAt_fst)
  exact (H.joint hz hp a).comp ((p, a), p) this

theorem slope_line (hz : ∀ p ∈ O, ContDiffAt ℝ 2 z₀ p) {p : E} (hp : p ∈ O) (a b : P) (s : ℝ) :
    fderiv ℝ (fun q ↦ z₀ q + Ψ (a + s • b) q) p =
      fderiv ℝ (fun q ↦ z₀ q + Ψ a q) p + s • fderiv ℝ (Ψ b) p := by
  have e : (fun q ↦ z₀ q + Ψ (a + s • b) q) = (fun q ↦ z₀ q + Ψ a q) + s • Ψ b := by
    funext q
    simp only [H.line, Pi.add_apply, Pi.smul_apply, add_assoc]
  rw [e, fderiv_add ((H.sum_smooth hz hp a).differentiableAt two_ne_zero)
    (((H.at_smooth hp b).differentiableAt two_ne_zero).const_smul s),
    fderiv_const_smul ((H.at_smooth hp b).differentiableAt two_ne_zero)]

end Fam

/-- A real linear map to the plane that is not onto is killed by a direction. -/
theorem killed {L : E →L[ℝ] ℂ} (h : ¬Function.Surjective L) :
    ∃ t : ℝ, Complex.reCLM.comp (Complex.exp (t * Complex.I) • L) = 0 := by
  have lt : L.range < ⊤ := lt_top_iff_ne_top.2 fun e ↦ h (LinearMap.range_eq_top.1 e)
  obtain ⟨f, f0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ lt
  let c : ℂ := f 1 - f Complex.I * Complex.I
  have val (s : ℂ) : f s = (c * s).re := by
    have : s = s.re • (1 : ℂ) + s.im • Complex.I := by
      simp [Complex.real_smul]
    conv_lhs => rw [this, map_add, map_smul, map_smul]
    simp [c]
    ring
  have c0 : c ≠ 0 := fun e ↦ f0 (LinearMap.ext fun s ↦ by rw [val, e]; simp)
  refine ⟨Complex.arg c, ContinuousLinearMap.ext fun x ↦ ?_⟩
  have k : f (L x) = 0 := hf ⟨x, rfl⟩
  rw [val, ← Complex.norm_mul_exp_arg_mul_I c, mul_assoc, Complex.re_ofReal_mul] at k
  exact (mul_eq_zero.1 k).resolve_left (norm_ne_zero_iff.2 c0)

theorem finrank_dual' : finrank ℝ (E →L[ℝ] ℝ) = finrank ℝ E := by
  rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq,
    Module.finrank_linearMap, finrank_self, mul_one]

namespace Fam

include H

theorem reg (hz : ∀ p ∈ O, ContDiffAt ℝ 2 z₀ p) (hP : 0 < finrank ℝ P) :
    dimH {a | ∃ p ∈ O, z₀ p + Ψ a p = 0 ∧
      ¬Function.Surjective (fderiv ℝ (fun q ↦ z₀ q + Ψ a q) p)} < finrank ℝ P := by
  let F : (E × ℝ) × P → ℂ × (E →L[ℝ] ℝ) := fun x ↦ (z₀ x.1.1 + Ψ x.2 x.1.1,
    Complex.reCLM.comp (Complex.exp (x.1.2 * Complex.I) • fderiv ℝ (fun q ↦ z₀ q + Ψ x.2 q) x.1.1))
  have main := affine_dim (F := F) (Y := {y | y.1 ∈ O}) (fun y hy a ↦ ?_) (fun y hy c ↦ ?_) ?_ hP
  · refine (dimH_mono ?_).trans_lt main
    rintro a ⟨p, hp, e, h⟩
    obtain ⟨t, ht⟩ := killed h
    exact ⟨(p, t), hp, Prod.ext e ht⟩
  · have sub : ContDiffAt ℝ 1 (fun x : (E × ℝ) × P ↦ (x.1.1, x.2)) (y, a) := by fun_prop
    have ex : ContDiffAt ℝ 1 (fun x : (E × ℝ) × P ↦ Complex.exp (x.1.2 * Complex.I)) (y, a) := by
      have : ContDiff ℝ 1 (fun x : (E × ℝ) × P ↦ ((x.1.2 : ℝ) : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (by fun_prop)
      exact ((this.mul contDiff_const).cexp).contDiffAt
    refine ContDiffAt.prodMk ?_ ?_
    · exact ((H.joint hz hy a).of_le one_le_two).comp (y, a) sub
    · have := ex.smul ((H.slope hz hy a).comp (y, a) sub)
      exact contDiffAt_const.clm_comp this
  · obtain ⟨b, h₁, h₂⟩ := H.full y.1 hy c.1
      (Complex.exp (-(y.2 * Complex.I)) • Complex.ofRealCLM.comp c.2)
    refine ⟨b, fun a s ↦ Prod.ext ?_ ?_⟩
    · change z₀ y.1 + Ψ (a + s • b) y.1 = z₀ y.1 + Ψ a y.1 + s • c.1
      rw [H.line, h₁, add_assoc]
    · change Complex.reCLM.comp (_ • fderiv ℝ (fun q ↦ z₀ q + Ψ (a + s • b) q) y.1) = _
      rw [H.slope_line hz hy, h₂]
      ext x
      have e : Complex.exp (y.2 * Complex.I) * Complex.exp (-(y.2 * Complex.I)) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      simp only [F, ContinuousLinearMap.comp_apply, smul_apply,
        add_apply, Prod.snd_add, Prod.smul_snd, Complex.reCLM_apply,
        Complex.ofRealCLM_apply, smul_eq_mul, Complex.real_smul, mul_add, Complex.add_re]
      congr 1
      rw [show Complex.exp (y.2 * Complex.I) * ((s : ℂ) * (Complex.exp (-(y.2 * Complex.I)) *
        (c.2 x : ℂ))) = (Complex.exp (y.2 * Complex.I) * Complex.exp (-(y.2 * Complex.I))) *
        ((s * c.2 x : ℝ) : ℂ) by push_cast; ring, e, one_mul, Complex.ofReal_re]
  · rw [finrank_prod, finrank_prod, finrank_dual', Complex.finrank_real_complex, finrank_self]
    omega

theorem apart (hz : ∀ p ∈ O, ContDiffAt ℝ 2 z₀ p) (hw : ∀ p ∈ O, ContDiffAt ℝ 2 w₀ p)
    (hE : finrank ℝ E < 4) (hP : 0 < finrank ℝ P) :
    dimH {a : P × P | ∃ p ∈ O, z₀ p + Ψ a.1 p = 0 ∧ w₀ p + Ψ a.2 p = 0} <
      finrank ℝ (P × P) := by
  let F : E × (P × P) → ℂ × ℂ := fun x ↦ (z₀ x.1 + Ψ x.2.1 x.1, w₀ x.1 + Ψ x.2.2 x.1)
  have main := affine_dim (F := F) (Y := O) (fun y hy a ↦ ?_) (fun y hy c ↦ ?_) ?_
    (by rw [finrank_prod]; omega)
  · refine (dimH_mono ?_).trans_lt main
    rintro a ⟨p, hp, e₁, e₂⟩
    exact ⟨p, hp, Prod.ext e₁ e₂⟩
  · refine ContDiffAt.prodMk ?_ ?_
    · exact ((H.joint hz hy a.1).of_le one_le_two).comp (y, a)
        (show ContDiffAt ℝ 1 (fun x : E × (P × P) ↦ (x.1, x.2.1)) (y, a) by fun_prop)
    · exact ((H.joint hw hy a.2).of_le one_le_two).comp (y, a)
        (show ContDiffAt ℝ 1 (fun x : E × (P × P) ↦ (x.1, x.2.2)) (y, a) by fun_prop)
  · obtain ⟨b, h₁, -⟩ := H.full y hy c.1 0
    obtain ⟨b', h₂, -⟩ := H.full y hy c.2 0
    refine ⟨(b, b'), fun a s ↦ Prod.ext ?_ ?_⟩
    · change z₀ y + Ψ (a.1 + s • b) y = z₀ y + Ψ a.1 y + s • c.1
      rw [H.line, h₁, add_assoc]
    · change w₀ y + Ψ (a.2 + s • b') y = w₀ y + Ψ a.2 y + s • c.2
      rw [H.line, h₂, add_assoc]
  · rw [finrank_prod, Complex.finrank_real_complex]
    omega

theorem simple (B : (Fin 4 → ℝ) ≃L[ℝ] E) (hz : ∀ p ∈ O, ContDiffAt ℝ 2 z₀ p)
    (hw : ∀ p ∈ O, ContDiffAt ℝ 2 w₀ p) (hP : 0 < finrank ℝ P) :
    dimH {a : P × P | ∃ p ∈ O, z₀ p + Ψ a.1 p = 0 ∧ w₀ p + Ψ a.2 p = 0 ∧ ∃ d ≠ 0,
      fderiv ℝ (fun q ↦ z₀ q + Ψ a.1 q) p d = 0 ∧ fderiv ℝ (fun q ↦ w₀ q + Ψ a.2 q) p d = 0} <
      finrank ℝ (P × P) := by
  have hE : finrank ℝ E = 4 := by rw [← B.toLinearEquiv.finrank_eq]; simp
  let V (k : Fin 4) (u : Fin 3 → ℝ) : E := B (Fin.insertNth k (1 : ℝ) u)
  have hV (k) : ContDiff ℝ 1 (V k) := by
    refine B.contDiff.comp (contDiff_pi.2 fun i ↦ ?_)
    induction i using Fin.succAboveCases k with
    | x => simpa using contDiff_const
    | p j => simpa using contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) j
  let F (k : Fin 4) : (E × (Fin 3 → ℝ)) × (P × P) → (ℂ × ℂ) × (ℂ × ℂ) := fun x ↦
    ((z₀ x.1.1 + Ψ x.2.1 x.1.1, w₀ x.1.1 + Ψ x.2.2 x.1.1),
      (fderiv ℝ (fun q ↦ z₀ q + Ψ x.2.1 q) x.1.1 (V k x.1.2),
        fderiv ℝ (fun q ↦ w₀ q + Ψ x.2.2 q) x.1.1 (V k x.1.2)))
  have main (k : Fin 4) := affine_dim (F := F k) (Y := {y | y.1 ∈ O}) (fun y hy a ↦ ?_)
    (fun y hy c ↦ ?_) ?_ (by rw [finrank_prod]; omega)
  · have all : dimH (⋃ k, {a : P × P | ∃ y ∈ {y : E × (Fin 3 → ℝ) | y.1 ∈ O}, F k (y, a) = 0}) <
        finrank ℝ (P × P) := by
      rw [dimH_iUnion]
      obtain ⟨k, hk⟩ := exists_eq_ciSup_of_finite
        (f := fun k ↦ dimH {a : P × P | ∃ y ∈ {y : E × (Fin 3 → ℝ) | y.1 ∈ O}, F k (y, a) = 0})
      rw [← hk]
      exact main k
    refine (dimH_mono ?_).trans_lt all
    rintro a ⟨p, hp, e₁, e₂, d, d0, h₁, h₂⟩
    have x0 : B.symm d ≠ 0 := fun e ↦ d0 (by simpa using congrArg B e)
    obtain ⟨k, hk⟩ := Function.ne_iff.1 x0
    have hk : B.symm d k ≠ 0 := hk
    let u : Fin 3 → ℝ := fun j ↦ (B.symm d k)⁻¹ * B.symm d (k.succAbove j)
    have e : V k u = (B.symm d k)⁻¹ • d := by
      apply B.symm.injective
      rw [map_smul]
      change B.symm (B _) = _
      rw [B.symm_apply_apply]
      funext i
      induction i using Fin.succAboveCases k with
      | x => simp [hk]
      | p j => simp [u]
    refine Set.mem_iUnion.2 ⟨k, (p, u), hp, Prod.ext (Prod.ext e₁ e₂) (Prod.ext ?_ ?_)⟩
    · change fderiv ℝ (fun q ↦ z₀ q + Ψ a.1 q) p (V k u) = 0
      rw [e, map_smul, h₁, smul_zero]
    · change fderiv ℝ (fun q ↦ w₀ q + Ψ a.2 q) p (V k u) = 0
      rw [e, map_smul, h₂, smul_zero]
  · have s₁ : ContDiffAt ℝ 1 (fun x : (E × (Fin 3 → ℝ)) × (P × P) ↦ (x.1.1, x.2.1)) (y, a) := by
      fun_prop
    have s₂ : ContDiffAt ℝ 1 (fun x : (E × (Fin 3 → ℝ)) × (P × P) ↦ (x.1.1, x.2.2)) (y, a) := by
      fun_prop
    have s₃ : ContDiffAt ℝ 1 (fun x : (E × (Fin 3 → ℝ)) × (P × P) ↦ V k x.1.2) (y, a) :=
      ((hV k).comp (contDiff_snd.comp contDiff_fst)).contDiffAt
    refine (ContDiffAt.prodMk ?_ ?_).prodMk (ContDiffAt.prodMk ?_ ?_)
    · exact ((H.joint hz hy a.1).of_le one_le_two).comp (y, a) s₁
    · exact ((H.joint hw hy a.2).of_le one_le_two).comp (y, a) s₂
    · exact ((H.slope hz hy a.1).comp (y, a) s₁).clm_apply s₃
    · exact ((H.slope hw hy a.2).comp (y, a) s₂).clm_apply s₃
  · let f : E →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k).comp
      B.symm.toContinuousLinearMap
    have f1 : f (V k y.2) = 1 := by simp [f, V]
    obtain ⟨b, h₁, h₂⟩ := H.full y.1 hy c.1.1 (f.smulRight c.2.1)
    obtain ⟨b', h₁', h₂'⟩ := H.full y.1 hy c.1.2 (f.smulRight c.2.2)
    refine ⟨(b, b'), fun a s ↦ Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)⟩
    · change z₀ y.1 + Ψ (a.1 + s • b) y.1 = z₀ y.1 + Ψ a.1 y.1 + s • c.1.1
      rw [H.line, h₁, add_assoc]
    · change w₀ y.1 + Ψ (a.2 + s • b') y.1 = w₀ y.1 + Ψ a.2 y.1 + s • c.1.2
      rw [H.line, h₁', add_assoc]
    · change fderiv ℝ (fun q ↦ z₀ q + Ψ (a.1 + s • b) q) y.1 (V k y.2) =
        fderiv ℝ (fun q ↦ z₀ q + Ψ a.1 q) y.1 (V k y.2) + s • c.2.1
      rw [H.slope_line hz hy, h₂, add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, f1, one_smul]
    · change fderiv ℝ (fun q ↦ w₀ q + Ψ (a.2 + s • b') q) y.1 (V k y.2) =
        fderiv ℝ (fun q ↦ w₀ q + Ψ a.2 q) y.1 (V k y.2) + s • c.2.2
      rw [H.slope_line hw hy, h₂', add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, f1, one_smul]
  · simp only [finrank_prod, Complex.finrank_real_complex, hE, finrank_fintype_fun_eq_card,
      Fintype.card_fin]
    norm_num

end Fam

end Chiral.Generic
