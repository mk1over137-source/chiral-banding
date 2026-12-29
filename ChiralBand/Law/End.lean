module

public import ChiralBand.Covering

@[expose] public section

noncomputable section
namespace Chiral.Generic
open Module Topology MeasureTheory
variable {E P C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
lemma zero_dim {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {F : X → C} {Z : Set X}
    (h : ∀ x ∈ Z, F x = 0 ∧ ∃ F' : X →L[ℝ] C, HasStrictFDerivAt F F' x ∧ Function.Surjective F') :
    dimH Z ≤ ((finrank ℝ X - finrank ℝ C : ℕ) : ENNReal) := by
  by_contra c
  obtain ⟨x, hx, k⟩ := exists_mem_nhdsWithin_lt_dimH_of_lt_dimH (not_le.1 c)
  obtain ⟨h0, F', hF, on⟩ := h x hx
  have r : F'.range = ⊤ := LinearMap.range_eq_top.2 on
  let g := hF.implicitFunction F F' r (F x)
  obtain ⟨K, s, hs, lip⟩ := (hF.to_implicitFunction r).exists_lipschitzOnWith
  let φ := hF.implicitToOpenPartialHomeomorph F F' r
  have tend : Filter.Tendsto (fun y ↦ (φ y).2) (𝓝 x) (𝓝 0) := by
    have := (φ.continuousAt (hF.mem_implicitToOpenPartialHomeomorph_source r)).tendsto
    have e : φ x = (F x, 0) := hF.implicitToOpenPartialHomeomorph_self r
    rw [e] at this
    exact (continuous_snd.tendsto _).comp this
  have ev : ∀ᶠ y in 𝓝 x, g (φ y).2 = y ∨ F y ≠ 0 := by
    filter_upwards [hF.eq_implicitFunction r] with y hy
    by_cases c : F y = 0
    · left
      change hF.implicitFunction F F' r (F x) _ = y
      rw [h0, ← c]
      exact hy
    · exact Or.inr c
  have small : Z ∩ {y | g (φ y).2 = y ∧ (φ y).2 ∈ s} ∈ 𝓝[Z] x := by
    refine Filter.inter_mem self_mem_nhdsWithin ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Filter.inter_mem ev (tend hs)),
      self_mem_nhdsWithin] with y hy hZ
    exact ⟨hy.1.resolve_right (not_not.2 (h y hZ).1), hy.2⟩
  refine absurd (k _ small) (not_lt.2 ?_)
  have sub : Z ∩ {y | g (φ y).2 = y ∧ (φ y).2 ∈ s} ⊆ g '' s := fun y hy ↦ ⟨_, hy.2.2, hy.2.1⟩
  refine (dimH_mono sub).trans (lip.dimH_image_le.trans ((dimH_mono (Set.subset_univ _)).trans ?_))
  rw [Real.dimH_univ_eq_finrank]
  have := F'.toLinearMap.finrank_range_add_finrank_ker
  have r' : finrank ℝ F'.toLinearMap.range = finrank ℝ C := by
    rw [show F'.toLinearMap.range = ⊤ from r, finrank_top]
  rw [r'] at this
  have e : finrank ℝ F'.ker = finrank ℝ X - finrank ℝ C := by omega
  rw [e]
lemma bad_dim {F : E × P → C} {Z : Set (E × P)}
    (h : ∀ x ∈ Z, F x = 0 ∧ ∃ F' : E × P →L[ℝ] C, HasStrictFDerivAt F F' x ∧
      Function.Surjective fun a ↦ F' (0, a)) (lt : finrank ℝ E < finrank ℝ C)
    (hP : 0 < finrank ℝ P) :
    dimH (Prod.snd '' Z) < finrank ℝ P := by
  have key : dimH Z ≤ ((finrank ℝ (E × P) - finrank ℝ C : ℕ) : ENNReal) := by
    refine zero_dim (F := F) fun x hx ↦ ?_
    obtain ⟨a, F', b, c⟩ := h x hx
    refine ⟨a, F', b, fun y ↦ ?_⟩
    obtain ⟨t, ht⟩ := c y
    exact ⟨_, ht⟩
  refine (LipschitzWith.prod_snd.dimH_image_le Z).trans_lt (key.trans_lt ?_)
  · rw [finrank_prod]
    exact_mod_cast (by omega : finrank ℝ E + finrank ℝ P - finrank ℝ C < finrank ℝ P)
omit [FiniteDimensional ℝ P] in
lemma good_dense {S : Set P} (h : dimH S < finrank ℝ P) {U : Set P} (hU : IsOpen U)
    (ne : U.Nonempty) : ∃ a ∈ U, a ∉ S := by
  obtain ⟨a, ha, hU'⟩ := (dense_compl_of_dimH_lt_finrank h).inter_open_nonempty U hU ne
  exact ⟨a, ha, hU'⟩
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ P] [FiniteDimensional ℝ C] in
lemma partial_eq {F : E × P → C} {y : E} {a : P} (h : DifferentiableAt ℝ F (y, a)) (b : P) (c : C)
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
lemma affine_dim {F : E × P → C} {Y : Set E} (hF : ∀ y ∈ Y, ∀ a, ContDiffAt ℝ 1 F (y, a))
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
structure Fam (O : Set E) (Ψ : P → E → ℂ) : Prop where
  isOpen : IsOpen O
  line : ∀ a b (s : ℝ) p, Ψ (a + s • b) p = Ψ a p + s • Ψ b p
  smooth : ∀ p ∈ O, ∀ a, ContDiffAt ℝ 2 (fun x : E × P ↦ Ψ x.2 x.1) (p, a)
  full : ∀ p ∈ O, ∀ (v : ℂ) (L : E →L[ℝ] ℂ), ∃ a, Ψ a p = v ∧ fderiv ℝ (Ψ a) p = L
variable {O : Set E} {Ψ : P → E → ℂ} (H : Fam O Ψ) {z₀ w₀ : E → ℂ}
namespace Fam
include H
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ P] in
lemma at_smooth {p : E} (hp : p ∈ O) (a : P) : ContDiffAt ℝ 2 (Ψ a) p := by
  have s : ContDiffAt ℝ 2 (fun q : E ↦ (q, a)) p := contDiffAt_id.prodMk contDiffAt_const
  exact ContDiffAt.comp (g := fun x : E × P ↦ Ψ x.2 x.1) p (H.smooth p hp a) s
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ P] in
lemma joint (hz : ∀ p ∈ O, ContDiffAt ℝ 2 z₀ p) {p : E} (hp : p ∈ O) (a : P) :
    ContDiffAt ℝ 2 (fun x : E × P ↦ z₀ x.1 + Ψ x.2 x.1) (p, a) :=
  ((hz p hp).comp (p, a) contDiffAt_fst).add (H.smooth p hp a)
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ P] in
lemma sum_smooth (hz : ∀ p ∈ O, ContDiffAt ℝ 2 z₀ p) {p : E} (hp : p ∈ O) (a : P) :
    ContDiffAt ℝ 2 (fun q ↦ z₀ q + Ψ a q) p := (hz p hp).add (H.at_smooth hp a)
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ P] in
lemma slope (hz : ∀ p ∈ O, ContDiffAt ℝ 2 z₀ p) {p : E} (hp : p ∈ O) (a : P) :
    ContDiffAt ℝ 1 (fun x : E × P ↦ fderiv ℝ (fun q ↦ z₀ q + Ψ x.2 q) x.1) (p, a) := by
  refine ContDiffAt.fderiv (f := fun (x : E × P) q ↦ z₀ q + Ψ x.2 q) (g := fun x ↦ x.1) (n := 2)
    ?_ contDiffAt_fst (by norm_num)
  have : ContDiffAt ℝ 2 (fun y : (E × P) × E ↦ (y.2, y.1.2)) ((p, a), p) :=
    contDiffAt_snd.prodMk (contDiffAt_snd.comp _ contDiffAt_fst)
  exact (H.joint hz hp a).comp ((p, a), p) this
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ P] in
lemma slope_line (hz : ∀ p ∈ O, ContDiffAt ℝ 2 z₀ p) {p : E} (hp : p ∈ O) (a b : P) (s : ℝ) :
    fderiv ℝ (fun q ↦ z₀ q + Ψ (a + s • b) q) p =
      fderiv ℝ (fun q ↦ z₀ q + Ψ a q) p + s • fderiv ℝ (Ψ b) p := by
  have e : (fun q ↦ z₀ q + Ψ (a + s • b) q) = (fun q ↦ z₀ q + Ψ a q) + s • Ψ b := by
    funext q
    simp only [H.line, Pi.add_apply, Pi.smul_apply, add_assoc]
  rw [e, fderiv_add ((H.sum_smooth hz hp a).differentiableAt two_ne_zero)
    (((H.at_smooth hp b).differentiableAt two_ne_zero).const_smul s),
    fderiv_const_smul ((H.at_smooth hp b).differentiableAt two_ne_zero)]
end Fam
omit [FiniteDimensional ℝ E] in
lemma killed {L : E →L[ℝ] ℂ} (h : ¬Function.Surjective L) :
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
lemma finrank_dual' : finrank ℝ (E →L[ℝ] ℝ) = finrank ℝ E := by
  rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq,
    Module.finrank_linearMap, finrank_self, mul_one]
namespace Fam
include H
lemma reg (hz : ∀ p ∈ O, ContDiffAt ℝ 2 z₀ p) (hP : 0 < finrank ℝ P) :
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
lemma apart (hz : ∀ p ∈ O, ContDiffAt ℝ 2 z₀ p) (hw : ∀ p ∈ O, ContDiffAt ℝ 2 w₀ p)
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
end Fam
abbrev Pl : Type := ℂ × ℂ
def crd : (Fin 4 → ℝ) ≃L[ℝ] Pl := ContinuousLinearEquiv.ofFinrankEq (by simp)
abbrev Tri := Fin 3 → ℝ
abbrev Pole := Fin 4 × Bool
def sign (i : Pole) : ℝ := if i.2 then 1 else -1
lemma sign_ne (i : Pole) : sign i ≠ 0 := by unfold sign; split <;> norm_num
def face (i : Pole) (u : Tri) := crd (Fin.insertNth i.1 (sign i) u)
def depth (i : Pole) (p : Pl) := crd.symm p i.1 / sign i
def project (i : Pole) (p : Pl) : Tri := fun j ↦ crd.symm p (i.1.succAbove j) / depth i p
lemma face_smooth (i : Pole) : ContDiff ℝ 2 (face i) := by
  refine crd.contDiff.comp (contDiff_pi.2 fun j ↦ ?_)
  induction j using Fin.succAboveCases i.1 with
  | x => simpa using contDiff_const
  | p k => simpa using contDiff_apply ℝ (fun _ => ℝ) k
lemma depth_smooth (i : Pole) : ContDiff ℝ 1 (depth i) :=
  ((contDiff_apply ℝ (fun _ => ℝ) _).comp crd.symm.contDiff).div_const _
lemma project_smooth {i : Pole} {p : Pl} (h : depth i p ≠ 0) : ContDiffAt ℝ 1 (project i) p :=
  contDiffAt_pi.2 fun _ ↦ (((contDiff_apply ℝ (fun _ => ℝ) _).comp crd.symm.contDiff).contDiffAt).div
    (depth_smooth _).contDiffAt h
lemma depth_face (i : Pole) (u : Tri) : depth i (face i u) = 1 := by simp [depth, face, sign_ne]
lemma face_ne (i : Pole) (u : Tri) : face i u ≠ 0 := by
  intro e
  have := depth_face i u
  rw [e] at this
  simp [depth] at this
lemma project_face (i : Pole) (u : Tri) : project i (face i u) = u := by
  funext j; rw [project, depth_face]; simp [face]
lemma depth_scale (i : Pole) (p : Pl) (r : ℝ) : depth i (r • p) = r * depth i p := by
  simp [depth, mul_div_assoc]
lemma project_scale (i : Pole) (p : Pl) {r : ℝ} (hr : r ≠ 0) : project i (r • p) = project i p := by
  funext j; simp [project, depth_scale, mul_div_mul_left _ _ hr]
lemma face_project {i : Pole} {p : Pl} (h : depth i p ≠ 0) : depth i p • face i (project i p) = p := by
  apply crd.symm.injective
  rw [map_smul, face, crd.symm_apply_apply]
  funext j
  induction j using Fin.succAboveCases i.1 with
  | x => simp [depth, sign_ne]
  | p k => simp [project, mul_div_cancel₀ _ h]
lemma ray (p : Pl) (hp : p ≠ 0) : ∃ (i : Pole) (u : Tri) (r : ℝ), 0 < r ∧ p = r • face i u := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 (crd.symm.map_ne_zero_iff.2 hp)
  have d : ∃ i, 0 < depth i p := by
    rcases lt_or_gt_of_ne (show crd.symm p k ≠ 0 from hk) with m | m
    · exact ⟨(k, false), div_pos_of_neg_of_neg m (by simp [sign])⟩
    · exact ⟨(k, true), by simp [depth, sign, m]⟩
  obtain ⟨i, hi⟩ := d
  exact ⟨i, _, _, hi, (face_project hi.ne').symm⟩
omit [FiniteDimensional ℝ P] in
lemma union_bound {S : Pole → Set P} (h : ∀ i, dimH (S i) < finrank ℝ P) :
    dimH (⋃ i, S i) < finrank ℝ P := by
  rw [dimH_iUnion]
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i ↦ dimH (S i))
  exact hi ▸ h i
lemma Fam.simple {O : Set Pl} {Ψ : P → Pl → ℂ} (H : Fam O Ψ) {z₀ w₀ : Pl → ℂ}
    (hz : ∀ p ∈ O, ContDiffAt ℝ 2 z₀ p)
    (hw : ∀ p ∈ O, ContDiffAt ℝ 2 w₀ p) (hP : 0 < finrank ℝ P) :
    dimH {a : P × P | ∃ p ∈ O, z₀ p + Ψ a.1 p = 0 ∧ w₀ p + Ψ a.2 p = 0 ∧ ∃ d ≠ 0,
      fderiv ℝ (fun q ↦ z₀ q + Ψ a.1 q) p d = 0 ∧ fderiv ℝ (fun q ↦ w₀ q + Ψ a.2 q) p d = 0} <
      finrank ℝ (P × P) := by
  let F (k : Pole) : (Pl × Tri) × (P × P) → (ℂ × ℂ) × (ℂ × ℂ) := fun x ↦
    ((z₀ x.1.1 + Ψ x.2.1 x.1.1, w₀ x.1.1 + Ψ x.2.2 x.1.1),
      (fderiv ℝ (fun q ↦ z₀ q + Ψ x.2.1 q) x.1.1 (face k x.1.2),
        fderiv ℝ (fun q ↦ w₀ q + Ψ x.2.2 q) x.1.1 (face k x.1.2)))
  have main (k : Pole) := affine_dim (F := F k) (Y := {y | y.1 ∈ O}) (fun y hy a ↦ ?_)
    (fun y hy c ↦ ?_) ?_ (by rw [finrank_prod]; omega)
  · have all : dimH (⋃ k, {a : P × P | ∃ y ∈ {y : Pl × Tri | y.1 ∈ O}, F k (y, a) = 0}) <
        finrank ℝ (P × P) := by
      exact union_bound main
    refine (dimH_mono ?_).trans_lt all
    rintro a ⟨p, hp, e₁, e₂, d, d0, h₁, h₂⟩
    obtain ⟨k, u, r, hr, rfl⟩ := ray d d0
    rw [map_smul, smul_eq_zero, or_iff_right hr.ne'] at h₁ h₂
    refine Set.mem_iUnion.2 ⟨k, (p, u), hp, Prod.ext (Prod.ext e₁ e₂) (Prod.ext ?_ ?_)⟩
    · exact h₁
    · exact h₂
  · have s₁ : ContDiffAt ℝ 1 (fun x : (Pl × Tri) × (P × P) ↦ (x.1.1, x.2.1)) (y, a) := by
      fun_prop
    have s₂ : ContDiffAt ℝ 1 (fun x : (Pl × Tri) × (P × P) ↦ (x.1.1, x.2.2)) (y, a) := by
      fun_prop
    have s₃ : ContDiffAt ℝ 1 (fun x : (Pl × Tri) × (P × P) ↦ face k x.1.2) (y, a) :=
      (((face_smooth k).of_le one_le_two).comp (contDiff_snd.comp contDiff_fst)).contDiffAt
    refine (ContDiffAt.prodMk ?_ ?_).prodMk (ContDiffAt.prodMk ?_ ?_)
    · exact ((H.joint hz hy a.1).of_le one_le_two).comp (y, a) s₁
    · exact ((H.joint hw hy a.2).of_le one_le_two).comp (y, a) s₂
    · exact ((H.slope hz hy a.1).comp (y, a) s₁).clm_apply s₃
    · exact ((H.slope hw hy a.2).comp (y, a) s₂).clm_apply s₃
  · let f : Pl →L[ℝ] ℝ := (sign k)⁻¹ •
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k.1).comp crd.symm.toContinuousLinearMap
    have f1 : f (face k y.2) = 1 := by simp [f, face, sign_ne]
    obtain ⟨b, h₁, h₂⟩ := H.full y.1 hy c.1.1 (f.smulRight c.2.1)
    obtain ⟨b', h₁', h₂'⟩ := H.full y.1 hy c.1.2 (f.smulRight c.2.2)
    refine ⟨(b, b'), fun a s ↦ Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)⟩
    · change z₀ y.1 + Ψ (a.1 + s • b) y.1 = z₀ y.1 + Ψ a.1 y.1 + s • c.1.1
      rw [H.line, h₁, add_assoc]
    · change w₀ y.1 + Ψ (a.2 + s • b') y.1 = w₀ y.1 + Ψ a.2 y.1 + s • c.1.2
      rw [H.line, h₁', add_assoc]
    · change fderiv ℝ (fun q ↦ z₀ q + Ψ (a.1 + s • b) q) y.1 (face k y.2) =
        fderiv ℝ (fun q ↦ z₀ q + Ψ a.1 q) y.1 (face k y.2) + s • c.2.1
      rw [H.slope_line hz hy, h₂, add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, f1, one_smul]
    · change fderiv ℝ (fun q ↦ w₀ q + Ψ (a.2 + s • b') q) y.1 (face k y.2) =
        fderiv ℝ (fun q ↦ w₀ q + Ψ a.2 q) y.1 (face k y.2) + s • c.2.2
      rw [H.slope_line hw hy, h₂', add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, f1, one_smul]
  · simp [Tri, Pl]
end Chiral.Generic
namespace Chiral.Generic
open ComplexConjugate
abbrev Coeff := ℂ × (Pl →L[ℝ] ℂ)
abbrev Co := Coeff × Coeff
def inv (c : Coeff) (x y : ℂ) := c.1 + c.2 (x ^ 9, x ^ 8 * y)
def jet (c : Co) (p : Pl) : ℂ := p.1 ^ 3 * inv c.1 p.1 p.2 + p.2 ^ 3 * inv c.2 p.2 p.1
def Weight (f : Pl → ℂ) : Prop := ∀ a : ℂ, a ^ 9 = 1 → ∀ p, f (a * p.1, a * p.2) = a ^ 3 * f p
lemma unit_mul {a : ℂ} (h : a ^ 9 = 1) : a * conj a = 1 := by
  have n : ‖a‖ = 1 := by
    have := congrArg norm h
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg a) (by norm_num)).1 this
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, n]
  norm_num
lemma inv_turn {a : ℂ} (h : a ^ 9 = 1) (c : Coeff) (x y : ℂ) :
    inv c (a * x) (a * y) = inv c x y := by
  have e : (a * x) ^ 8 * (a * y) = x ^ 8 * y := by linear_combination x ^ 8 * y * h
  simp [inv, mul_pow _ _ 9, e, h]
lemma jet_weight (c : Co) : Weight (jet c) := by
  intro a h p
  simp only [jet, inv_turn h]
  ring
lemma jet_line (a b : Co) (s : ℝ) (p : Pl) : jet (a + s • b) p = jet a p + s • jet b p := by
  simp [jet, inv, Complex.real_smul]
  ring
lemma jet_smooth : ContDiff ℝ 2 fun x : Pl × Co ↦ jet x.2 x.1 := by
  unfold jet inv
  fun_prop
lemma jet_one {p : Pl} (hp : p.1 ≠ 0) (v : ℂ) (L : Pl →L[ℝ] ℂ) :
    ∃ c : Coeff, p.1 ^ 3 * inv c p.1 p.2 = v ∧
      HasFDerivAt (fun q : Pl ↦ q.1 ^ 3 * inv c q.1 q.2) L p := by
  let R (q : Pl) := (q.1 ^ 9, q.1 ^ 8 * q.2)
  have a : HasFDerivAt (fun q : Pl ↦ q.1) (ContinuousLinearMap.fst ℝ ℂ ℂ) p := hasFDerivAt_fst
  have b : HasFDerivAt (fun q : Pl ↦ q.2) (ContinuousLinearMap.snd ℝ ℂ ℂ) p := hasFDerivAt_snd
  have r : HasFDerivAt R _ p := (a.pow 9).prodMk ((a.pow 8).mul b)
  have ri : Function.Injective (fderiv ℝ R p) := by
    rw [r.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun d h ↦ ?_
    have z : d.1 = 0 := by simpa [hp] using congrArg Prod.fst h
    exact Prod.ext z (by simpa [hp, z] using congrArg Prod.snd h)
  obtain ⟨g, hg⟩ := (fderiv ℝ R p).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 ri)
  let A (q : Pl) := q.1 ^ 3
  let D := (A p)⁻¹ • (L - (v / A p) • fderiv ℝ A p)
  let T := D.comp g.toContinuousLinearMap
  have hT : HasFDerivAt (fun q ↦ T (R q)) D p := by
    refine (T.hasFDerivAt.comp p r.differentiableAt.hasFDerivAt).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun d ↦ congrArg D (LinearMap.congr_fun hg d)
  let c : Coeff := (v / A p - T (R p), T)
  have e : inv c p.1 p.2 = v / A p := sub_add_cancel _ _
  have n : A p ≠ 0 := pow_ne_zero _ hp
  refine ⟨c, e ▸ ?_, ?_⟩
  · exact mul_div_cancel₀ _ n
  have h : HasFDerivAt (fun q : Pl ↦ inv c q.1 q.2) D p := hT.const_add _
  refine ((a.pow 3).differentiableAt.hasFDerivAt.mul h).congr_fderiv ?_
  change A p • D + inv c p.1 p.2 • fderiv ℝ A p = L
  unfold D
  rw [e, smul_smul, mul_inv_cancel₀ n, one_smul, sub_add_cancel]
lemma jet_full {p : Pl} (hp : p ≠ 0) (v : ℂ) (L : Pl →L[ℝ] ℂ) :
    ∃ c : Co, jet c p = v ∧ fderiv ℝ (jet c) p = L := by
  have z (x y : ℂ) : inv 0 x y = 0 := by simp [inv]
  by_cases h : p.1 = 0
  · have h₂ : p.2 ≠ 0 := fun k ↦ hp (Prod.ext h k)
    let S : Pl →L[ℝ] Pl := (ContinuousLinearMap.snd ℝ ℂ ℂ).prod (ContinuousLinearMap.fst ℝ ℂ ℂ)
    obtain ⟨c, h₃, h₄⟩ := jet_one (p := S p) h₂ v (L.comp S)
    refine ⟨(0, c), ?_, ?_⟩
    · simp only [jet, z, mul_zero, zero_add]
      exact h₃
    · have e : jet (0, c) = (fun q : Pl ↦ q.1 ^ 3 * inv c q.1 q.2) ∘ S := by
        funext q
        simp only [jet, z, mul_zero, zero_add]
        rfl
      rw [e]
      exact (h₄.comp p S.hasFDerivAt).fderiv
  · obtain ⟨c, h₃, h₄⟩ := jet_one h v L
    refine ⟨(c, 0), ?_, ?_⟩
    · simp only [jet, z, mul_zero, add_zero]
      exact h₃
    · have e : jet (c, 0) = fun q : Pl ↦ q.1 ^ 3 * inv c q.1 q.2 := by
        funext q
        simp only [jet, z, mul_zero, add_zero]
      rw [e]
      exact h₄.fderiv
lemma jet_fam : Fam ({0}ᶜ : Set Pl) jet where
  isOpen := isOpen_compl_singleton
  line := jet_line
  smooth _ _ _ := jet_smooth.contDiffAt
  full _ hp := jet_full hp
section Change
variable {E E' P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {O : Set E} {Ψ : P → E → ℂ}
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ P] in
lemma Fam.scale (H : Fam O Ψ) {O' : Set E} (hO : IsOpen O') (sub : O' ⊆ O) {χ : E → ℝ}
    (hχ : ∀ p ∈ O', ContDiffAt ℝ 2 χ p) (ne : ∀ p ∈ O', χ p ≠ 0) :
    Fam O' fun a p ↦ (χ p : ℂ) * Ψ a p where
  isOpen := hO
  line a b s p := by
    simp only [H.line, Complex.real_smul]
    ring
  smooth p hp a := by
    have : ContDiffAt ℝ 2 (fun x : E × P ↦ ((χ x.1 : ℝ) : ℂ)) (p, a) :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp (p, a) ((hχ p hp).comp (p, a) contDiffAt_fst)
    exact this.mul (H.smooth p (sub hp) a)
  full p hp v L := by
    have c0 : (χ p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne p hp)
    let D : E →L[ℝ] ℂ := Complex.ofRealCLM.comp (fderiv ℝ χ p)
    have hD : HasFDerivAt (fun q ↦ (χ q : ℂ)) D p :=
      Complex.ofRealCLM.hasFDerivAt.comp p ((hχ p hp).differentiableAt two_ne_zero).hasFDerivAt
    obtain ⟨a, h₁, h₂⟩ := H.full p (sub hp) (v / χ p) ((χ p : ℂ)⁻¹ • (L - (v / χ p) • D))
    refine ⟨a, by rw [h₁, mul_div_cancel₀ _ c0], ?_⟩
    have := hD.mul ((H.at_smooth (sub hp) a).differentiableAt two_ne_zero).hasFDerivAt
    refine (this.congr_fderiv ?_).fderiv
    rw [h₁, h₂, smul_smul, mul_inv_cancel₀ c0, one_smul, sub_add_cancel]
omit [FiniteDimensional ℝ E'] [FiniteDimensional ℝ P] in
lemma Fam.pull (H : Fam O Ψ) {O' : Set E'} (hO : IsOpen O') {j : E' → E}
    (hj : ∀ y ∈ O', ContDiffAt ℝ 2 j y) (maps : ∀ y ∈ O', j y ∈ O)
    (inj : ∀ y ∈ O', Function.Injective (fderiv ℝ j y)) : Fam O' fun a y ↦ Ψ a (j y) where
  isOpen := hO
  line a b s y := H.line a b s (j y)
  smooth y hy a := by
    have : ContDiffAt ℝ 2 (fun x : E' × P ↦ (j x.1, x.2)) (y, a) :=
      ((hj y hy).comp (y, a) contDiffAt_fst).prodMk contDiffAt_snd
    exact ContDiffAt.comp (g := fun x : E × P ↦ Ψ x.2 x.1) (y, a) (H.smooth _ (maps y hy) a) this
  full y hy v L := by
    obtain ⟨g, hg⟩ := (fderiv ℝ j y).toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 (inj y hy))
    obtain ⟨a, h₁, h₂⟩ := H.full (j y) (maps y hy) v (L.comp (LinearMap.toContinuousLinearMap g))
    refine ⟨a, h₁, ?_⟩
    have := ((H.at_smooth (maps y hy) a).differentiableAt two_ne_zero).hasFDerivAt.comp y
      ((hj y hy).differentiableAt two_ne_zero).hasFDerivAt
    refine (this.congr_fderiv ?_).fderiv
    rw [h₂]
    ext x
    exact congrArg L (LinearMap.congr_fun hg x)
end Change
end Chiral.Generic
namespace Chiral.Generic
open ComplexConjugate Module Topology MeasureTheory
def quad (p : Pl) : ℝ := (p.1.re ^ 2 + p.1.im ^ 2) + (p.2.re ^ 2 + p.2.im ^ 2)
def len (p : Pl) : ℝ := √(quad p)
def unit (p : Pl) : Pl := (len p)⁻¹ • p
lemma quad_eq (p : Pl) : quad p = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  rw [quad, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  ring
lemma quad_pos {p : Pl} (hp : p ≠ 0) : 0 < quad p := by
  rw [quad_eq]
  by_cases h : p.1 = 0
  · have : p.2 ≠ 0 := fun k ↦ hp (Prod.ext h k)
    positivity
  · positivity
lemma len_pos {p : Pl} (hp : p ≠ 0) : 0 < len p := Real.sqrt_pos.2 (quad_pos hp)
lemma quad_smul (r : ℝ) (p : Pl) : quad (r • p) = r ^ 2 * quad p := by
  simp [quad]
  ring
lemma len_smul {r : ℝ} (hr : 0 < r) (p : Pl) : len (r • p) = r * len p := by
  rw [len, quad_smul, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le, len]
lemma unit_smul {r : ℝ} (hr : 0 < r) (p : Pl) : unit (r • p) = unit p := by
  rw [unit, unit, len_smul hr, smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ hr.ne', one_mul]
lemma unit_len {p : Pl} (hp : p ≠ 0) : len p • unit p = p := by
  rw [unit, smul_smul, mul_inv_cancel₀ (len_pos hp).ne', one_smul]
lemma unit_ne {p : Pl} (hp : p ≠ 0) : unit p ≠ 0 :=
  smul_ne_zero (inv_ne_zero (len_pos hp).ne') hp
lemma len_unit {p : Pl} (hp : p ≠ 0) : len (unit p) = 1 := by
  rw [unit, len_smul (inv_pos.2 (len_pos hp)), inv_mul_cancel₀ (len_pos hp).ne']
lemma len_turn {a : ℂ} (h : a ^ 9 = 1) (p : Pl) : len (a * p.1, a * p.2) = len p := by
  have n : ‖a‖ = 1 := by
    have := congrArg norm h
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg a) (by norm_num)).1 this
  rw [len, len, quad_eq, quad_eq, norm_mul, norm_mul, n, one_mul, one_mul]
lemma unit_turn {a : ℂ} (h : a ^ 9 = 1) (p : Pl) :
    unit (a * p.1, a * p.2) = (a * (unit p).1, a * (unit p).2) := by
  simp only [unit, len_turn h, Prod.smul_mk, Prod.smul_fst, Prod.smul_snd, Complex.real_smul]
  exact Prod.ext (by ring) (by ring)
lemma quad_smooth : ContDiff ℝ 2 quad := by
  have r : ContDiff ℝ 2 Complex.re := Complex.reCLM.contDiff
  have i : ContDiff ℝ 2 Complex.im := Complex.imCLM.contDiff
  unfold quad
  fun_prop
lemma len_smooth {p : Pl} (hp : p ≠ 0) : ContDiffAt ℝ 2 len p :=
  quad_smooth.contDiffAt.sqrt (quad_pos hp).ne'
lemma unit_smooth {p : Pl} (hp : p ≠ 0) : ContDiffAt ℝ 2 unit p :=
  ((len_smooth hp).inv (len_pos hp).ne').smul contDiffAt_id
def Hom (f : Pl → ℂ) : Prop := ∀ r : ℝ, 0 < r → ∀ p, f (r • p) = f p
lemma hom_unit (f : Pl → ℂ) : Hom (f ∘ unit) := fun _ hr p ↦ congrArg f (unit_smul hr p)
lemma weight_unit {f : Pl → ℂ} (h : Weight f) : Weight (f ∘ unit) := fun a ha p ↦ by
  change f (unit _) = _
  rw [unit_turn ha]
  exact h a ha (unit p)
section Average
local instance : Fintype (rootsOfUnity 9 ℂ) := Fintype.ofFinite _
def average (f : Pl → ℂ) (p : Pl) : ℂ :=
  (∑ u : rootsOfUnity 9 ℂ, ((u : ℂˣ) : ℂ) ^ 6 * f (((u : ℂˣ) : ℂ) * p.1, ((u : ℂˣ) : ℂ) * p.2)) / 9
lemma average_weight (f : Pl → ℂ) : Weight (average f) := by
  intro a ha p
  have a0 : a ≠ 0 := by
    rintro rfl
    norm_num at ha
  let v : rootsOfUnity 9 ℂ := ⟨Units.mk0 a a0, by
    rw [mem_rootsOfUnity]
    exact Units.ext (by simpa using ha)⟩
  have hv : ((v : ℂˣ) : ℂ) = a := rfl
  rw [average, average, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight v) _ _ fun u ↦ ?_
  have e : (((Equiv.mulRight v u : rootsOfUnity 9 ℂ) : ℂˣ) : ℂ) = (u : ℂˣ) * a := by
    change (((u * v : rootsOfUnity 9 ℂ) : ℂˣ) : ℂ) = _
    rw [Subgroup.coe_mul, Units.val_mul, hv]
  rw [e, mul_assoc, mul_assoc]
  linear_combination -(((u : ℂˣ) : ℂ) ^ 6 * f ((u : ℂˣ) * (a * p.1), (u : ℂˣ) * (a * p.2))) * ha
lemma average_smooth {f : Pl → ℂ} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 2 (average f) := by
  unfold average
  refine ContDiff.div_const (ContDiff.sum fun u _ ↦ contDiff_const.mul (hf.comp ?_)) 9
  exact (contDiff_const.mul contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)
lemma average_near {f g : Pl → ℂ} {ε : ℝ} (h : ∀ p, ‖f p - g p‖ < ε) {p : Pl}
    (hg : ∀ a : ℂ, a ^ 9 = 1 → g (a * p.1, a * p.2) = a ^ 3 * g p) : ‖average f p - g p‖ < ε := by
  have card : Fintype.card (rootsOfUnity 9 ℂ) = 9 := by
    rw [← Nat.card_eq_fintype_card]
    exact Complex.card_rootsOfUnity 9
  have e : average f p - g p = (∑ u : rootsOfUnity 9 ℂ, ((u : ℂˣ) : ℂ) ^ 6 *
      (f (((u : ℂˣ) : ℂ) * p.1, ((u : ℂˣ) : ℂ) * p.2) -
        g (((u : ℂˣ) : ℂ) * p.1, ((u : ℂˣ) : ℂ) * p.2))) / 9 := by
    have k : ∑ u : rootsOfUnity 9 ℂ, ((u : ℂˣ) : ℂ) ^ 6 *
        g (((u : ℂˣ) : ℂ) * p.1, ((u : ℂˣ) : ℂ) * p.2) = 9 * g p := by
      rw [Finset.sum_congr rfl fun (u : rootsOfUnity 9 ℂ) _ ↦ show ((u : ℂˣ) : ℂ) ^ 6 *
        g (((u : ℂˣ) : ℂ) * p.1, ((u : ℂˣ) : ℂ) * p.2) = g p by
          rw [hg _ (LensBranch.root_pow u)]
          linear_combination g p * LensBranch.root_pow u]
      rw [Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul]
      norm_num
    simp only [mul_sub, Finset.sum_sub_distrib, k, average]
    ring
  rw [e, norm_div, Complex.norm_ofNat, div_lt_iff₀ (by norm_num)]
  have lt : ∑ u : rootsOfUnity 9 ℂ, ‖((u : ℂˣ) : ℂ) ^ 6 *
      (f (((u : ℂˣ) : ℂ) * p.1, ((u : ℂˣ) : ℂ) * p.2) -
        g (((u : ℂˣ) : ℂ) * p.1, ((u : ℂˣ) : ℂ) * p.2))‖ < ∑ _u : rootsOfUnity 9 ℂ, ε := by
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun u _ ↦ ?_
    have n : ‖((u : ℂˣ) : ℂ)‖ = 1 := by
      have := congrArg norm (LensBranch.root_pow u)
      rw [norm_pow, norm_one] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 this
    rw [norm_mul, norm_pow, n, one_pow, one_mul]
    exact h _
  rw [Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul] at lt
  refine (norm_sum_le _ _).trans_lt (lt.trans_eq ?_)
  push_cast
  ring
end Average
lemma smoothing {g : Pl → ℂ} (hg : Continuous g)
    (wt : ∀ a : ℂ, a ^ 9 = 1 → ∀ p, len p = 1 → g (a * p.1, a * p.2) = a ^ 3 * g p) {ε : ℝ}
    (hε : 0 < ε) : ∃ f : Pl → ℂ, (∀ p ≠ 0, ContDiffAt ℝ 2 f p) ∧ Weight f ∧ Hom f ∧
      ∀ p ≠ 0, ‖f p - g (unit p)‖ < ε := by
  obtain ⟨G, sm, near, -⟩ := hg.exists_contDiff_approx (n := 2) (ε := fun _ ↦ ε) continuous_const
    fun _ ↦ hε
  refine ⟨average G ∘ unit, fun p hp ↦ ?_, weight_unit (average_weight G), hom_unit _,
    fun p hp ↦ ?_⟩
  · exact (average_smooth sm).contDiffAt.comp p (unit_smooth hp)
  · refine average_near (fun q ↦ ?_) fun a ha ↦ wt a ha _ (len_unit hp)
    rw [← dist_eq_norm]
    exact near q
end Chiral.Generic
namespace Chiral.CapForm
open ComplexConjugate
abbrev Pl : Type := ℂ × ℂ
def low (ω : ℂ) (p : Pl) : ℂ := p.1 + ω ^ 2 * conj p.2 + ω / 2 * (conj p.1 * p.2)
def dlow (ω : ℂ) (p : Pl) : Pl →L[ℝ] ℂ :=
  ContinuousLinearMap.fst ℝ ℂ ℂ +
    ω ^ 2 • (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) +
    (ω / 2) • (conj p.1 • ContinuousLinearMap.snd ℝ ℂ ℂ +
      p.2 • (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)))
lemma dlow_apply (ω : ℂ) (p d : Pl) :
    dlow ω p d = d.1 + ω ^ 2 * conj d.2 + ω / 2 * (conj p.1 * d.2 + p.2 * conj d.1) := by
  simp [dlow]
  ring
lemma low_deriv (ω : ℂ) (p : Pl) : HasFDerivAt (low ω) (dlow ω p) p := by
  have a : HasFDerivAt (fun q : Pl ↦ q.1) (ContinuousLinearMap.fst ℝ ℂ ℂ) p := hasFDerivAt_fst
  have b : HasFDerivAt (fun q : Pl ↦ q.2) (ContinuousLinearMap.snd ℝ ℂ ℂ) p := hasFDerivAt_snd
  have a' := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp p a
  have b' := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp p b
  exact (a.add (b'.const_mul (ω ^ 2))).add ((a'.mul b).const_mul (ω / 2))
lemma low_smooth (ω : ℂ) : ContDiff ℝ ⊤ (low ω) := by
  have c : ContDiff ℝ ⊤ (conj : ℂ → ℂ) := Complex.conjCLE.contDiff
  unfold low
  fun_prop
variable {ω : ℂ}
lemma sum_root (h : IsPrimitiveRoot ω 3) : ω ^ 2 + ω + 1 = 0 := by
  have := h.geom_sum_eq_zero (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one] at this
  linear_combination this
lemma conj_root (h : IsPrimitiveRoot ω 3) : conj ω = ω ^ 2 := by
  have n : ‖ω‖ = 1 := h.norm'_eq_one (by norm_num)
  have e : conj ω * ω = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, n]
    norm_num
  have c : ω ^ 3 = 1 := h.pow_eq_one
  linear_combination ω ^ 2 * e - conj ω * c
lemma twin (h : IsPrimitiveRoot ω 3) {x y z : ℂ}
    (a : x + ω ^ 2 * conj y + ω / 2 * z = 0)
    (b : x + (ω ^ 2) ^ 2 * conj y + ω ^ 2 / 2 * z = 0) :
    y = conj x ∧ z = 2 * x := by
  have c : ω ^ 3 = 1 := h.pow_eq_one
  have nz : ω - ω ^ 2 ≠ 0 := fun e ↦ by
    have : ω * (1 - ω) = 0 := by linear_combination e
    exact h.ne_one (by norm_num) (sub_eq_zero.1
      ((mul_eq_zero.1 this).resolve_left (h.ne_zero (by norm_num)))).symm
  have k : conj y = z / 2 := by
    apply mul_left_cancel₀ nz
    linear_combination b - a - ω * conj y * c
  have m : x = conj y := by linear_combination a + ω * k - conj y * sum_root h
  exact ⟨by rw [m, Complex.conj_conj], by linear_combination -2 * k - 2 * m⟩
lemma twin_iff (h : IsPrimitiveRoot ω 3) {p : Pl} (a : low ω p = 0) (b : low (ω ^ 2) p = 0) :
    p.2 = conj p.1 ∧ conj p.1 ^ 2 = 2 * p.1 := by
  obtain ⟨e, k⟩ := twin h a b
  exact ⟨e, by rw [← k, e, sq]⟩
lemma twin_inj (h : IsPrimitiveRoot ω 3) {p : Pl} (hp : p ≠ 0) (a : low ω p = 0)
    (b : low (ω ^ 2) p = 0) {d : Pl} (k : dlow ω p d = 0) (l : dlow (ω ^ 2) p d = 0) : d = 0 := by
  obtain ⟨e, f⟩ := twin_iff h a b
  rw [dlow_apply] at k l
  obtain ⟨e₃, g⟩ := twin h k l
  rw [e, e₃] at g
  have e₄ : d.1 = conj p.1 * conj d.1 := by linear_combination -g / 2
  have p1 : p.1 ≠ 0 := fun z ↦ hp (Prod.ext z (by rw [e, z]; exact map_zero _))
  have n : ‖p.1‖ = 2 := by
    have := congrArg norm f
    rw [norm_pow, Complex.norm_conj, norm_mul, Complex.norm_ofNat, sq] at this
    exact mul_right_cancel₀ (norm_ne_zero_iff.2 p1) this
  have z : d.1 = 0 := by
    have := congrArg norm e₄
    rw [norm_mul, Complex.norm_conj, Complex.norm_conj, n] at this
    exact norm_eq_zero.1 (by linarith)
  exact Prod.ext z (by rw [e₃, z]; exact map_zero _)
lemma low_onto (h : IsPrimitiveRoot ω 3) {p : Pl} (a : low ω p = 0) (b : low (ω ^ 2) p ≠ 0) :
    Function.Surjective (dlow ω p) := by
  let A := p.1 + ω ^ 2 * conj p.2
  have hw := h.ne_zero (by norm_num)
  have ha : ω / 2 * (conj p.1 * p.2) = -A := eq_neg_of_add_eq_zero_right a
  have hn : A ≠ 0 := fun e ↦ by
    rw [e, neg_zero] at ha
    simp [hw] at ha
    apply b
    unfold A at e
    rcases ha with r | r
    · simp [r, hw] at e
      simp [low, r, e]
    · simp [r] at e
      simp [low, r, e]
  intro c
  let u := c / A
  let v := -(u + 2 * conj u) / 3
  have hv : v - 2 * conj v = u := by simp [v, map_ofNat]; ring
  refine ⟨(p.1 * v, p.2 * conj v), ?_⟩
  rw [dlow_apply]
  simp only [map_mul, Complex.conj_conj]
  calc
    _ = A * v + 2 * (ω / 2 * (conj p.1 * p.2)) * conj v := by unfold A; ring
    _ = A * (v - 2 * conj v) := by rw [ha]; ring
    _ = c := by rw [hv, mul_div_cancel₀ _ hn]
end Chiral.CapForm
namespace Chiral.Generic
open ComplexConjugate Module Topology MeasureTheory
lemma face_inj (i : Pole) (u : Tri) : Function.Injective (fderiv ℝ (unit ∘ face i) u) := by
  have d := ((unit_smooth (face_ne i u)).comp u (face_smooth i).contDiffAt).differentiableAt two_ne_zero
  have n : depth i (unit (face i u)) ≠ 0 := by
    rw [unit, depth_scale, depth_face, mul_one]
    exact inv_ne_zero (len_pos (face_ne _ _)).ne'
  have a := ((project_smooth n).differentiableAt one_ne_zero).hasFDerivAt.comp u d.hasFDerivAt
  have r : project i ∘ (unit ∘ face i) = id := by
    funext t
    change project i ((len (face i t))⁻¹ • face i t) = _
    rw [project_scale _ _ (inv_ne_zero (len_pos (face_ne _ _)).ne'), project_face]; rfl
  rw [r] at a
  have key (x : Tri) : fderiv ℝ (project i) (unit (face i u)) (fderiv ℝ (unit ∘ face i) u x) = x :=
    DFunLike.congr_fun (a.unique (hasFDerivAt_id _)) x
  exact Function.LeftInverse.injective key
def Regular (f : Pl → ℂ) : Prop :=
  ∀ i u, f (face i u) = 0 → Function.Surjective (fderiv ℝ (f ∘ face i) u)
lemma Regular.onto {f : Pl → ℂ} (reg : Regular f) (hf : Hom f) (sm : ∀ p ≠ 0, ContDiffAt ℝ 2 f p)
    (p : Pl) (hp : p ≠ 0) (h : f p = 0) : Function.Surjective (fderiv ℝ f p) := by
  obtain ⟨i, u, r, hr, rfl⟩ := ray p hp
  rw [hf r hr] at h
  have d := ((sm _ hp).differentiableAt two_ne_zero).hasFDerivAt.comp u
    (((face_smooth i).differentiable two_ne_zero u).const_smul r).hasFDerivAt
  have e : f ∘ (r • face i) = f ∘ face i := funext fun t ↦ hf r hr _
  rw [e] at d
  have on := reg i u h
  rw [d.fderiv] at on
  exact Function.Surjective.of_comp on
lemma jet_bound (c : Co) (p : Pl) (h₁ : ‖p.1‖ ≤ 1) (h₂ : ‖p.2‖ ≤ 1) : ‖jet c p‖ ≤ 10 * ‖c‖ := by
  have B (a : Coeff) (x y : ℂ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x ^ 3 * inv a x y‖ ≤ ‖a‖ + ‖a‖ := by
    rw [norm_mul, norm_pow]
    refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)).trans ?_
    refine (norm_add_le _ _).trans (add_le_add (norm_fst_le _) ?_)
    refine (a.2.le_opNorm _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans (norm_snd_le _))
    rw [Prod.norm_def, max_le_iff, norm_pow, norm_mul, norm_pow]
    exact ⟨pow_le_one₀ (norm_nonneg _) hx, (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) hx)).trans hy⟩
  refine (norm_add_le _ _).trans ((add_le_add (B c.1 _ _ h₁ h₂) (B c.2 _ _ h₂ h₁)).trans ?_)
  linarith [norm_fst_le c, norm_snd_le c, norm_nonneg c]
lemma Fam.idle {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {O : Set E} {Ψ : P → E → ℂ}
    (H : Fam O Ψ) : Fam O fun a : P × P ↦ Ψ a.1 where
  isOpen := H.isOpen
  line a b s p := H.line a.1 b.1 s p
  smooth p hp a := by
    have : ContDiffAt ℝ 2 (fun x : E × (P × P) ↦ (x.1, x.2.1)) (p, a) := by fun_prop
    exact ContDiffAt.comp (g := fun x : E × P ↦ Ψ x.2 x.1) (p, a) (H.smooth p hp a.1) this
  full p hp v L := by
    obtain ⟨a, h₁, h₂⟩ := H.full p hp v L
    exact ⟨(a, 0), h₁, h₂⟩
lemma unit_le {p : Pl} (hp : p ≠ 0) : ‖(unit p).1‖ ≤ 1 ∧ ‖(unit p).2‖ ≤ 1 := by
  have h := len_unit hp
  have e : quad (unit p) = 1 := by
    have := Real.sq_sqrt (quad_pos (unit_ne hp)).le
    rw [← this, show √(quad (unit p)) = 1 from h, one_pow]
  rw [quad_eq] at e
  constructor <;> nlinarith [sq_nonneg ‖(unit p).1‖, sq_nonneg ‖(unit p).2‖,
    norm_nonneg (unit p).1, norm_nonneg (unit p).2]
lemma pos_co : 0 < finrank ℝ Co := finrank_pos
lemma good_pair {g : Pl → ℂ} (hg : Continuous g)
    (wt : ∀ a : ℂ, a ^ 9 = 1 → ∀ p, len p = 1 → g (a * p.1, a * p.2) = a ^ 3 * g p) {ε : ℝ}
    (hε : 0 < ε) : ∃ f k : Pl → ℂ, (∀ p ≠ 0, ContDiffAt ℝ 2 f p) ∧ (∀ p ≠ 0, ContDiffAt ℝ 2 k p) ∧
      Weight f ∧ Weight k ∧ Hom f ∧ Hom k ∧ (∀ p ≠ 0, ‖f p - g (unit p)‖ < ε) ∧
      Regular f ∧
      ∀ p ≠ 0, f p ≠ 0 ∨ k p ≠ 0 := by
  obtain ⟨f₀, sm, w₀, h₀, near⟩ := smoothing hg wt (half_pos hε)
  let Ψ (i : Pole) : Co → Tri → ℂ := fun c u ↦ jet c (unit (face i u))
  have H (i) : Fam Set.univ (Ψ i) :=
    jet_fam.pull isOpen_univ (j := unit ∘ face i)
      (fun u _ ↦ (unit_smooth (face_ne i u)).comp u (face_smooth i).contDiffAt)
      (fun u _ ↦ unit_ne (face_ne i u)) fun u _ ↦ face_inj i u
  let z (i : Pole) : Tri → ℂ := f₀ ∘ face i
  have hz (i) : ∀ u ∈ Set.univ, ContDiffAt ℝ 2 (z i) u := fun u _ ↦
    (sm _ (face_ne i u)).comp u (face_smooth i).contDiffAt
  let S₁ (i : Pole) : Set (Co × Co) := {a | ∃ p ∈ Set.univ, z i p + Ψ i a.1 p = 0 ∧
    ¬Function.Surjective (fderiv ℝ (fun q ↦ z i q + Ψ i a.1 q) p)}
  let S₂ (i : Pole) : Set (Co × Co) := {a | ∃ p ∈ Set.univ, z i p + Ψ i a.1 p = 0 ∧
    (0 : ℂ) + Ψ i a.2 p = 0}
  have pos : 0 < finrank ℝ (Co × Co) := by
    rw [finrank_prod]
    have := pos_co
    omega
  have d₁ (i) : dimH (S₁ i) < finrank ℝ (Co × Co) := (H i).idle.reg (hz i) pos
  have d₂ (i) : dimH (S₂ i) < finrank ℝ (Co × Co) :=
    (H i).apart (w₀ := fun _ ↦ 0) (hz i) (fun _ _ ↦ contDiffAt_const) (by simp) pos_co
  have all : dimH (⋃ i, S₁ i ∪ S₂ i) < finrank ℝ (Co × Co) := by
    refine union_bound fun i ↦ ?_
    rw [dimH_union]
    exact max_lt (d₁ i) (d₂ i)
  obtain ⟨⟨c, d⟩, hc, good⟩ := good_dense all (Metric.isOpen_ball (x := 0) (ε := ε / 20))
    ⟨0, Metric.mem_ball_self (by positivity)⟩
  have good (i) : (c, d) ∉ S₁ i ∧ (c, d) ∉ S₂ i := by
    constructor <;> exact fun h ↦ good (Set.mem_iUnion.2 ⟨i, by simp [h]⟩)
  have cs : ‖c‖ < ε / 20 := (norm_fst_le (c, d)).trans_lt (mem_ball_zero_iff.1 hc)
  have js (c : Co) {p : Pl} (hp : p ≠ 0) : ContDiffAt ℝ 2 (jet c ∘ unit) p :=
    (jet_fam.at_smooth (unit_ne hp) c).comp p (unit_smooth hp)
  let f : Pl → ℂ := fun p ↦ f₀ p + jet c (unit p)
  let k : Pl → ℂ := fun p ↦ jet d (unit p)
  have fs (p : Pl) (hp : p ≠ 0) : ContDiffAt ℝ 2 f p := (sm p hp).add (js c hp)
  have fh : Hom f := fun r hr p ↦ by
    change f₀ _ + _ = f₀ p + _
    rw [h₀ r hr, unit_smul hr]
  have kh : Hom k := fun r hr p ↦ by
    change jet d _ = jet d _
    rw [unit_smul hr]
  refine ⟨f, k, fs, fun p hp ↦ js d hp, fun a ha p ↦ ?_, weight_unit (jet_weight d), fh, kh,
    fun p hp ↦ ?_, fun i u e ↦ ?_, fun p hp ↦ ?_⟩
  · change f₀ _ + _ = _ * (f₀ p + _)
    rw [w₀ a ha, mul_add]
    congr 1
    exact weight_unit (jet_weight c) a ha p
  · have a := near p hp
    obtain ⟨u₁, u₂⟩ := unit_le hp
    have b := jet_bound c (unit p) u₁ u₂
    have : f p - g (unit p) = (f₀ p - g (unit p)) + jet c (unit p) := by
      simp only [f]
      ring
    rw [this]
    refine (norm_add_le _ _).trans_lt ?_
    linarith
  · exact by_contradiction fun h ↦ (good i).1 ⟨u, trivial, e, h⟩
  · by_contra con
    push Not at con
    obtain ⟨e₁, e₂⟩ := con
    obtain ⟨i, u, r, hr, rfl⟩ := ray p hp
    rw [fh r hr] at e₁
    rw [kh r hr] at e₂
    exact (good i).2 ⟨u, trivial, e₁, (zero_add _).trans e₂⟩
end Chiral.Generic
namespace Chiral.Generic
open ComplexConjugate Module Topology MeasureTheory CapForm
def cub (p : Pl) : Pl := (p.1 ^ 3, conj p.2 ^ 3)
def dcub (p : Pl) : Pl →L[ℝ] Pl :=
  ((3 * p.1 ^ 2) • ContinuousLinearMap.fst ℝ ℂ ℂ).prod
    ((3 * conj p.2 ^ 2) • Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))
lemma dcub_apply (p d : Pl) : dcub p d = (3 * p.1 ^ 2 * d.1, 3 * conj p.2 ^ 2 * conj d.2) := by
  simp [dcub]
lemma cub_deriv (p : Pl) : HasFDerivAt cub (dcub p) p := by
  have a : HasFDerivAt (fun q : Pl ↦ q.1) (ContinuousLinearMap.fst ℝ ℂ ℂ) p := hasFDerivAt_fst
  have b : HasFDerivAt (fun q : Pl ↦ q.2) (ContinuousLinearMap.snd ℝ ℂ ℂ) p := hasFDerivAt_snd
  have b' := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp p b
  refine ((a.pow 3).prodMk (b'.pow 3)).congr_fderiv (ContinuousLinearMap.ext fun d ↦ ?_)
  rw [dcub_apply]
  simp
lemma cub_smooth : ContDiff ℝ 2 cub := by
  have c : ContDiff ℝ 2 (conj : ℂ → ℂ) := Complex.conjCLE.contDiff
  unfold cub
  fun_prop
def cap (ω : ℂ) (p : Pl) : ℂ := low ω (cub p)
lemma cap_smooth (ω : ℂ) : ContDiff ℝ 2 (cap ω) := ((low_smooth ω).of_le le_top).comp cub_smooth
lemma cap_deriv (ω : ℂ) (p : Pl) : HasFDerivAt (cap ω) ((dlow ω (cub p)).comp (dcub p)) p :=
  (low_deriv ω (cub p)).comp p (cub_deriv p)
lemma cap_weight (ω : ℂ) : Weight (cap ω) := by
  intro a h p
  have u := unit_mul h
  simp only [cap, low, cub, map_pow, map_mul, Complex.conj_conj]
  have e : conj a ^ 6 = a ^ 3 := by
    have : a ^ 6 * conj a ^ 6 = 1 := by rw [← mul_pow, u, one_pow]
    linear_combination a ^ 3 * this - conj a ^ 6 * h
  linear_combination ω / 2 * (conj p.1 ^ 3 * conj p.2 ^ 3) * e
variable {ω : ℂ}
lemma cap_zero (hω : ω ≠ 0) {p : Pl} (hp : p ≠ 0) (h : cap ω p = 0) : p.1 ≠ 0 ∧ p.2 ≠ 0 := by
  simp only [cap, low, cub, map_pow, Complex.conj_conj] at h
  constructor
  · intro z
    rw [z] at h
    simp only [map_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, mul_zero,
      add_zero, zero_add, mul_eq_zero, pow_eq_zero_iff, hω, false_or] at h
    exact hp (Prod.ext z h)
  · intro z
    rw [z] at h
    simp only [map_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero, pow_eq_zero_iff] at h
    exact hp (Prod.ext h z)
lemma cub_ne {p : Pl} (h : p.1 ≠ 0) : cub p ≠ 0 := fun e ↦
  pow_ne_zero 3 h (congrArg Prod.fst e)
lemma dcub_onto {p : Pl} (h₁ : p.1 ≠ 0) (h₂ : p.2 ≠ 0) (c : Pl) : ∃ d, dcub p d = c := by
  have a : (3 * p.1 ^ 2 : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 h₁)
  have b : (3 * conj p.2 ^ 2 : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 ((map_ne_zero _).2 h₂))
  refine ⟨(c.1 / (3 * p.1 ^ 2), conj (c.2 / (3 * conj p.2 ^ 2))), ?_⟩
  rw [dcub_apply]
  exact Prod.ext (mul_div_cancel₀ _ a) (by
    change 3 * conj p.2 ^ 2 * conj (conj _) = c.2
    rw [Complex.conj_conj, mul_div_cancel₀ _ b])
lemma dcub_inj {p : Pl} (h₁ : p.1 ≠ 0) (h₂ : p.2 ≠ 0) {d : Pl} (h : dcub p d = 0) : d = 0 := by
  rw [dcub_apply] at h
  have a := congrArg Prod.fst h
  have b := congrArg Prod.snd h
  simp only [Prod.fst_zero, Prod.snd_zero, mul_eq_zero, pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, map_eq_zero, h₁, h₂, or_false, false_or] at a b
  exact Prod.ext a b
lemma cap_onto (h : IsPrimitiveRoot ω 3) {p : Pl} (hp : p ≠ 0) (a : cap ω p = 0)
    (b : cap (ω ^ 2) p ≠ 0) : Function.Surjective (fderiv ℝ (cap ω) p) := by
  obtain ⟨h₁, h₂⟩ := cap_zero (h.ne_zero (by norm_num)) hp a
  intro c
  obtain ⟨d, hd⟩ := low_onto h a b c
  obtain ⟨e, he⟩ := dcub_onto h₁ h₂ d
  exact ⟨e, by rw [(cap_deriv ω p).fderiv, ContinuousLinearMap.comp_apply, he, hd]⟩
lemma cap_inj (h : IsPrimitiveRoot ω 3) {p : Pl} (hp : p ≠ 0) (a : cap ω p = 0)
    (b : cap (ω ^ 2) p = 0) {d : Pl} (k : fderiv ℝ (cap ω) p d = 0)
    (l : fderiv ℝ (cap (ω ^ 2)) p d = 0) : d = 0 := by
  obtain ⟨h₁, h₂⟩ := cap_zero (h.ne_zero (by norm_num)) hp a
  rw [(cap_deriv _ p).fderiv, ContinuousLinearMap.comp_apply] at k l
  exact dcub_inj h₁ h₂ (twin_inj h (cub_ne h₁) a b k l)
def clock (p : Pl) : ℝ := (p.1.re ^ 2 + p.1.im ^ 2) ^ 3 + (p.2.re ^ 2 + p.2.im ^ 2) ^ 3
lemma clock_eq (p : Pl) : clock p = ‖p.1‖ ^ 6 + ‖p.2‖ ^ 6 := by
  have n (x : ℂ) : x.re ^ 2 + x.im ^ 2 = ‖x‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [clock, n, n]
  ring
lemma clock_smooth : ContDiff ℝ 2 clock := by
  have r : ContDiff ℝ 2 Complex.re := Complex.reCLM.contDiff
  have i : ContDiff ℝ 2 Complex.im := Complex.imCLM.contDiff
  unfold clock
  fun_prop
lemma clock_turn {a : ℂ} (h : a ^ 9 = 1) (p : Pl) : clock (a * p.1, a * p.2) = clock p := by
  have n : ‖a‖ = 1 := by
    have := congrArg norm h
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg a) (by norm_num)).1 this
  rw [clock_eq, clock_eq, norm_mul, norm_mul, n, one_mul, one_mul]
lemma clock_ne {p : Pl} (h : 0 < clock p) : p ≠ 0 := by
  rintro rfl
  simp [clock] at h
def tide (p : Pl) : ℝ := Real.smoothTransition (32 * clock p - 1)
lemma tide_smooth : ContDiff ℝ 2 tide :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul clock_smooth).sub contDiff_const)
lemma tide_nonneg (p : Pl) : 0 ≤ tide p := Real.smoothTransition.nonneg _
lemma tide_le (p : Pl) : tide p ≤ 1 := Real.smoothTransition.le_one _
lemma tide_low {p : Pl} (h : clock p ≤ 1 / 32) : tide p = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
lemma tide_high {p : Pl} (h : 1 / 16 ≤ clock p) : tide p = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
lemma tide_turn {a : ℂ} (h : a ^ 9 = 1) (p : Pl) : tide (a * p.1, a * p.2) = tide p := by
  rw [tide, tide, clock_turn h]
lemma flat {s : Pl → ℝ} {p : Pl} (nn : ∀ q, 0 ≤ s q) (z : s p = 0) (d : DifferentiableAt ℝ s p)
    {u : Pl → ℂ} (hu : DifferentiableAt ℝ u p) :
    HasFDerivAt (fun q ↦ (s q : ℂ) * u q) (0 : Pl →L[ℝ] ℂ) p := by
  have m : fderiv ℝ s p = 0 := IsLocalMin.fderiv_eq_zero
    (Filter.Eventually.of_forall fun q ↦ by rw [z]; exact nn q)
  have a : HasFDerivAt (fun q ↦ (s q : ℂ)) (0 : Pl →L[ℝ] ℂ) p := by
    have := Complex.ofRealCLM.hasFDerivAt.comp p d.hasFDerivAt
    rw [m, ContinuousLinearMap.comp_zero] at this
    exact this
  refine (a.mul hu.hasFDerivAt).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun d ↦ ?_
  change ((s p : ℝ) : ℂ) * fderiv ℝ u p d + u p * (0 : ℂ) = 0
  rw [z, Complex.ofReal_zero, zero_mul, mul_zero, add_zero]
def join (f l j : Pl → ℂ) (p : Pl) : ℂ :=
  (f p + (tide p : ℂ) * (l p - f p)) + ((tide p * (1 - tide p) : ℝ) : ℂ) * j p
section Join
variable {f l j : Pl → ℂ}
lemma join_low {p : Pl} (h : clock p ≤ 1 / 32) : join f l j p = f p := by
  simp [join, tide_low h]
lemma join_high {p : Pl} (h : 1 / 16 ≤ clock p) : join f l j p = l p := by
  simp [join, tide_high h]
lemma bump_nonneg (p : Pl) : 0 ≤ tide p * (1 - tide p) :=
  mul_nonneg (tide_nonneg p) (sub_nonneg.2 (tide_le p))
lemma bump_smooth : ContDiff ℝ 2 fun p ↦ tide p * (1 - tide p) :=
  tide_smooth.mul (contDiff_const.sub tide_smooth)
variable {p : Pl} (hf : ContDiffAt ℝ 2 f p) (hl : ContDiffAt ℝ 2 l p) (hj : ContDiffAt ℝ 2 j p)
include hf hl hj
lemma join_smooth : ContDiffAt ℝ 2 (join f l j) p := by
  have c {s : Pl → ℝ} (hs : ContDiff ℝ 2 s) : ContDiffAt ℝ 2 (fun q ↦ (s q : ℂ)) p :=
    (Complex.ofRealCLM.contDiff.comp hs).contDiffAt
  exact (hf.add ((c tide_smooth).mul (hl.sub hf))).add ((c bump_smooth).mul hj)
lemma join_deriv_low (h : clock p ≤ 1 / 32) : fderiv ℝ (join f l j) p = fderiv ℝ f p := by
  have df := hf.differentiableAt two_ne_zero
  have a := flat tide_nonneg (tide_low h) (tide_smooth.differentiable two_ne_zero p)
    ((hl.differentiableAt two_ne_zero).sub df)
  have b := flat bump_nonneg (by rw [tide_low h, zero_mul]) (bump_smooth.differentiable two_ne_zero p)
    (hj.differentiableAt two_ne_zero)
  have := (df.hasFDerivAt.add a).add b
  rw [add_zero, add_zero] at this
  exact this.fderiv
lemma join_deriv_high (h : 1 / 16 ≤ clock p) : fderiv ℝ (join f l j) p = fderiv ℝ l p := by
  have dl := hl.differentiableAt two_ne_zero
  have a := flat (s := fun q ↦ 1 - tide q) (fun q ↦ sub_nonneg.2 (tide_le q))
    (sub_eq_zero.2 (tide_high h).symm)
    ((contDiff_const.sub tide_smooth).differentiable two_ne_zero p)
    ((hf.differentiableAt two_ne_zero).sub dl)
  have b := flat bump_nonneg (by rw [tide_high h, sub_self, mul_zero])
    (bump_smooth.differentiable two_ne_zero p) (hj.differentiableAt two_ne_zero)
  have := (dl.hasFDerivAt.add a).add b
  rw [add_zero, add_zero] at this
  refine (this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ ?_)).fderiv
  simp only [join, Pi.add_apply]
  push_cast
  simp only [Pi.sub_apply]
  ring
end Join
lemma join_weight {f l j : Pl → ℂ} (hf : Weight f) (hl : Weight l) (hj : Weight j) :
    Weight (join f l j) := fun a ha p ↦ by
  simp only [join, tide_turn ha, hf a ha, hl a ha, hj a ha]
  ring
structure Neck (ω : ℂ) (g : Pl → ℂ) (ε : ℝ) (z w f k : Pl → ℂ) : Prop where
  smooth_z : ∀ p ≠ 0, ContDiffAt ℝ 2 z p
  smooth_w : ∀ p ≠ 0, ContDiffAt ℝ 2 w p
  smooth_f : ∀ p ≠ 0, ContDiffAt ℝ 2 f p
  smooth_k : ∀ p ≠ 0, ContDiffAt ℝ 2 k p
  weight_z : Weight z
  weight_w : Weight w
  weight_f : Weight f
  weight_k : Weight k
  hom_f : Hom f
  hom_k : Hom k
  near : ∀ p ≠ 0, ‖f p - g (unit p)‖ < ε
  low_z : ∀ p, clock p ≤ 1 / 32 → z p = f p
  low_w : ∀ p, clock p ≤ 1 / 32 → w p = k p
  high_z : ∀ p, 1 / 16 ≤ clock p → z p = cap ω p
  high_w : ∀ p, 1 / 16 ≤ clock p → w p = cap (ω ^ 2) p
  onto_f : Regular f
  apart : ∀ p ≠ 0, f p ≠ 0 ∨ k p ≠ 0
  onto : ∀ p ≠ 0, z p = 0 → w p ≠ 0 → Function.Surjective (fderiv ℝ z p)
  twin : ∀ p ≠ 0, z p = 0 → w p = 0 → ∀ d, fderiv ℝ z p d = 0 → fderiv ℝ w p d = 0 → d = 0
lemma neck (h : IsPrimitiveRoot ω 3) {g : Pl → ℂ} (hg : Continuous g)
    (wt : ∀ a : ℂ, a ^ 9 = 1 → ∀ p, len p = 1 → g (a * p.1, a * p.2) = a ^ 3 * g p) {ε : ℝ}
    (hε : 0 < ε) : ∃ z w f k, Neck ω g ε z w f k := by
  obtain ⟨f, k, sf, sk, wf, wk, hf, hk, near, onf, ap⟩ := good_pair hg wt hε
  have oc : Continuous clock := clock_smooth.continuous
  let O : Set Pl := {p | 1 / 32 < clock p ∧ clock p < 1 / 16}
  have hO : IsOpen O := (isOpen_lt (continuous_const (y := (1 / 32 : ℝ))) oc).inter (isOpen_lt oc (continuous_const (y := (1 / 16 : ℝ))))
  have O0 {p : Pl} (hp : p ∈ O) : p ≠ 0 := clock_ne (by linarith [hp.1])
  have H : Fam O fun (c : Co) p ↦ ((tide p * (1 - tide p) : ℝ) : ℂ) * jet c p :=
    jet_fam.scale hO (fun p hp ↦ O0 hp) (fun p _ ↦ bump_smooth.contDiffAt) fun p hp ↦
      mul_ne_zero (Real.smoothTransition.pos_of_pos (by linarith [hp.1])).ne'
        (sub_ne_zero.2 (Real.smoothTransition.lt_one_of_lt_one (by linarith [hp.2])).ne')
  have base {f l : Pl → ℂ} (hf : ∀ p ≠ 0, ContDiffAt ℝ 2 f p) (hl : ContDiff ℝ 2 l) :
      ∀ p ∈ O, ContDiffAt ℝ 2 (fun p ↦ f p + (tide p : ℂ) * (l p - f p)) p := fun p hp ↦
    (hf p (O0 hp)).add ((Complex.ofRealCLM.contDiff.comp tide_smooth).contDiffAt.mul
      (hl.contDiffAt.sub (hf p (O0 hp))))
  have pos : 0 < finrank ℝ (Co × Co) := finrank_pos
  have d₁ := H.idle.reg (base sf (cap_smooth ω)) pos
  have d₂ := H.simple (base sf (cap_smooth ω)) (base sk (cap_smooth (ω ^ 2))) pos_co
  have all := max_lt d₁ d₂
  rw [← dimH_union] at all
  obtain ⟨⟨c, d⟩, -, good⟩ := good_dense all isOpen_univ Set.univ_nonempty
  rw [Set.mem_union, not_or] at good
  obtain ⟨good₁, good₂⟩ := good
  simp only [Set.mem_ofPred_eq, not_exists, not_and, not_not] at good₁ good₂
  have sj (c : Co) (p : Pl) : ContDiffAt ℝ 2 (jet c) p :=
    (jet_smooth.comp (contDiff_id.prodMk contDiff_const)).contDiffAt
  have cs (a : ℂ) (p : Pl) : ContDiffAt ℝ 2 (cap a) p := (cap_smooth a).contDiffAt
  refine ⟨join f (cap ω) (jet c), join k (cap (ω ^ 2)) (jet d), f, k,
    fun p hp ↦ join_smooth (sf p hp) (cs _ p) (sj c p),
    fun p hp ↦ join_smooth (sk p hp) (cs _ p) (sj d p), sf, sk,
    join_weight wf (cap_weight _) (jet_weight c), join_weight wk (cap_weight _) (jet_weight d),
    wf, wk, hf, hk, near, fun p ↦ join_low, fun p ↦ join_low, fun p ↦ join_high, fun p ↦ join_high,
    onf, ap, fun p hp e₁ e₂ ↦ ?_, fun p hp e₁ e₂ v v₁ v₂ ↦ ?_⟩
  · rcases le_or_gt (clock p) (1 / 32) with l | l
    · rw [join_low l] at e₁
      rw [join_deriv_low (sf p hp) (cs _ p) (sj c p) l]
      exact onf.onto hf sf p hp e₁
    rcases le_or_gt (1 / 16) (clock p) with m | m
    · rw [join_high m] at e₁ e₂
      rw [join_deriv_high (sf p hp) (cs _ p) (sj c p) m]
      exact cap_onto h hp e₁ e₂
    · exact good₁ p ⟨l, m⟩ e₁
  · rcases le_or_gt (clock p) (1 / 32) with l | l
    · rw [join_low l] at e₁ e₂
      exact absurd e₂ ((ap p hp).resolve_left (not_not.2 e₁))
    rcases le_or_gt (1 / 16) (clock p) with m | m
    · rw [join_high m] at e₁ e₂
      rw [join_deriv_high (sf p hp) (cs _ p) (sj c p) m] at v₁
      rw [join_deriv_high (sk p hp) (cs _ p) (sj d p) m] at v₂
      exact cap_inj h hp e₁ e₂ v₁ v₂
    · by_contra v0
      exact good₂ p ⟨l, m⟩ e₁ e₂ v v0 v₁ v₂
end Chiral.Generic
namespace Chiral.Generic
open Topology LensTower FreePlug DoubleCyl CapForm GlueCover
open scoped unitInterval ComplexConjugate
def at_ (r : ℝ) (x : S3) : Pl := ((√r : ℂ) * x.val 0, (√r : ℂ) * x.val 1)
lemma at_cont : Continuous fun p : ℝ × S3 ↦ at_ p.1 p.2 := by
  unfold at_
  fun_prop
lemma low_cont (ω : ℂ) : Continuous (low ω) := by
  unfold low
  fun_prop
lemma low_turn {ω a : ℂ} (h : a ^ 3 = 1) (p : Pl) : low ω (a * p.1, a ^ 2 * p.2) = a * low ω p := by
  have n : conj a = a ^ 2 := by
    have n : ‖a‖ = 1 := by
      have := congrArg norm h
      rw [norm_pow, norm_one] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide)).1 this
    have h0 : a ≠ 0 := by rintro rfl; norm_num at h
    apply mul_left_cancel₀ h0
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, n]
    push_cast
    linear_combination -h
  simp only [low, map_mul, map_pow, n]
  linear_combination (ω ^ 2 * a * conj p.2 + ω / 2 * a * (conj p.1 * p.2)) * h
lemma low_twist (ω : ℂ) (h : H) (r : ℝ) (x : S3) :
    low ω (at_ r (twist h x)) = root h * low ω (at_ r x) := by
  rw [← low_turn (root_cube h)]
  simp only [at_, twist_left, twist_right]
  exact congrArg (low ω) (Prod.ext (by ring) (by ring))
def adjust (t : ℝ) : ℝ := 20 + 3 * Real.smoothTransition t * (t - 1)
lemma adjust_pos (t : ℝ) : 0 < adjust t := by
  unfold adjust
  rcases le_or_gt t 0 with h | h
  · rw [Real.smoothTransition.zero_of_nonpos h]; norm_num
  · nlinarith [Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t]
def phasing (ω : ℂ) (i : Fin 3) (t : ℝ) : ℂ :=
  Complex.exp (Real.smoothTransition t * Complex.log (ω ^ (i : ℕ))) * ((20 / adjust t : ℝ) : ℂ)
lemma phasing_zero (ω : ℂ) (i : Fin 3) {t : ℝ} (h : t ≤ 0) : phasing ω i t = 1 := by
  norm_num [phasing, adjust, Real.smoothTransition.zero_of_nonpos h]
lemma phasing_high {ω : ℂ} (h : ω ^ 3 = 1) (i : Fin 3) {t : ℝ} (ht : 1 ≤ t) :
    phasing ω i t = ω ^ (i : ℕ) * ((20 / (17 + 3 * t) : ℝ) : ℂ) := by
  have nz : ω ≠ 0 := by rintro rfl; norm_num at h
  rw [phasing, adjust, Real.smoothTransition.one_of_one_le ht, Complex.ofReal_one, one_mul,
    Complex.exp_log (pow_ne_zero _ nz), show (20 : ℝ) + 3 * 1 * (t - 1) = 17 + 3 * t by ring]
lemma coef_ne (ω : ℂ) (i : Fin 3) (t : ℝ) : phasing ω i t ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.2 (div_pos (by norm_num) (adjust_pos t)).ne')
lemma phasing_smooth (ω : ℂ) (i : Fin 3) : ContDiff ℝ 2 (phasing ω i) := by
  have sb : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff
  have sa : ContDiff ℝ 2 adjust :=
    contDiff_const.add ((contDiff_const.mul sb).mul (contDiff_id.sub contDiff_const))
  exact ((Complex.ofRealCLM.contDiff.comp sb).mul contDiff_const).cexp.mul
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.div sa fun t ↦ (adjust_pos t).ne'))
def shellSec (ω : ℂ) : C(Shell, ℂ) :=
  ⟨fun p ↦ low ω (at_ ((2 - (p.val.2.1 : ℝ)) / 8) p.val.1), by
    refine (low_cont ω).comp (at_cont.comp (Continuous.prodMk ?_ ?_)) <;> fun_prop⟩
def midSec (ω : ℂ) : C(Seams × I, ℂ) :=
  ⟨fun p ↦ phasing ω p.1.1 p.2 * low ω (at_ ((1 + 3 * (p.2 : ℝ)) / 4) p.1.2), by
    have c1 : Continuous fun p : Seams × I ↦ phasing ω p.1.1 p.2 := by
      have : Continuous fun q : Fin 3 × ℝ ↦ phasing ω q.1 q.2 :=
        continuous_prod_of_discrete_left.2 fun i ↦ (phasing_smooth ω i).continuous
      have k : Continuous (fun p : Seams × I ↦ (p.1.1,(p.2 : ℝ))) :=
        (continuous_fst.comp continuous_fst).prodMk (continuous_subtypeVal.comp continuous_snd)
      have c := this.comp k
      exact c
    have c2 : Continuous fun p : Seams × I ↦ p.1.2 := continuous_snd.comp continuous_fst
    have c3 : Continuous fun p : Seams × I ↦ (1 + 3 * (p.2 : ℝ)) / 4 := by fun_prop
    have d := c1.mul ((low_cont ω).comp (at_cont.comp (c3.prodMk c2)))
    exact d⟩
def frameSec (ω : ℂ) (v : F) : ℂ :=
  (conj (v 0) * v 1 + ω * (conj (v 1) * v 2) + ω ^ 2 * (conj (v 2) * v 0)) / 2
lemma frameSec_phase (ω : ℂ) (g : Circle) (v : Frame) :
    frameSec ω (phase g v).val = frameSec ω v.val := by
  have e : conj (g : ℂ) * g = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, g.norm_coe]
    simp
  simp only [frameSec, phase, map_mul]
  linear_combination (conj (v.val 0) * v.val 1 + ω * (conj (v.val 1) * v.val 2) +
    ω ^ 2 * (conj (v.val 2) * v.val 0)) / 2 * e
def planeSec (ω : ℂ) : C(Plane, ℂ) where
  toFun := Quotient.lift (fun v : Frame ↦ frameSec ω v.val) (by
    intro v w e
    obtain ⟨g, rfl⟩ := (qeq v w).1 (Quotient.sound e)
    exact frameSec_phase ω g w)
  continuous_toFun := by
    refine quotient.continuous_iff.2 ?_
    change Continuous fun v : Frame ↦ frameSec ω v.val
    have c (i : Fin 3) : Continuous fun v : Frame ↦ v.val i :=
      (continuous_apply i).comp continuous_subtypeVal
    have d (i : Fin 3) : Continuous fun v : Frame ↦ conj (v.val i) :=
      Complex.continuous_conj.comp (c i)
    exact ((((d 0).mul (c 1)).add (continuous_const.mul ((d 1).mul (c 2)))).add
      (continuous_const.mul ((d 2).mul (c 0)))).div_const 2
lemma planeSec_face {ω : ℂ} (h : ω ^ 3 = 1) (i : Fin 3) (x : S3) :
    planeSec ω (FreePlug.face i x) = ω ^ (i : ℕ) * low ω (at_ 1 x) := by
  change frameSec ω (faceVec i x) = _
  have o : ω ^ 4 = ω := by linear_combination ω * h
  have c2 : conj (2 : ℂ) = 2 := Complex.conj_ofNat 2
  fin_cases i <;> simp [frameSec, low, at_, c2]
  · ring
  · linear_combination (-conj (x.val 1)) * h
  · linear_combination (-(ω * conj (x.val 1)) - conj (x.val 0) * x.val 1 / 2) * h
def plug {ω : ℂ} (h : ω ^ 3 = 1) : C(Upper, ℂ) :=
  desc (seams inner) (seams FreePlug.face) (shellSec ω) (planeSec ω) (midSec ω)
    (fun x ↦ by
      change phasing ω x.1 ((0 : I) : ℝ) * low ω (at_ _ x.2) = low ω (at_ _ x.2)
      rw [phasing_zero ω x.1 (by simp), one_mul]
      congr 2
      change (1 + 3 * (0 : ℝ)) / 4 = (2 - (0 : ℝ)) / 8
      norm_num)
    (fun x ↦ by
      change phasing ω x.1 ((1 : I) : ℝ) * low ω (at_ _ x.2) = planeSec ω (FreePlug.face x.1 x.2)
      rw [phasing_high h x.1 (by simp), planeSec_face h]
      norm_num)
variable {ω : ℂ} (h : ω ^ 3 = 1)
lemma plug_left (p : Shell) : plug h (left _ _ p) = low ω (at_ ((2 - (p.val.2.1 : ℝ)) / 8) p.val.1) :=
  rfl
lemma plug_right (v : Frame) : plug h (right _ _ (q v)) = frameSec ω v.val := rfl
lemma plug_mid (i : Fin 3) (x : S3) (t : I) : plug h (mid (seams inner) (seams FreePlug.face) ((i, x), t)) =
    phasing ω i t * low ω (at_ ((1 + 3 * (t : ℝ)) / 4) x) :=
  desc_mid _ _ _ _ _ _ _ _
lemma frameSec_diag (g : H) (v : Frame) : frameSec ω (diag g v).val = root g * frameSec ω v.val := by
  have c := root_cube g
  simp only [frameSec, diag, map_mul, map_pow, root_conj]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, one_mul, pow_one]
  linear_combination (ω * (conj (v.val 1) * v.val 2) * root g / 2 +
    ω ^ 2 * (conj (v.val 2) * v.val 0) * root g / 2) * c
lemma plug_smul (g : H) (y : Upper) : plug h (g • y) = root g * plug h y := by
  apply DoubleCyl.cases (P := fun y ↦ plug h (g • y) = root g * plug h y) _ _ y (fun p ↦ ?_)
    (fun v ↦ ?_) (fun s t ↦ ?_)
  · exact low_twist ω g _ p.val.1
  · obtain ⟨v, rfl⟩ := quotient.surjective v
    exact frameSec_diag g v
  · have e : g • center (seams inner) (seams FreePlug.face) s t =
        mid (seams inner) (seams FreePlug.face) (g • s, t.val) :=
      (mid_center (seams inner) (seams FreePlug.face) (g • s) t).symm
    rw [e, ← mid_center]
    obtain ⟨i, x⟩ := s
    have k := plug_mid h i (twist g x) t
    refine k.trans ?_
    rw [plug_mid, low_twist]
    ring
end Chiral.Generic
namespace Chiral.Generic
open Topology LensTower FreePlug DoubleCyl CapForm GlueCover
open scoped unitInterval ComplexConjugate
def spot (x : S3) : Pl := (x.val 0, x.val 1)
lemma spot_cont : Continuous spot := by
  unfold spot
  fun_prop
lemma spot_inj : Function.Injective spot := fun _ _ e ↦
  s3_eq (congrArg Prod.fst e) (congrArg Prod.snd e)
lemma quad_spot (x : S3) : quad (spot x) = 1 := by
  rw [quad_eq]; exact (Puncture.sphere_iff _).1 x.2
lemma len_spot (x : S3) : len (spot x) = 1 := by rw [len, quad_spot, Real.sqrt_one]
lemma spot_ne (x : S3) : spot x ≠ 0 := by
  intro h; have := quad_spot x; simp [h, quad] at this
def dir (p : Pl) : S3 := by
  classical exact
  if h : p ≠ 0 then ⟨!₂[(unit p).1, (unit p).2], (Puncture.sphere_iff _).mpr (by
    change ‖(unit p).1‖ ^ 2 + ‖(unit p).2‖ ^ 2 = 1
    rw [← quad_eq, unit, quad_smul, inv_pow, len, Real.sq_sqrt (quad_pos h).le,
      inv_mul_cancel₀ (quad_pos h).ne'])⟩
  else ⟨!₂[1, 0], (Puncture.sphere_iff _).mpr (by
    change ‖(1 : ℂ)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 = 1
    simp)⟩
lemma spot_dir {p : Pl} (h : p ≠ 0) : spot (dir p) = (len p)⁻¹ • p := by rw [dir, dite_eq_left h]; rfl
lemma dir_zero {p : Pl} (h : p ≠ 0) : (dir p).val 0 = (len p : ℂ)⁻¹ * p.1 := by
  simpa [spot] using congrArg Prod.fst (spot_dir h)
lemma dir_one {p : Pl} (h : p ≠ 0) : (dir p).val 1 = (len p : ℂ)⁻¹ * p.2 := by
  simpa [spot] using congrArg Prod.snd (spot_dir h)
lemma dir_cont : ContinuousOn dir {p | p ≠ 0} := by
  refine (spot_cont.isClosedEmbedding spot_inj).isEmbedding.isInducing.continuousOn_iff.2 ?_
  exact ContinuousOn.congr (f := unit) (fun p hp ↦ (unit_smooth hp).continuousAt.continuousWithinAt)
    fun _ hp ↦ spot_dir hp
lemma at_eq (r : ℝ) (x : S3) : at_ r x = √r • spot x := rfl
lemma at_dir {p : Pl} (h : p ≠ 0) : at_ (quad p) (dir p) = p := by
  rw [at_eq, spot_dir h]; exact unit_len h
lemma dir_pos {p : Pl} (hp : p ≠ 0) {r : ℝ} (hr : 0 < r) : dir (r • p) = dir p := by
  apply spot_inj
  rw [spot_dir (smul_ne_zero hr.ne' hp), spot_dir hp]
  exact unit_smul hr p
lemma dir_eq {p s : Pl} (hp : p ≠ 0) (hs : s ≠ 0) (e : dir p = dir s) :
    ∃ r : ℝ, 0 < r ∧ s = r • p := by
  refine ⟨len s / len p, div_pos (len_pos hs) (len_pos hp), ?_⟩
  rw [div_eq_mul_inv, mul_smul, ← spot_dir hp, e, spot_dir hs, smul_inv_smul₀ (len_pos hs).ne']
lemma dir_spot (x : S3) : dir (spot x) = x := by
  apply spot_inj
  rw [spot_dir (spot_ne x), len_spot, inv_one, one_smul]
lemma dir_scale {r : ℝ} (hr : 0 < r) (x : S3) : dir (r • spot x) = x := by
  rw [dir_pos (spot_ne x) hr, dir_spot]
lemma quad_cub (p : Pl) : quad (cub p) = clock p := by
  rw [quad_eq, clock_eq, cub]
  simp only [norm_pow, Complex.norm_conj]
  ring
lemma cub_ne' {p : Pl} (h : p ≠ 0) : cub p ≠ 0 := by
  intro e
  have a := congrArg Prod.fst e
  have b := congrArg Prod.snd e
  simp only [cub, Prod.fst_zero, Prod.snd_zero, pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, map_eq_zero] at a b
  exact h (Prod.ext a b)
lemma clock_pos {p : Pl} (h : p ≠ 0) : 0 < clock p := by
  rw [← quad_cub]
  exact quad_pos (cub_ne' h)
lemma cub_cont : Continuous cub := cub_smooth.continuous
lemma clock_cont : Continuous clock := clock_smooth.continuous
lemma dir_mul {c : Pl} (h : c ≠ 0) :
    (dir c).val 0 * (dir c).val 1 = c.1 * c.2 / (quad c : ℂ) := by
  have l : (len c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (len_pos h).ne'
  have q : (quad c : ℂ) = (len c : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, len, Real.sq_sqrt (quad_pos h).le]
  rw [dir_zero h, dir_one h, q]
  field_simp
def disc (p : Pl) : ℂ := (cub p).1 * (cub p).2
lemma disc_eq (p : Pl) : disc p = (p.1 * conj p.2) ^ 3 := by
  rw [disc, cub]; ring
lemma disc_cont : Continuous disc := by
  unfold disc
  exact (continuous_fst.comp cub_cont).mul (continuous_snd.comp cub_cont)
def hgt (p : Pl) : I := Set.projIcc 0 1 zero_le_one (2 - 8 * clock p)
lemma hgt_cont : Continuous hgt :=
  continuous_projIcc.comp (continuous_const.sub (continuous_const.mul clock_cont))
lemma hgt_val {p : Pl} (a : 1 / 8 ≤ clock p) (b : clock p ≤ 1 / 4) : (hgt p : ℝ) = 2 - 8 * clock p := by
  rw [hgt, Set.projIcc_of_mem zero_le_one (x := 2 - 8 * clock p) ⟨by linarith, by linarith⟩]
def core (p : Pl) : ℂ :=
  (1 - (cutoff (hgt p) : ℂ)) / disc p + (cutoff (hgt p) : ℂ) / (clock p : ℂ)
def zet (p : Pl) : ℂ := p.1 * conj p.2 * core p ^ (3⁻¹ : ℂ)
lemma cube_root (c : ℂ) : (c ^ (3⁻¹ : ℂ)) ^ 3 = c := by
  have := Complex.cpow_nat_inv_pow c (n := 3) (by decide)
  rwa [Nat.cast_ofNat] at this
lemma cutoff_high {p : Pl} (h : clock p ≤ 1 / 6) : cutoff (hgt p) = 1 := by
  have : (2 : ℝ) / 3 ≤ hgt p := by
    rw [hgt, Set.coe_projIcc]
    refine le_max_of_le_right (le_min (by norm_num) (by linarith))
  rw [cutoff, min_eq_left (le_max_of_le_right (by linarith))]
def Dom : Set Pl := {p | p ≠ 0 ∧ (clock p < 1 / 6 ∨ disc p ∈ Complex.slitPlane) ∧
  5 * ‖(cub p).1‖ ^ 2 < 4 * (4 + clock p) ∧ 5 * ‖(cub p).2‖ ^ 2 < 4 * (4 + clock p)}
lemma Dom.open : IsOpen Dom := by
  have c := clock_cont
  have a : Continuous fun p ↦ 5 * ‖(cub p).1‖ ^ 2 :=
    continuous_const.mul ((continuous_fst.comp cub_cont).norm.pow 2)
  have b : Continuous fun p ↦ 5 * ‖(cub p).2‖ ^ 2 :=
    continuous_const.mul ((continuous_snd.comp cub_cont).norm.pow 2)
  have d : Continuous fun p ↦ 4 * (4 + clock p) := continuous_const.mul (continuous_const.add c)
  refine isOpen_ne.inter (((isOpen_lt c continuous_const).union
    (Complex.isOpen_slitPlane.preimage disc_cont)).inter
    ((isOpen_lt a d).inter (isOpen_lt b d)))
lemma Dom.slit {p : Pl} (h : p ∈ Dom) (l : 1 / 6 ≤ clock p) : disc p ∈ Complex.slitPlane :=
  h.2.1.resolve_left (not_lt.2 l)
lemma zet_cube {p : Pl} (h : p ∈ Dom) : zet p ^ 3 = rhs (dir (cub p)) (hgt p) := by
  have c0 : (clock p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (clock_pos h.1).ne'
  rw [zet, mul_pow, cube_root, ← disc_eq, rhs, dir_mul (cub_ne' h.1), quad_cub, core]
  change _ = 1 - (cutoff (hgt p) : ℂ) + (cutoff (hgt p) : ℂ) * (disc p / clock p)
  rcases h.2.1 with l | l
  · rw [cutoff_high l.le]
    simp
    ring
  · have d0 := Complex.slitPlane_ne_zero l
    field_simp
lemma inv_slit {z : ℂ} (l : z ∈ Complex.slitPlane) : z⁻¹ ∈ Complex.slitPlane := by
  have d0 := Complex.slitPlane_ne_zero l
  rcases l with l | l
  · exact Or.inl (by rw [Complex.inv_re]; exact div_pos l (Complex.normSq_pos.2 d0))
  · refine Or.inr ?_
    rw [Complex.inv_im]
    exact div_ne_zero (neg_ne_zero.2 l) (Complex.normSq_pos.2 d0).ne'
lemma core_slit {p : Pl} (h : p ∈ Dom) : core p ∈ Complex.slitPlane := by
  have k := clock_pos h.1
  rcases h.2.1 with l | l
  · rw [core, cutoff_high l.le, Complex.ofReal_one, sub_self, zero_div, zero_add, one_div,
      ← Complex.ofReal_inv]
    exact Complex.ofReal_mem_slitPlane.2 (inv_pos.2 k)
  · obtain ⟨b0, b1⟩ := cutoff_bounds (hgt p)
    have i := inv_slit l
    have e : core p = ((1 - cutoff (hgt p) : ℝ) : ℂ) * (disc p)⁻¹ +
        ((cutoff (hgt p) / clock p : ℝ) : ℂ) := by
      rw [core]; push_cast; ring
    rw [e]
    have nn : 0 ≤ cutoff (hgt p) / clock p := div_nonneg b0 k.le
    rcases b1.lt_or_eq with s | s
    · rcases i with i | i
      · refine Or.inl ?_
        rw [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
        exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) i) nn
      · refine Or.inr ?_
        rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]
        exact mul_ne_zero (by linarith) i
    · rw [s]
      refine Or.inl ?_
      simpa using k
lemma core_cont : ContinuousOn core Dom := by
  intro p h
  refine ContinuousAt.continuousWithinAt ?_
  have c0 : (clock p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (clock_pos h.1).ne'
  have cc : Continuous fun p ↦ (clock p : ℂ) := Complex.continuous_ofReal.comp clock_cont
  have ct : Continuous fun p ↦ (cutoff (hgt p) : ℂ) :=
    Complex.continuous_ofReal.comp (cutoff_cont.comp hgt_cont)
  rcases h.2.1 with l | l
  · have e : core =ᶠ[𝓝 p] fun p ↦ (clock p : ℂ)⁻¹ := by
      filter_upwards [(isOpen_lt clock_cont continuous_const).mem_nhds l] with q hq
      rw [core, cutoff_high (le_of_lt hq)]
      simp
    exact (cc.continuousAt.inv₀ c0).congr e.symm
  · have d0 := Complex.slitPlane_ne_zero l
    exact ((continuous_const.sub ct).continuousAt.div disc_cont.continuousAt d0).add
      (ct.continuousAt.div cc.continuousAt c0)
lemma zet_cont : ContinuousOn zet Dom := by
  have m : Continuous fun p : Pl ↦ p.1 * conj p.2 := by fun_prop
  exact m.continuousOn.mul (core_cont.cpow continuousOn_const fun p h ↦ core_slit h)
def sh (p : Pl) : Shell := by
  classical exact
  if h : zet p ^ 3 = rhs (dir (cub p)) (hgt p) then ⟨(dir (cub p), hgt p, zet p), h⟩ else
    FreePlug.inner 0 (dir p)
lemma sh_val {p : Pl} (h : p ∈ Dom) : (sh p).val = (dir (cub p), hgt p, zet p) := by
  rw [sh, dite_eq_left (zet_cube h)]
lemma sh_cont : ContinuousOn sh Dom := by
  apply (IsInducing.subtypeVal (t := {p : S3 × I × ℂ | p.2.2 ^ 3 = rhs p.1 p.2.1})).continuousOn_iff.2
  refine ContinuousOn.congr (f := fun p => (dir (cub p), hgt p, zet p)) ?_ fun p h ↦ sh_val h
  refine ContinuousOn.prodMk ?_ (hgt_cont.continuousOn.prodMk zet_cont)
  exact dir_cont.comp cub_cont.continuousOn fun p h ↦ cub_ne' h.1
def mark (p : Pl) : ℂ := p.1 * conj p.2 * ((disc p)⁻¹) ^ (3⁻¹ : ℂ)
lemma mark_cube {p : Pl} (h : disc p ≠ 0) : mark p ^ 3 = 1 := by
  rw [mark, mul_pow, cube_root, ← disc_eq, mul_inv_cancel₀ h]
lemma mark_cont : ContinuousOn mark {p | disc p ∈ Complex.slitPlane} := by
  intro p l
  have d0 := Complex.slitPlane_ne_zero l
  have m : Continuous fun p : Pl ↦ p.1 * conj p.2 := by fun_prop
  exact (m.continuousAt.mul (ContinuousAt.cpow (disc_cont.continuousAt.inv₀ d0)
    continuousAt_const (inv_slit l))).continuousWithinAt
lemma mark_label {p : Pl} (h : disc p ≠ 0) : ∃ i : Fin 3, root (label i) = mark p := by
  obtain ⟨g, hg⟩ := cube_lift (mark p) (mark_cube h)
  exact ⟨label.symm g, by rw [Equiv.apply_symm_apply, hg]⟩
def sheet (p : Pl) : Fin 3 := by
  classical exact if h : disc p ≠ 0 then (mark_label h).choose else 0
lemma sheet_root {p : Pl} (h : disc p ≠ 0) : root (label (sheet p)) = mark p := by
  rw [sheet, dite_eq_left h]
  exact (mark_label h).choose_spec
lemma sheet_eq {p q : Pl} (h : disc p ≠ 0) (k : disc q ≠ 0) (e : mark p = mark q) :
    sheet p = sheet q :=
  label.injective (root_inj (by rw [sheet_root h, sheet_root k, e]))
lemma sheet_near {p : Pl} (h : disc p ∈ Complex.slitPlane) : ∀ᶠ q in 𝓝 p, sheet q = sheet p := by
  have d0 := Complex.slitPlane_ne_zero h
  have o : IsOpen {p | disc p ∈ Complex.slitPlane} := Complex.isOpen_slitPlane.preimage disc_cont
  have c := mark_cont.continuousAt (o.mem_nhds h)
  have fin : (Set.range fun i : Fin 3 ↦ root (label i)).Finite := Set.finite_range _
  have : {z | z = mark p} ∪ (Set.range fun i : Fin 3 ↦ root (label i))ᶜ ∈ 𝓝 (mark p) := by
    have cl : IsClosed ((Set.range fun i : Fin 3 ↦ root (label i)) \ {mark p}) :=
      (fin.subset Set.sdiff_subset).isClosed
    refine Filter.mem_of_superset (cl.isOpen_compl.mem_nhds (by simp)) fun z hz ↦ ?_
    by_cases a : z = mark p
    · exact Or.inl a
    · exact Or.inr fun b ↦ hz ⟨b, a⟩
  filter_upwards [c this, o.mem_nhds h] with q hq hd
  have dq := Complex.slitPlane_ne_zero hd
  refine sheet_eq dq d0 (hq.resolve_right fun n ↦ n ?_)
  exact ⟨sheet q, sheet_root dq⟩
lemma sheet_cont : ContinuousOn sheet {p | disc p ∈ Complex.slitPlane} := fun _ h ↦
  (continuousAt_const.congr (Filter.EventuallyEq.symm (sheet_near h))).continuousWithinAt
def scale (c : Pl) : ℝ := √(5 / (4 + quad c))
lemma quad_nonneg (c : Pl) : 0 ≤ quad c := by rw [quad_eq]; positivity
lemma scale_sq (c : Pl) : scale c ^ 2 * (4 + quad c) = 5 := by
  have := quad_nonneg c
  rw [scale, Real.sq_sqrt (by positivity)]
  field_simp
lemma scale_pos (c : Pl) : 0 < scale c := by
  have := quad_nonneg c
  exact Real.sqrt_pos.2 (by positivity)
def vec (i : Fin 3) (c : Pl) : F := fun j ↦ (scale c : ℂ) * ![2, c.1, c.2] (j - i)
lemma three {P : Fin 3 → Prop} (i : Fin 3) (a0 : P i) (a1 : P (i + 1)) (a2 : P (i + 2)) (j : Fin 3) :
    P j := by
  fin_cases i <;> fin_cases j <;> assumption
lemma vec_zero (i : Fin 3) (c : Pl) : vec i c i = (scale c : ℂ) * 2 := by
  change _ * ![2, c.1, c.2] (i - i) = _
  rw [sub_self]; rfl
lemma vec_fst (i : Fin 3) (c : Pl) : vec i c (i + 1) = (scale c : ℂ) * c.1 := by
  change _ * ![2, c.1, c.2] (i + 1 - i) = _
  rw [add_sub_cancel_left]; rfl
lemma vec_snd (i : Fin 3) (c : Pl) : vec i c (i + 2) = (scale c : ℂ) * c.2 := by
  change _ * ![2, c.1, c.2] (i + 2 - i) = _
  rw [add_sub_cancel_left]; rfl
lemma vec_axis (i : Fin 3) (c : Pl) : vec i c i ≠ 0 := by
  rw [vec_zero]
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 (scale_pos c).ne') two_ne_zero
lemma vec_sq (i : Fin 3) (c : Pl) : ∑ j, ‖vec i c j‖ ^ 2 = 5 := by
  rw [← scale_sq c, Fin.sum_univ_three, quad_eq]
  fin_cases i <;> simp [vec, abs_of_pos (scale_pos c), mul_pow] <;> ring
def deproject (i : Fin 3) (v : F) : Pl := (2 * v (i+1) / v i, 2 * v (i+2) / v i)
lemma deproject_line {i : Fin 3} {c : Pl} {v : F} {a : ℂ} (h : ∀ j, vec i c j = a * v j) :
    c = deproject i v := by
  have s : (scale c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (scale_pos c).ne'
  have n := vec_axis i c
  rw [h] at n
  have n' := right_ne_zero_of_mul n
  have A := h i
  have B := h (i + 1)
  have C := h (i + 2)
  rw [vec_zero] at A
  rw [vec_fst] at B
  rw [vec_snd] at C
  refine Prod.ext ((eq_div_iff n').2 (mul_left_cancel₀ s ?_)) ((eq_div_iff n').2 (mul_left_cancel₀ s ?_))
  · linear_combination v i * B - v (i+1) * A
  · linear_combination v i * C - v (i+2) * A
lemma vec_deproject {i : Fin 3} {v : F} (h : v i ≠ 0) (s : ∑ j, ‖v j‖ ^ 2 = 5) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ j, vec i (deproject i v) j = a * v j := by
  let c := deproject i v
  let a := (scale c : ℂ) * 2 / v i
  have r : ∀ j, vec i c j = a * v j := by
    refine three i ?_ ?_ ?_
    · unfold a; rw [vec_zero, div_mul_cancel₀ _ h]
    · rw [vec_fst]; unfold a c deproject; dsimp; ring
    · rw [vec_snd]; unfold a c deproject; dsimp; ring
  have e := vec_sq i c
  simp only [r, norm_mul, mul_pow, ← Finset.mul_sum, s] at e
  exact ⟨a, by nlinarith [norm_nonneg a], r⟩
lemma vec_mem {i : Fin 3} {c : Pl} (h : 1 ≤ quad c) (a : 5 * ‖c.1‖ ^ 2 ≤ 4 * (4 + quad c))
    (b : 5 * ‖c.2‖ ^ 2 ≤ 4 * (4 + quad c)) : vec i c ∈ FrameSet := by
  have s := scale_sq c
  have p := scale_pos c
  have n (x : ℂ) (hx : 5 * ‖x‖ ^ 2 ≤ 4 * (4 + quad c)) : ‖(scale c : ℂ) * x‖ ≤ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos p]
    refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
    rw [mul_pow]
    have := mul_le_mul_of_nonneg_left hx (sq_nonneg (scale c))
    nlinarith
  refine (frame_iff _).2 ⟨fun j ↦ ?_, ?_⟩
  · change ‖(scale c : ℂ) * ![2, c.1, c.2] (j - i)‖ ≤ 2
    generalize j - i = k
    fin_cases k
    · exact n 2 (by norm_num; linarith)
    · exact n _ a
    · exact n _ b
  · exact vec_sq _ _
def pl (i : Fin 3) (c : Pl) : Plane := by
  classical exact if h : vec i c ∈ FrameSet then q ⟨vec i c, h⟩ else q (faceRep 0 (dir c))
lemma pl_val {i : Fin 3} {c : Pl} (h : vec i c ∈ FrameSet) : pl i c = q ⟨vec i c, h⟩ := by
  rw [pl, dite_eq_left h]
lemma vec_smooth (i : Fin 3) : ContDiff ℝ 1 (vec i) := by
  have s : ContDiff ℝ 1 fun c : Pl ↦ (scale c : ℂ) := by
    have a (c) : 0 < 4 + quad c := by linarith [quad_nonneg c]
    exact Complex.ofRealCLM.contDiff.comp
      ((contDiff_const.div (contDiff_const.add (quad_smooth.of_le (by norm_num))) fun c ↦ (a c).ne').sqrt
        fun c ↦ (div_pos (by norm_num) (a c)).ne')
  refine contDiff_pi.2 fun j ↦ ?_
  change ContDiff ℝ 1 fun c : Pl ↦ (scale c : ℂ) * ![2, c.1, c.2] (j - i)
  generalize j - i = k
  refine s.mul ?_
  fin_cases k
  · exact contDiff_const
  · exact contDiff_fst
  · exact contDiff_snd
lemma vec_cont (i : Fin 3) : Continuous (vec i) := (vec_smooth i).continuous
lemma pl_cont (i : Fin 3) : ContinuousOn (pl i) {c | vec i c ∈ FrameSet} := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : Set.domRestrict {c | vec i c ∈ FrameSet} (pl i) = fun c ↦ q ⟨vec i c.val, c.property⟩ :=
    funext fun c ↦ pl_val c.property
  rw [this]
  exact FreePlug.quotient.continuous.comp (((vec_cont i).comp continuous_subtypeVal).subtype_mk _)
def lev (p : Pl) : I := Set.projIcc 0 1 zero_le_one ((4 * clock p - 1) / 3)
lemma lev_cont : Continuous lev :=
  continuous_projIcc.comp (((continuous_const.mul clock_cont).sub continuous_const).div_const _)
lemma lev_val {p : Pl} (a : 1 / 4 ≤ clock p) (b : clock p ≤ 1) : (lev p : ℝ) = (4 * clock p - 1) / 3 := by
  rw [lev, Set.projIcc_of_mem zero_le_one (x := (4 * clock p - 1) / 3) ⟨by linarith, by linarith⟩]
def seam (i : Fin 3) (x : S3) : Seams := (i, x)
lemma seam_cont : Continuous fun z : Fin 3 × S3 ↦ seam z.1 z.2 := continuous_id
def tubeUp (p : Pl) : Upper :=
  mid (seams inner) (seams FreePlug.face) (seam (sheet p) (dir (cub p)), lev p)
def highUp (p : Pl) : Upper := right (seams inner) (seams FreePlug.face) (pl (sheet p) (cub p))
def up (p : Pl) : Upper :=
  if clock p ≤ 1 / 4 then left (seams inner) (seams FreePlug.face) (sh p)
  else if clock p ≤ 1 then tubeUp p else highUp p
lemma up_low {p : Pl} (h : clock p ≤ 1 / 4) : up p = left _ _ (sh p) := ite_eq_left h
lemma slit_of {p : Pl} (h : p ∈ Dom) (l : 1 / 4 ≤ clock p) : disc p ∈ Complex.slitPlane :=
  Dom.slit h (by linarith)
lemma mem_quad {p : Pl} (h : p ∈ Dom) (l : 1 ≤ clock p) (i : Fin 3) : vec i (cub p) ∈ FrameSet := by
  refine vec_mem ?_ ?_ ?_
  · rw [quad_cub]; exact l
  · rw [quad_cub]; exact h.2.2.1.le
  · rw [quad_cub]; exact h.2.2.2.le
lemma sh_edge {p : Pl} (h : p ∈ Dom) (l : clock p = 1 / 4) :
    sh p = FreePlug.inner (sheet p) (dir (cub p)) := by
  have s := slit_of h l.ge
  have d0 := Complex.slitPlane_ne_zero s
  have hh : hgt p = 0 := by
    apply Subtype.ext
    rw [hgt_val (by rw [l]; norm_num) l.le, l]
    norm_num
  have c0 : cutoff (0 : I) = 0 := by
    rw [cutoff, Set.Icc.coe_zero, max_eq_left (by norm_num), min_eq_right zero_le_one]
  apply Subtype.ext
  rw [sh_val h, hh]
  change _ = (dir (cub p), (0 : I), root (label (sheet p)))
  rw [sheet_root d0, mark, zet, core, hh, c0]
  simp
lemma vec_one {i : Fin 3} {c : Pl} (h : quad c = 1) : vec i c = faceVec i (dir c) := by
  have s : scale c = 1 := by rw [scale, h]; norm_num
  have hc : c ≠ 0 := by rintro rfl; simp [quad_eq] at h
  have l : len c = 1 := by rw [len, h, Real.sqrt_one]
  funext j
  change (scale c : ℂ) * ![2, c.1, c.2] (j - i) = ![2, (dir c).val 0, (dir c).val 1] (j - i)
  rw [dir_zero hc, dir_one hc, l, s]
  simp
lemma up_mid {p : Pl} (h : p ∈ Dom) (a : 1 / 4 ≤ clock p) (b : clock p ≤ 1) :
    up p = tubeUp p := by
  rcases a.eq_or_lt with e | l
  · rw [up_low e.symm.le, sh_edge h e.symm]
    have : lev p = 0 := by
      apply Subtype.ext
      rw [lev_val a b, ← e]
      norm_num
    rw [tubeUp, this, mid_zero]
    rfl
  · rw [up, ite_eq_right (not_le.2 l), ite_eq_left b]
lemma up_high {p : Pl} (h : p ∈ Dom) (a : 1 ≤ clock p) :
    up p = highUp p := by
  rcases a.eq_or_lt with e | l
  · rw [up_mid h (by linarith) e.symm.le]
    have : lev p = 1 := by
      apply Subtype.ext
      rw [lev_val (by linarith) e.symm.le, ← e]
      norm_num
    rw [tubeUp, highUp, this, mid_one, pl_val (mem_quad h a _)]
    change right _ _ (q (faceRep _ _)) = _
    refine congrArg (fun v ↦ right _ _ (q v)) (Subtype.ext ?_)
    exact (vec_one (by rw [quad_cub, ← e])).symm
  · rw [up, ite_eq_right (by linarith), ite_eq_right (not_le.2 l)]
lemma sheet_on : ContinuousOn sheet (Dom ∩ {p | 1 / 4 ≤ clock p}) := fun p hp ↦
  (sheet_cont p (slit_of hp.1 hp.2)).mono fun _ hx ↦ slit_of hx.1 hx.2
lemma low_on : ContinuousOn up (Dom ∩ {p | clock p ≤ 1 / 4}) := by
  have c : ContinuousOn (fun p ↦ left (seams inner) (seams FreePlug.face) (sh p)) Dom :=
    (left_cont _ _).comp_continuousOn sh_cont
  exact (c.mono Set.inter_subset_left).congr fun p hp ↦ up_low hp.2
lemma mid_on : ContinuousOn up (Dom ∩ {p | 1 / 4 ≤ clock p ∧ clock p ≤ 1}) := by
  have d : ContinuousOn (fun p ↦ dir (cub p)) Dom :=
    dir_cont.comp cub_cont.continuousOn fun p hp ↦ cub_ne' hp.1
  have e : ContinuousOn (fun p ↦ seam (sheet p) (dir (cub p))) (Dom ∩ {p | 1 / 4 ≤ clock p}) :=
    seam_cont.comp_continuousOn (sheet_on.prodMk (d.mono Set.inter_subset_left))
  have c : ContinuousOn tubeUp (Dom ∩ {p | 1 / 4 ≤ clock p}) :=
    (mid_cont _ _).comp_continuousOn (e.prodMk lev_cont.continuousOn)
  exact (c.mono (t := Dom ∩ {p | 1 / 4 ≤ clock p ∧ clock p ≤ 1}) fun p hp ↦ ⟨hp.1, hp.2.1⟩).congr fun p hp ↦ up_mid hp.1 hp.2.1 hp.2.2
lemma high_on : ContinuousOn up (Dom ∩ {p | 1 ≤ clock p}) := by
  have c : ContinuousOn (fun p ↦ pl (sheet p) (cub p)) (Dom ∩ {p | 1 ≤ clock p}) := by
    intro p hp
    have l : 1 ≤ clock p := hp.2
    have k : ContinuousWithinAt (fun x ↦ pl (sheet p) (cub x)) (Dom ∩ {p | 1 ≤ clock p}) p :=
      (pl_cont (sheet p)).comp (cub_cont.continuousOn (s := Dom ∩ {p | 1 ≤ clock p})) (fun x hx ↦ mem_quad hx.1 hx.2 _) p hp
    refine k.congr_of_eventuallyEq (Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_) rfl
    filter_upwards [sheet_near (slit_of hp.1 (by linarith))] with x hx
    rw [hx]
  exact ((right_cont _ _).comp_continuousOn c).congr fun p hp ↦ up_high hp.1 hp.2
lemma up_cont : ContinuousOn up Dom := by
  have c : Continuous fun p : Dom ↦ clock p.val := clock_cont.comp continuous_subtypeVal
  rw [continuousOn_iff_continuous_domRestrict, ← continuousOn_univ]
  have a : ContinuousOn (Dom.domRestrict up) {p | clock p.val ≤ 1 / 4} :=
    low_on.comp continuous_subtypeVal.continuousOn fun p hp ↦ ⟨p.2, hp⟩
  have b : ContinuousOn (Dom.domRestrict up) {p | 1 / 4 ≤ clock p.val ∧ clock p.val ≤ 1} :=
    mid_on.comp continuous_subtypeVal.continuousOn fun p hp ↦ ⟨p.2, hp⟩
  have d : ContinuousOn (Dom.domRestrict up) {p | 1 ≤ clock p.val} :=
    high_on.comp continuous_subtypeVal.continuousOn fun p hp ↦ ⟨p.2, hp⟩
  have ca : IsClosed {p : Dom | clock p.val ≤ 1 / 4} := isClosed_le c continuous_const
  have cb : IsClosed {p : Dom | 1 / 4 ≤ clock p.val ∧ clock p.val ≤ 1} :=
    (isClosed_le continuous_const c).inter (isClosed_le c continuous_const)
  have cd : IsClosed {p : Dom | 1 ≤ clock p.val} := isClosed_le continuous_const c
  refine ((a.union_of_isClosed b ca cb).union_of_isClosed d (ca.union cb) cd).mono fun p _ ↦ ?_
  rcases le_total (clock p.val) (1 / 4) with h | h
  · exact Or.inl (Or.inl h)
  · rcases le_total (clock p.val) 1 with k | k
    · exact Or.inl (Or.inr ⟨h, k⟩)
    · exact Or.inr k
lemma quad_smul_dir {c : Pl} (h : c ≠ 0) {r : ℝ} (e : r = quad c) : at_ r (dir c) = c := by
  rw [e, at_dir h]
variable {ω : ℂ} (h : ω ^ 3 = 1)
lemma frameSec_vec (i : Fin 3) (c : Pl) (h : ω ^ 3 = 1) :
    frameSec ω (vec i c) = ω ^ (i : ℕ) * ((scale c : ℂ) ^ 2 * low ω c) := by
  have e (j : Fin 3) : vec i c j = (scale c : ℂ) * ![2, c.1, c.2] (j - i) := rfl
  have e4 : ω ^ 4 = ω := by rw [show 4 = 3 + 1 from rfl, pow_succ, h, one_mul]
  have e2 : conj (2 : ℂ) = 2 := map_ofNat _ 2
  simp only [frameSec, e, low, map_mul, Complex.conj_ofReal]
  fin_cases i
  · simp [e2]; ring
  · simp [e2]; linear_combination (-(scale c : ℂ) ^ 2 * conj c.2) * h
  · simp [e2]; linear_combination (-(scale c : ℂ) ^ 2 * (conj c.1 * c.2 / 2 + ω * conj c.2)) * h
lemma plug_up {p : Pl} (hp : p ∈ Dom) (l : 1 / 8 ≤ clock p) :
    plug h (up p) = phasing ω (sheet p) ((4 * clock p - 1) / 3) * cap ω p := by
  have c0 := cub_ne' hp.1
  rcases le_total (clock p) 1 with b | b
  · rcases le_total (clock p) (1 / 4) with a | a
    · rw [up_low a, plug_left, phasing_zero _ _ (by linarith), one_mul, sh_val hp]
      change low ω (at_ ((2 - (hgt p : ℝ)) / 8) (dir (cub p))) = low ω (cub p)
      rw [quad_smul_dir c0]
      rw [hgt_val l a, quad_cub]
      ring
    · rw [up_mid hp a b, tubeUp]
      refine (plug_mid h _ _ _).trans ?_
      rw [lev_val a b, quad_smul_dir c0]
      · rfl
      · rw [quad_cub]; ring
  · rw [up_high hp b, highUp, pl_val (mem_quad hp b _), plug_right, phasing_high h _ (by linarith),
      frameSec_vec _ _ h, mul_assoc]
    have s := scale_sq (cub p)
    rw [quad_cub] at s
    have g : 20 / (17 + 3 * ((4 * clock p - 1) / 3)) = scale (cub p) ^ 2 := by
      apply (div_eq_iff (by linarith : 17 + 3 * ((4 * clock p - 1) / 3) ≠ 0)).2
      linear_combination -4 * s
    rw [g, Complex.ofReal_pow]; rfl
end Chiral.Generic
namespace Chiral.Generic
open Topology LensTower FreePlug DoubleCyl CapForm GlueCover
open scoped unitInterval ComplexConjugate
variable {ω : ℂ}
lemma low_slit (h : IsPrimitiveRoot ω 3) {c : Pl} (c0 : c ≠ 0) (a : ‖c.1‖ ≤ 2) (b : ‖c.2‖ ≤ 2)
    (e : low ω c = 0) : c.1 * c.2 ∈ Complex.slitPlane := by
  by_contra k
  rw [Complex.mem_slitPlane_iff_not_le_zero, not_not] at k
  obtain ⟨r, r0, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ c.1 * c.2 = -(r : ℂ) := by
    refine ⟨-(c.1 * c.2).re, ?_, ?_⟩
    · have := (Complex.le_def.1 k).1
      simp only [Complex.zero_re] at this
      linarith
    · have := (Complex.le_def.1 k).2
      simp only [Complex.zero_im] at this
      apply Complex.ext <;> simp [this]
  have hw : conj ω = ω ^ 2 := conj_root h
  have h3 : ω ^ 3 = 1 := h.pow_eq_one
  have hs := sum_root h
  have n1 : c.1 * conj c.1 = ((‖c.1‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have n2 : c.2 * conj c.2 = ((‖c.2‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hr' : conj c.1 * conj c.2 = -(r : ℂ) := by
    rw [← map_mul, hr, map_neg, Complex.conj_ofReal]
  have key : ‖c.1‖ ^ 2 + r + ‖c.2‖ ^ 2 = ‖c.1‖ ^ 2 * ‖c.2‖ ^ 2 / 4 := by
    have e1 : c.1 + ω ^ 2 * conj c.2 = -(ω / 2 * (conj c.1 * c.2)) := by
      rw [low] at e; linear_combination e
    have e2 := congrArg conj e1
    simp only [map_add, map_mul, map_neg, map_div₀, map_pow, hw, Complex.conj_conj, map_ofNat] at e2
    have e3 := congrArg₂ (· * ·) e1 e2
    beta_reduce at e3
    apply Complex.ofReal_injective
    push_cast at n1 n2 ⊢
    have h4 : ω ^ 4 = ω := by rw [show 4 = 3 + 1 from rfl, pow_succ, h3, one_mul]
    have h6 : ω ^ 6 = 1 := by rw [show 6 = 3 * 2 from rfl, pow_mul, h3, one_pow]
    linear_combination e3 + (-1 + conj c.2 * c.2 / 4 * ω ^ 3) * n1 +
      (-ω ^ 6 + (‖c.1‖ : ℂ) ^ 2 * ω ^ 3 / 4) * n2 - ω ^ 4 * hr - ω ^ 2 * hr' +
      (r : ℂ) * hs + (r : ℂ) * h4 - (‖c.2‖ : ℂ) ^ 2 * h6 +
      ((‖c.1‖ : ℂ) ^ 2 * (‖c.2‖ : ℂ) ^ 2 / 4) * h3
  have rr : r = ‖c.1‖ * ‖c.2‖ := by
    rw [← norm_mul, hr, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg r0]
  have p1 := norm_nonneg c.1
  have p2 := norm_nonneg c.2
  have q : ‖c.1‖ * ‖c.2‖ ≤ 4 := by nlinarith
  have q0 : 0 ≤ ‖c.1‖ * ‖c.2‖ := by positivity
  have z : ‖c.1‖ ^ 2 + ‖c.2‖ ^ 2 ≤ 0 := by nlinarith
  apply c0
  have z1 : ‖c.1‖ = 0 := by nlinarith
  have z2 : ‖c.2‖ = 0 := by nlinarith
  exact Prod.ext (norm_eq_zero.1 z1) (norm_eq_zero.1 z2)
lemma cub_lift {c : Pl} {z : ℂ} (e : z ^ 3 = c.1 * c.2) : ∃ p : Pl, cub p = c ∧ p.1 * conj p.2 = z := by
  obtain ⟨a, b, u, v, w⟩ := cube_lift_pair _ _ _ e
  exact ⟨(a, b), Prod.ext u v, w⟩
lemma quad_at {r : ℝ} (hr : 0 ≤ r) (x : S3) : quad (at_ r x) = r := by
  rw [at_eq, quad_smul, Real.sq_sqrt hr, quad_spot, mul_one]
lemma dir_at {r : ℝ} (hr : 0 < r) (x : S3) : dir (at_ r x) = x := dir_scale (Real.sqrt_pos.2 hr) _
lemma mem_of_small {p : Pl} (h0 : 0 < clock p) (h1 : clock p ≤ 1)
    (s : disc p ∈ Complex.slitPlane) : p ∈ Dom := by
  have q := quad_cub p
  rw [quad_eq] at q
  have a := sq_nonneg ‖(cub p).1‖
  have b := sq_nonneg ‖(cub p).2‖
  refine ⟨?_, Or.inr s, by linarith, by linarith⟩
  rintro rfl
  simp [clock] at h0
lemma small_norm {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (x : S3) :
    ‖(at_ r x).1‖ ≤ 2 ∧ ‖(at_ r x).2‖ ≤ 2 := by
  have q := quad_at h0 x
  rw [quad_eq] at q
  constructor <;> nlinarith [sq_nonneg ‖(at_ r x).1‖, sq_nonneg ‖(at_ r x).2‖,
    norm_nonneg (at_ r x).1, norm_nonneg (at_ r x).2]
lemma at_ne {r : ℝ} (hr : 0 < r) (x : S3) : at_ r x ≠ 0 :=
  smul_ne_zero (Real.sqrt_pos.2 hr).ne' (spot_ne x)
lemma zero_left (h : IsPrimitiveRoot ω 3) (s : Shell) (e : plug h.pow_eq_one (left _ _ s) = 0) :
    ∃ p ∈ Dom, 1 / 8 ≤ clock p ∧ up p = left _ _ s := by
  obtain ⟨⟨x, t, ζ⟩, hs⟩ := s
  have t0 : (0 : ℝ) ≤ t := t.2.1
  have t1 : (t : ℝ) ≤ 1 := t.2.2
  rw [plug_left] at e
  change low ω (at_ ((2 - (t : ℝ)) / 8) x) = 0 at e
  change ζ ^ 3 = rhs x t at hs
  set r : ℝ := (2 - (t : ℝ)) / 8 with hr
  have r0 : 0 < r := by linarith
  have r1 : r ≤ 1 := by linarith
  obtain ⟨b1, b2⟩ := small_norm r0.le r1 x
  have sl := low_slit h (at_ne r0 x) b1 b2 e
  have d0 := Complex.slitPlane_ne_zero sl
  set c := at_ r x with hc
  have qc : quad c = r := quad_at r0.le x
  have cr : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 r0.ne'
  have dx : c.1 * c.2 = r * (x.val 0 * x.val 1) := by
    have : ((√r : ℝ) : ℂ) ^ 2 = r := by rw [← Complex.ofReal_pow, Real.sq_sqrt r0.le]
    rw [hc, at_]
    linear_combination (x.val 0 * x.val 1) * this
  set k : ℂ := (1 - (cutoff t : ℂ)) / (c.1 * c.2) + (cutoff t : ℂ) / (r : ℂ) with hk
  have zk : ζ ^ 3 = c.1 * c.2 * k := by
    have : (x.val 0 * x.val 1 : ℂ) ≠ 0 := by
      intro e
      rw [dx, e, mul_zero] at d0
      exact d0 rfl
    have a0 := left_ne_zero_of_mul this
    have b0 := right_ne_zero_of_mul this
    rw [hs, rhs, hk, dx]
    field_simp
  have k0 : k ≠ 0 := by
    obtain ⟨c0, c1⟩ := cutoff_bounds t
    have i := inv_slit sl
    have ek : k = ((1 - cutoff t : ℝ) : ℂ) * (c.1 * c.2)⁻¹ + ((cutoff t / r : ℝ) : ℂ) := by
      rw [hk]; push_cast; ring
    intro kz
    rw [ek] at kz
    rcases c1.lt_or_eq with s | s
    · have : (c.1 * c.2)⁻¹ = ((-(cutoff t / r) / (1 - cutoff t) : ℝ) : ℂ) := by
        have : ((1 - cutoff t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
        rw [Complex.ofReal_div, eq_div_iff this, Complex.ofReal_neg]
        linear_combination kz
      rw [this, Complex.ofReal_mem_slitPlane] at i
      have : -(cutoff t / r) / (1 - cutoff t) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (div_nonneg c0 r0.le)) (by linarith)
      linarith
    · rw [s] at kz
      simp at kz
      exact r0.ne' kz
  have kr : k ^ (3⁻¹ : ℂ) ≠ 0 := fun e ↦ k0 (by rw [← cube_root k, e]; simp)
  obtain ⟨p, pc, pz⟩ := cub_lift (c := c) (z := ζ / k ^ (3⁻¹ : ℂ)) (by
    rw [div_pow, cube_root, zk, mul_div_cancel_right₀ _ k0])
  have cp : clock p = r := by rw [← quad_cub, pc, qc]
  have dp : disc p ∈ Complex.slitPlane := by rw [disc, pc]; exact sl
  have mp : p ∈ Dom := mem_of_small (by rw [cp]; exact r0) (by rw [cp]; exact r1) dp
  have hp : hgt p = t := by
    apply Subtype.ext
    rw [hgt_val (by rw [cp]; linarith) (by rw [cp]; linarith), cp, hr]
    ring
  refine ⟨p, mp, by rw [cp]; linarith, ?_⟩
  rw [up_low (by rw [cp]; linarith)]
  refine congrArg _ (Subtype.ext ?_)
  rw [sh_val mp, pc, hp, dir_at r0]
  have ck : core p = k := by rw [core, hp, disc, pc, cp]
  rw [zet, ck, pz, div_mul_cancel₀ _ kr]
lemma zero_mid (h : IsPrimitiveRoot ω 3) (i : Fin 3) (x : S3) (t : I)
    (e : plug h.pow_eq_one (mid (seams inner) (seams FreePlug.face) (seam i x, t)) = 0) :
    ∃ p ∈ Dom, 1 / 8 ≤ clock p ∧ up p = mid (seams inner) (seams FreePlug.face) (seam i x, t) := by
  have t0 : (0 : ℝ) ≤ t := t.2.1
  have t1 : (t : ℝ) ≤ 1 := t.2.2
  replace e := (plug_mid h.pow_eq_one i x t).symm.trans e
  rw [mul_eq_zero, or_iff_right (coef_ne ω _ _)] at e
  set r : ℝ := (1 + 3 * (t : ℝ)) / 4 with hr
  have r0 : 0 < r := by linarith
  have r1 : r ≤ 1 := by linarith
  obtain ⟨b1, b2⟩ := small_norm r0.le r1 x
  have sl := low_slit h (at_ne r0 x) b1 b2 e
  have d0 := Complex.slitPlane_ne_zero sl
  set c := at_ r x with hc
  have qc : quad c = r := quad_at r0.le x
  have k0 := inv_ne_zero d0
  have kr : ((c.1 * c.2)⁻¹) ^ (3⁻¹ : ℂ) ≠ 0 := fun e ↦ k0 (by rw [← cube_root (c.1 * c.2)⁻¹, e]; simp)
  obtain ⟨p, pc, pz⟩ := cub_lift (c := c) (z := root (label i) / ((c.1 * c.2)⁻¹) ^ (3⁻¹ : ℂ)) (by
    rw [div_pow, cube_root, root_cube, one_div, inv_inv])
  have cp : clock p = r := by rw [← quad_cub, pc, qc]
  have dp : disc p ∈ Complex.slitPlane := by rw [disc, pc]; exact sl
  have mp : p ∈ Dom := mem_of_small (by rw [cp]; exact r0) (by rw [cp]; exact r1) dp
  have hp : lev p = t := by
    apply Subtype.ext
    rw [lev_val (by rw [cp]; linarith) (by rw [cp]; linarith), cp, hr]
    ring
  have si : sheet p = i := by
    refine label.injective (root_inj ?_)
    rw [sheet_root (Complex.slitPlane_ne_zero dp), mark, pz, disc, pc, div_mul_cancel₀ _ kr]
  refine ⟨p, mp, by rw [cp]; linarith, ?_⟩
  rw [up_mid mp (by rw [cp]; linarith) (by rw [cp]; linarith), tubeUp, si, pc, dir_at r0, hp]
lemma zero_right (h : IsPrimitiveRoot ω 3) (v : Frame)
    (e : plug h.pow_eq_one (right (seams inner) (seams FreePlug.face) (q v)) = 0) :
    ∃ p ∈ Dom, 1 / 8 ≤ clock p ∧ up p = right (seams inner) (seams FreePlug.face) (q v) := by
  rw [plug_right] at e
  obtain ⟨b, s⟩ := (frame_iff _).1 v.2
  obtain ⟨i, hi⟩ := Finite.exists_max fun j ↦ ‖v.val j‖
  have ss : ‖v.val i‖ ^ 2 + ‖v.val (i + 1)‖ ^ 2 + ‖v.val (i + 2)‖ ^ 2 = 5 := by
    rw [← s, Fin.sum_univ_three]
    fin_cases i <;> simp <;> ring
  have p0 := norm_nonneg (v.val i)
  have p1 := norm_nonneg (v.val (i + 1))
  have p2 := norm_nonneg (v.val (i + 2))
  have m1 := hi (i + 1)
  have m2 := hi (i + 2)
  have n0 : 0 < ‖v.val i‖ := by nlinarith
  have v0 : v.val i ≠ 0 := norm_pos_iff.1 n0
  set c : Pl := deproject i v.val with hc
  have c1 : ‖c.1‖ = 2 * ‖v.val (i + 1)‖ / ‖v.val i‖ := by simp [hc, deproject]
  have c2 : ‖c.2‖ = 2 * ‖v.val (i + 2)‖ / ‖v.val i‖ := by simp [hc, deproject]
  have b1 : ‖c.1‖ ≤ 2 := by rw [c1, div_le_iff₀ n0]; linarith
  have b2 : ‖c.2‖ ≤ 2 := by rw [c2, div_le_iff₀ n0]; linarith
  have qc : (4 + quad c) * ‖v.val i‖ ^ 2 = 20 := by
    rw [quad_eq, c1, c2]
    field_simp
    linarith
  have bi := b i
  have q1 : 1 ≤ quad c := by
    have : ‖v.val i‖ ^ 2 ≤ 4 := by nlinarith
    have := quad_nonneg c
    nlinarith
  obtain ⟨g, ng, vc⟩ := vec_deproject v0 s
  have lz : low ω c = 0 := by
    have f := frameSec_vec i c h.pow_eq_one
    have a := frameSec_phase ω ⟨g, mem_sphere_zero_iff_norm.2 ng⟩ v
    have : (vec i c) = (phase ⟨g, mem_sphere_zero_iff_norm.2 ng⟩ v).val := funext vc
    rw [this, a, e] at f
    have w0 : ω ≠ 0 := h.ne_zero (by decide)
    have s0 : (scale c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (scale_pos c).ne'
    rcases mul_eq_zero.1 f.symm with f | f
    · exact absurd f (pow_ne_zero _ w0)
    · exact (mul_eq_zero.1 f).resolve_left (pow_ne_zero _ s0)
  have cn : c ≠ 0 := by
    intro z
    rw [z, quad_eq] at q1
    norm_num at q1
  have sl := low_slit h cn b1 b2 lz
  have d0 := Complex.slitPlane_ne_zero sl
  have k0 := inv_ne_zero d0
  have kr : ((c.1 * c.2)⁻¹) ^ (3⁻¹ : ℂ) ≠ 0 := fun e ↦ k0 (by rw [← cube_root (c.1 * c.2)⁻¹, e]; simp)
  obtain ⟨p, pc, pz⟩ := cub_lift (c := c) (z := root (label i) / ((c.1 * c.2)⁻¹) ^ (3⁻¹ : ℂ)) (by
    rw [div_pow, cube_root, root_cube, one_div, inv_inv])
  have cp : clock p = quad c := by rw [← quad_cub, pc]
  have dp : disc p ∈ Complex.slitPlane := by rw [disc, pc]; exact sl
  have qe := quad_eq c
  have mp : p ∈ Dom := by
    refine ⟨?_, Or.inr dp, ?_, ?_⟩
    · rintro rfl
      apply cn
      rw [← pc]
      simp [cub]
    · rw [pc, cp]
      rcases q1.eq_or_lt with z | z <;> nlinarith [norm_nonneg c.1, norm_nonneg c.2, sq_nonneg ‖c.2‖]
    · rw [pc, cp]
      rcases q1.eq_or_lt with z | z <;> nlinarith [norm_nonneg c.1, norm_nonneg c.2, sq_nonneg ‖c.1‖]
  have si : sheet p = i := by
    refine label.injective (root_inj ?_)
    rw [sheet_root (Complex.slitPlane_ne_zero dp), mark, pz, disc, pc, div_mul_cancel₀ _ kr]
  refine ⟨p, mp, by rw [cp]; linarith, ?_⟩
  rw [up_high mp (by rw [cp]; exact q1), highUp, pl_val (mem_quad mp (by rw [cp]; exact q1) _)]
  refine congrArg _ ((qeq _ _).2 ⟨⟨g, mem_sphere_zero_iff_norm.2 ng⟩, Subtype.ext (funext fun j ↦ ?_)⟩)
  change g * v.val j = vec (sheet p) (cub p) j
  rw [si, pc, vc]
lemma plug_zero (h : IsPrimitiveRoot ω 3) (y : Upper) (e : plug h.pow_eq_one y = 0) :
    ∃ p ∈ Dom, 1 / 8 ≤ clock p ∧ up p = y := by
  revert e
  refine cases (P := fun y ↦ plug h.pow_eq_one y = 0 → ∃ p ∈ Dom, 1 / 8 ≤ clock p ∧ up p = y)
    _ _ y (fun s e ↦ zero_left h s e) (fun a ↦ ?_) (fun l t e ↦ ?_)
  · obtain ⟨v, rfl⟩ := FreePlug.quotient.surjective a
    exact zero_right h v
  · rw [← mid_center] at e ⊢
    obtain ⟨i, x⟩ := l
    exact zero_mid h i x t.val e
end Chiral.Generic
namespace Chiral.Generic
open Topology LensTower FreePlug DoubleCyl CapForm GlueCover
open scoped unitInterval ComplexConjugate
def rot (a : ℂ) (p : Pl) : Pl := (a * p.1, a * p.2)
lemma rot_rot (a b : ℂ) (p : Pl) : rot a (rot b p) = rot (a * b) p :=
  Prod.ext (mul_assoc _ _ _).symm (mul_assoc _ _ _).symm
lemma rot_one (p : Pl) : rot 1 p = p := Prod.ext (one_mul _) (one_mul _)
lemma nine_norm {a : ℂ} (h : a ^ 9 = 1) : ‖a‖ = 1 := by
  have := congrArg norm h
  rw [norm_pow, norm_one] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide)).1 this
lemma conj_mul_self {a : ℂ} (h : ‖a‖ = 1) : a * conj a = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]; simp
lemma clock_rot {a : ℂ} (h : ‖a‖ = 1) (p : Pl) : clock (rot a p) = clock p := by
  rw [clock_eq, clock_eq, rot]
  simp [h]
lemma prod_rot {a : ℂ} (h : ‖a‖ = 1) (p : Pl) :
    (rot a p).1 * conj (rot a p).2 = p.1 * conj p.2 := by
  change a * p.1 * conj (a * p.2) = _
  rw [map_mul]
  linear_combination (p.1 * conj p.2) * conj_mul_self h
lemma disc_rot {a : ℂ} (h : ‖a‖ = 1) (p : Pl) : disc (rot a p) = disc p := by
  rw [disc_eq, disc_eq, prod_rot h]
lemma cub_rot {a : ℂ} {g : H} (e : root g = a ^ 3) (p : Pl) :
    cub (rot a p) = (root g * (cub p).1, root g ^ 2 * (cub p).2) := by
  have k : conj a ^ 3 = root g ^ 2 := by
    rw [← root_conj, e, map_pow]
  refine Prod.ext ?_ ?_
  · change (a * p.1) ^ 3 = _ * p.1 ^ 3
    rw [e]; ring
  · change conj (a * p.2) ^ 3 = _ * conj p.2 ^ 3
    rw [map_mul, mul_pow, k]
lemma dir_rot {a : ℂ} {g : H} (e : root g = a ^ 3) {p : Pl} (hp : p ≠ 0) :
    dir (cub (rot a p)) = twist g (dir (cub p)) := by
  have c := clock_pos hp
  have q : cub (rot a p) = at_ (clock p) (twist g (dir (cub p))) := by
    rw [cub_rot e]
    have k := at_dir (cub_ne' hp)
    rw [quad_cub] at k
    conv_lhs => rw [← k]
    refine Prod.ext ?_ ?_
    · simp only [at_, twist_left]; ring
    · simp only [at_, twist_right]; ring
  rw [q, dir_at c]
lemma Dom_rot {a : ℂ} (h : ‖a‖ = 1) {p : Pl} (hp : p ∈ Dom) : rot a p ∈ Dom := by
  obtain ⟨p0, p1, p2, p3⟩ := hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z
    apply p0
    have a0 : a ≠ 0 := by rintro rfl; simp at h
    have z1 := congrArg Prod.fst z
    have z2 := congrArg Prod.snd z
    simp only [rot, Prod.fst_zero, Prod.snd_zero, mul_eq_zero, a0, false_or] at z1 z2
    exact Prod.ext z1 z2
  · rwa [clock_rot h, disc_rot h]
  · rw [clock_rot h]
    simpa [cub, rot, h] using p2
  · rw [clock_rot h]
    simpa [cub, rot, h] using p3
lemma hgt_rot {a : ℂ} (h : ‖a‖ = 1) (p : Pl) : hgt (rot a p) = hgt p := by rw [hgt, clock_rot h, hgt]
lemma lev_rot {a : ℂ} (h : ‖a‖ = 1) (p : Pl) : lev (rot a p) = lev p := by rw [lev, clock_rot h, lev]
lemma mark_rot {a : ℂ} (h : ‖a‖ = 1) (p : Pl) : mark (rot a p) = mark p := by
  rw [mark, prod_rot h, disc_rot h, mark]
lemma core_rot {a : ℂ} (h : ‖a‖ = 1) (p : Pl) : core (rot a p) = core p := by
  rw [core, hgt_rot h, disc_rot h, clock_rot h, core]
lemma zet_rot {a : ℂ} (h : ‖a‖ = 1) (p : Pl) : zet (rot a p) = zet p := by
  rw [zet, prod_rot h, core_rot h, zet]
lemma sheet_rot {a : ℂ} (h : ‖a‖ = 1) {p : Pl} (d : disc p ≠ 0) : sheet (rot a p) = sheet p :=
  sheet_eq (by rwa [disc_rot h]) d (mark_rot h p)
lemma smul_mid (g : H) (i : Fin 3) (x : S3) (t : I) :
    g • mid (seams inner) (seams FreePlug.face) (seam i x, t) =
      mid (seams inner) (seams FreePlug.face) (seam i (twist g x), t) := by
  rcases t.2.1.eq_or_lt with z | l0
  · have : t = 0 := Subtype.ext z.symm
    subst this
    rw [mid_zero, mid_zero]
    exact congrArg (left _ _) (inner_equiv i g x)
  · rcases t.2.2.eq_or_lt with z | l1
    · have : t = 1 := Subtype.ext z
      subst this
      rw [mid_one, mid_one]
      exact congrArg (right _ _) (face_equiv i g x)
    · rw [mid_center (t := ⟨t, l0, l1⟩), mid_center (t := ⟨t, l0, l1⟩)]
      rfl
lemma up_rot {a : ℂ} {g : H} (e : root g = a ^ 3) {p : Pl} (hp : p ∈ Dom) :
    up (rot a p) = g • up p := by
  have h : ‖a‖ = 1 := nine_norm (by rw [show 9 = 3 * 3 from rfl, pow_mul, ← e, root_cube])
  have hr := Dom_rot h hp
  have cr := clock_rot h p
  rcases le_total (clock p) (1 / 4) with l | l
  · rw [up_low l, up_low (cr.trans_le l)]
    refine congrArg (left _ _) (Subtype.ext ?_)
    change (sh (rot a p)).val = (twist g (sh p).val.1, (sh p).val.2.1, (sh p).val.2.2)
    rw [sh_val hr, sh_val hp, dir_rot e hp.1, hgt_rot h, zet_rot h]
  · have d0 := Complex.slitPlane_ne_zero (slit_of hp l)
    rcases le_total (clock p) 1 with k | k
    · rw [up_mid hp l k, up_mid hr (l.trans_eq cr.symm) (cr.trans_le k), tubeUp, tubeUp, smul_mid,
        sheet_rot h d0, dir_rot e hp.1, lev_rot h]
    · have k' : 1 ≤ clock (rot a p) := k.trans_eq cr.symm
      rw [up_high hp k, up_high hr k', highUp, highUp, pl_val (mem_quad hp k _),
        pl_val (mem_quad hr k' _)]
      refine congrArg (right _ _) ?_
      change _ = q (diag g _)
      have sr : scale (cub (rot a p)) = scale (cub p) := by
        rw [scale, scale, quad_cub, quad_cub, cr]
      refine (qeq _ _).2 ⟨rootCircle g ^ (3 - (sheet p).val), Subtype.ext (funext fun j ↦ ?_)⟩
      change (↑(rootCircle g ^ (3 - (sheet p).val)) : ℂ) * (root g ^ j.val * vec (sheet p) (cub p) j) =
        vec (sheet (rot a p)) (cub (rot a p)) j
      rw [Circle.coe_pow, sheet_rot h d0]
      change root g ^ _ * (_ * ((scale (cub p) : ℂ) * ![2, (cub p).1, (cub p).2] (j - sheet p))) =
        (scale (cub (rot a p)) : ℂ) * ![2, (cub (rot a p)).1, (cub (rot a p)).2] (j - sheet p)
      rw [sr, cub_rot e]
      have c3 := root_cube g
      have c4 : root g ^ 4 = root g := by rw [show 4 = 3 + 1 from rfl, pow_succ, c3, one_mul]
      have c5 : root g ^ 5 = root g ^ 2 := by rw [show 5 = 3 + 2 from rfl, pow_add, c3, one_mul]
      generalize sheet p = i
      fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;> simp only [c3, c4, c5] <;> ring
def height : C(Upper, ℝ) :=
  desc (seams inner) (seams FreePlug.face) ⟨fun s : Shell ↦ (2 - (s.val.2.1 : ℝ)) / 8, by fun_prop⟩
    ⟨fun _ ↦ 1, continuous_const⟩ ⟨fun z : Seams × I ↦ (1 + 3 * (z.2 : ℝ)) / 4, by fun_prop⟩
    (fun l ↦ by
      change (1 + 3 * ((0 : I) : ℝ)) / 4 = (2 - ((0 : I) : ℝ)) / 8
      norm_num)
    (fun l ↦ by
      change (1 + 3 * ((1 : I) : ℝ)) / 4 = 1
      norm_num)
lemma height_up {p : Pl} (hp : p ∈ Dom) (l : 1 / 8 ≤ clock p) : height (up p) = min (clock p) 1 := by
  rcases le_total (clock p) (1 / 4) with a | a
  · rw [up_low a, min_eq_left (by linarith)]
    change (2 - ((sh p).val.2.1 : ℝ)) / 8 = _
    rw [sh_val hp]
    change (2 - (hgt p : ℝ)) / 8 = _
    rw [hgt_val l a]
    ring
  · rcases le_total (clock p) 1 with b | b
    · rw [up_mid hp a b, min_eq_left b, tubeUp]
      refine (desc_mid _ _ _ _ _ _ _ _).trans ?_
      change (1 + 3 * (lev p : ℝ)) / 4 = _
      rw [lev_val a b]
      ring
    · rw [up_high hp b, min_eq_right b]
      rfl
lemma cub_eq {p r : Pl} (hp : p ≠ 0) (hr : r ≠ 0) (e : dir (cub p) = dir (cub r))
    (c : clock p = clock r) : cub p = cub r := by
  rw [← at_dir (cub_ne' hp), ← at_dir (cub_ne' hr), e, quad_cub, quad_cub, c]
lemma orbit_of {p r : Pl} (e : cub p = cub r) (f : p.1 * conj p.2 = r.1 * conj r.2) :
    ∃ a : ℂ, a ^ 3 = 1 ∧ r = rot a p := by
  obtain ⟨g, u, v⟩ := cube_orbit r.1 r.2 p.1 p.2 (congrArg Prod.fst e).symm (congrArg Prod.snd e).symm f.symm
  exact ⟨root g, root_cube g, Prod.ext u v⟩
lemma prod_of_mark {p r : Pl} (d : disc p ≠ 0) (m : mark p = mark r) (e : cub p = cub r) :
    p.1 * conj p.2 = r.1 * conj r.2 := by
  have de : disc p = disc r := by rw [disc, e, disc]
  rw [mark, mark, ← de] at m
  refine mul_right_cancel₀ (fun z ↦ inv_ne_zero d ?_) m
  rw [← cube_root (disc p)⁻¹, z]
  simp
lemma mark_of_sheet {p r : Pl} (d : disc p ≠ 0) (d' : disc r ≠ 0) (e : sheet p = sheet r) :
    mark p = mark r := by rw [← sheet_root d, ← sheet_root d', e]
lemma up_fib {p r : Pl} (hp : p ∈ Dom) (hr : r ∈ Dom) (lp : 1 / 8 ≤ clock p) (lr : 1 / 8 ≤ clock r)
    (e : up p = up r) : (∃ a : ℂ, a ^ 3 = 1 ∧ r = rot a p) ∨
      1 ≤ clock p ∧ 1 ≤ clock r ∧ sheet p ≠ sheet r ∧
        ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ j, vec (sheet r) (cub r) j = u * vec (sheet p) (cub p) j := by
  have he := congrArg height e
  rw [height_up hp lp, height_up hr lr] at he
  rcases le_or_gt 1 (clock p) with k | k
  · have k' : 1 ≤ clock r := by
      rw [min_eq_right k] at he
      exact he.trans_le (min_le_left _ _)
    have dp := Complex.slitPlane_ne_zero (slit_of hp (by linarith))
    have dr := Complex.slitPlane_ne_zero (slit_of hr (by linarith))
    rw [up_high hp k, up_high hr k', highUp, highUp, pl_val (mem_quad hp k _),
      pl_val (mem_quad hr k' _)] at e
    obtain ⟨u, hu⟩ := (qeq _ _).1 (Sum.inl.inj (Sum.inr.inj e)).symm
    have hu' : ∀ j, vec (sheet r) (cub r) j = (u : ℂ) * vec (sheet p) (cub p) j := fun j ↦
      (congrFun (congrArg Subtype.val hu) j).symm
    by_cases s : sheet p = sheet r
    · left
      rw [← s] at hu'
      have ce : cub p = cub r :=
        (deproject_line (i := sheet p) (v := vec (sheet p) (cub p)) (a := 1)
          (c := cub p) (fun j ↦ (one_mul _).symm)).trans (deproject_line hu').symm
      exact orbit_of ce (prod_of_mark dp (mark_of_sheet dp dr s) ce)
    · exact Or.inr ⟨k, k', s, u, u.norm_coe, hu'⟩
  · left
    have k' : clock r < 1 := by
      rw [min_eq_left k.le] at he
      by_contra z
      rw [min_eq_right (not_lt.1 z)] at he
      linarith
    rw [min_eq_left k.le, min_eq_left k'.le] at he
    rcases le_or_gt (clock p) (1 / 4) with l | l
    · rw [up_low l, up_low (he ▸ l)] at e
      have e' := congrArg Subtype.val (Sum.inl.inj e)
      rw [sh_val hp, sh_val hr] at e'
      have ce := cub_eq hp.1 hr.1 (congrArg Prod.fst e') he
      refine orbit_of ce ?_
      have z : zet p = zet r := congrArg (fun x ↦ x.2.2) e'
      have co : core p = core r := by rw [core, core, disc, disc, ce, he, hgt, hgt, he]
      rw [zet, zet, ← co] at z
      refine mul_right_cancel₀ (fun w ↦ Complex.slitPlane_ne_zero (core_slit hp) ?_) z
      rw [← cube_root (core p), w]
      simp
    · have l' : 1 / 4 < clock r := he ▸ l
      have dp := Complex.slitPlane_ne_zero (slit_of hp l.le)
      have dr := Complex.slitPlane_ne_zero (slit_of hr l'.le)
      have jp : 0 < lev p ∧ lev p < 1 := by
        constructor
        · rw [← Subtype.coe_lt_coe, lev_val l.le k.le, Set.Icc.coe_zero]; linarith
        · rw [← Subtype.coe_lt_coe, lev_val l.le k.le, Set.Icc.coe_one]; linarith
      have jr : 0 < lev r ∧ lev r < 1 := by
        constructor
        · rw [← Subtype.coe_lt_coe, lev_val l'.le k'.le, Set.Icc.coe_zero]; linarith
        · rw [← Subtype.coe_lt_coe, lev_val l'.le k'.le, Set.Icc.coe_one]; linarith
      rw [up_mid hp l.le k.le, up_mid hr l'.le k'.le, tubeUp, tubeUp,
        mid_center (t := ⟨lev p, jp⟩), mid_center (t := ⟨lev r, jr⟩)] at e
      have e' := Sum.inr.inj (Sum.inr.inj e)
      have ce := cub_eq hp.1 hr.1 (congrArg (fun x ↦ x.1.2) e') he
      exact orbit_of ce (prod_of_mark dp (mark_of_sheet dp dr (congrArg (fun x ↦ x.1.1) e')) ce)
def pos (p : Pl) : I := Set.projIcc 0 1 zero_le_one (8 * clock p)
lemma pos_cont : Continuous pos := continuous_projIcc.comp (continuous_const.mul clock_cont)
lemma pos_val {p : Pl} (a : 0 ≤ clock p) (b : clock p ≤ 1 / 8) : (pos p : ℝ) = 8 * clock p := by
  rw [pos, Set.projIcc_of_mem zero_le_one (x := 8 * clock p) ⟨by linarith, by linarith⟩]
lemma six_root {s : ℝ} (h : s ^ 6 = 8) : s ^ 2 = 2 := by
  have : (s ^ 2) ^ 3 = 2 ^ 3 := by rw [← pow_mul, h]; norm_num
  exact (pow_left_inj₀ (sq_nonneg s) (by norm_num) (by decide)).1 this
lemma up_rim {p : Pl} (hp : p ∈ Dom) (l : clock p = 1 / 8) : up p = rim (q3 (dir p)) := by
  have lp := len_pos hp.1
  have ln : (len p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 lp.ne'
  set s : ℝ := factor (dir p) * (len p)⁻¹ with hs
  have s0 : 0 < s := mul_pos (factor_pos _) (inv_pos.2 lp)
  have c0 : co (dir p) 0 = (s : ℂ) * p.1 := by
    rw [co_coord, dir_zero hp.1, hs]; push_cast; ring
  have c1 : co (dir p) 1 = (s : ℂ) * p.2 := by
    rw [co_coord, dir_one hp.1, hs]; push_cast; ring
  have s6 : s ^ 6 = 8 := by
    have := sextic_co (dir p)
    rw [sextic, c0, c1] at this
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos s0, mul_pow] at this
    rw [← mul_add, ← clock_eq, l] at this
    linarith
  have s2 := six_root s6
  have cp := cub_ne' hp.1
  have ls : (len (cub p))⁻¹ = s ^ 3 := by
    have h1 : len (cub p) ^ 2 = 1 / 8 := by rw [len, Real.sq_sqrt (quad_pos cp).le, quad_cub, l]
    have h2 : ((len (cub p))⁻¹) ^ 2 = (s ^ 3) ^ 2 := by
      rw [inv_pow, h1, ← pow_mul, s6]; norm_num
    exact (pow_left_inj₀ (inv_pos.2 (len_pos cp)).le (pow_pos s0 3).le two_ne_zero).1 h2
  rw [up_low (by rw [l]; norm_num)]
  refine congrArg (left _ _) (Subtype.ext ?_)
  have hh : hgt p = 1 := by
    apply Subtype.ext
    rw [hgt_val l.ge (by rw [l]; norm_num), l]
    norm_num
  rw [sh_val hp, hh]
  change _ = (cubicPair (dir p), (1 : I), co (dir p) 0 * conj (co (dir p) 1))
  refine Prod.ext (s3_eq ?_ ?_) (Prod.ext rfl ?_)
  · change _ = (co (dir p) 0) ^ 3
    rw [dir_zero cp, c0, ← Complex.ofReal_inv, ls, cub]
    push_cast
    ring
  · change _ = (conj (co (dir p) 1)) ^ 3
    rw [dir_one cp, c1, ← Complex.ofReal_inv, ls, cub, map_mul, Complex.conj_ofReal]
    push_cast
    ring
  · change zet p = _
    have k : core p = ((8 : ℝ) : ℂ) := by
      rw [core, cutoff_high (by rw [l]; norm_num), l]
      push_cast
      norm_num
    have r : core p ^ (3⁻¹ : ℂ) = ((s ^ 2 : ℝ) : ℂ) := by
      rw [k, s2, show (3⁻¹ : ℂ) = ((3⁻¹ : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (by norm_num)]
      congr 1
      rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [zet, r, c0, c1, map_mul, Complex.conj_ofReal]
    push_cast
    ring
lemma near_dom {p : Pl} (h : p ≠ 0) (l : clock p ≤ 1 / 8) : p ∈ Dom := by
  have q := quad_cub p
  rw [quad_eq] at q
  have c := clock_pos h
  have a := sq_nonneg ‖(cub p).1‖
  have b := sq_nonneg ‖(cub p).2‖
  exact ⟨h, Or.inl (by linarith), by linarith, by linarith⟩
section Glue
variable {T W A Λ : Type} [TopologicalSpace T] [TopologicalSpace W] [TopologicalSpace A]
  [TopologicalSpace Λ] (e : C(Fin 2 × Λ, T)) (r : C(Λ, A)) (k : S3 → Λ) (d : Upper → A)
def big (i : Fin 2) (p : Pl) : D e (two r) :=
  if clock p ≤ 1 / 8 then mid e (two r) ((i, k (dir p)), pos p) else right e (two r) (i, d (up p))
variable (hr : ∀ x, r (k x) = d (rim (q3 x)))
lemma big_low {i : Fin 2} {p : Pl} (l : clock p ≤ 1 / 8) :
    big e r k d i p = mid e (two r) ((i, k (dir p)), pos p) := ite_eq_left l
include hr in
lemma big_high {i : Fin 2} {p : Pl} (hp : p ∈ Dom) (l : 1 / 8 ≤ clock p) :
    big e r k d i p = right e (two r) (i, d (up p)) := by
  rcases l.eq_or_lt with l | l
  · rw [big_low e r k d l.ge]
    have : pos p = 1 := by
      apply Subtype.ext
      rw [pos_val (by rw [← l]; norm_num) l.ge, ← l]
      norm_num
    rw [this, mid_one, two_apply, hr, up_rim hp l.symm]
  · rw [big, ite_eq_right (not_le.2 l)]
include hr in
lemma big_cont (hk : Continuous k) (hd : Continuous d) (i : Fin 2) :
    ContinuousOn (big e r k d i) Dom := by
  have c : Continuous fun p : Dom ↦ clock p.val := clock_cont.comp continuous_subtypeVal
  have a : ContinuousOn (big e r k d i) (Dom ∩ {p | clock p ≤ 1 / 8}) := by
    have dc : ContinuousOn (fun p ↦ k (dir p)) Dom :=
      hk.comp_continuousOn (dir_cont.mono fun p hp ↦ hp.1)
    have : ContinuousOn (fun p ↦ mid e (two r) ((i, k (dir p)), pos p)) Dom :=
      (mid_cont _ _).comp_continuousOn ((continuousOn_const.prodMk dc).prodMk pos_cont.continuousOn)
    exact (this.mono Set.inter_subset_left).congr fun p hp ↦ big_low e r k d hp.2
  have b : ContinuousOn (big e r k d i) (Dom ∩ {p | 1 / 8 ≤ clock p}) := by
    have : ContinuousOn (fun p ↦ right e (two r) (i, d (up p))) Dom :=
      (right_cont _ _).comp_continuousOn (continuousOn_const.prodMk (hd.comp_continuousOn up_cont))
    exact (this.mono Set.inter_subset_left).congr fun p hp ↦ big_high e r k d hr hp.1 hp.2
  rw [continuousOn_iff_continuous_domRestrict, ← continuousOn_univ]
  have a' : ContinuousOn (Dom.domRestrict (big e r k d i)) {p | clock p.val ≤ 1 / 8} :=
    a.comp continuous_subtypeVal.continuousOn fun p hp ↦ ⟨p.2, hp⟩
  have b' : ContinuousOn (Dom.domRestrict (big e r k d i)) {p | 1 / 8 ≤ clock p.val} :=
    b.comp continuous_subtypeVal.continuousOn fun p hp ↦ ⟨p.2, hp⟩
  exact (a'.union_of_isClosed b' (isClosed_le c continuous_const)
    (isClosed_le continuous_const c)).mono fun p _ ↦ le_total (clock p.val) (1 / 8)
include hr in
lemma big_fib {i j : Fin 2} {p s : Pl} (hp : p ∈ Dom) (hs : s ∈ Dom)
    (h : big e r k d i p = big e r k d j s) :
    i = j ∧ (clock p < 1 / 8 ∧ clock s = clock p ∧ k (dir p) = k (dir s) ∨
      1 / 8 ≤ clock p ∧ 1 / 8 ≤ clock s ∧ d (up p) = d (up s)) := by
  have cp := clock_pos hp.1
  have cs := clock_pos hs.1
  have key {p : Pl} (c : 0 < clock p) (l : clock p < 1 / 8) : 0 < pos p ∧ pos p < 1 := by
    constructor
    · rw [← Subtype.coe_lt_coe, pos_val c.le l.le, Set.Icc.coe_zero]; linarith
    · rw [← Subtype.coe_lt_coe, pos_val c.le l.le, Set.Icc.coe_one]; linarith
  rcases lt_or_ge (clock p) (1 / 8) with l | l <;> rcases lt_or_ge (clock s) (1 / 8) with m | m
  · rw [big_low e r k d l.le, big_low e r k d m.le, mid_center (t := ⟨pos p, key cp l⟩),
      mid_center (t := ⟨pos s, key cs m⟩)] at h
    have h' := Sum.inr.inj (Sum.inr.inj h)
    refine ⟨congrArg (fun x ↦ x.1.1) h', Or.inl ⟨l, ?_, congrArg (fun x ↦ x.1.2) h'⟩⟩
    have := congrArg (fun x ↦ (x.2.val : ℝ)) h'
    change (pos p : ℝ) = pos s at this
    rw [pos_val cp.le l.le, pos_val cs.le m.le] at this
    linarith
  · rw [big_low e r k d l.le, big_high e r k d hr hs m, mid_center (t := ⟨pos p, key cp l⟩)] at h
    exact absurd (Sum.inr.inj h) Sum.inr_ne_inl
  · rw [big_low e r k d m.le, big_high e r k d hr hp l, mid_center (t := ⟨pos s, key cs m⟩)] at h
    exact absurd (Sum.inr.inj h) Sum.inl_ne_inr
  · rw [big_high e r k d hr hp l, big_high e r k d hr hs m] at h
    have h' := Sum.inl.inj (Sum.inr.inj h)
    exact ⟨congrArg Prod.fst h', Or.inr ⟨l, m, congrArg Prod.snd h'⟩⟩
end Glue
def Far (p r : Pl) : Prop := 1 ≤ clock p ∧ 1 ≤ clock r ∧ sheet p ≠ sheet r ∧
  ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ j, vec (sheet r) (cub r) j = u * vec (sheet p) (cub p) j
lemma vec_small {p : Pl} (hp : p ∈ Dom) {i j : Fin 3} (h : j ≠ i) : ‖vec i (cub p) j‖ < 2 := by
  have s := scale_sq (cub p)
  have p0 := scale_pos (cub p)
  rw [quad_cub] at s
  have n (x : ℂ) (hx : 5 * ‖x‖ ^ 2 < 4 * (4 + clock p)) : ‖(scale (cub p) : ℂ) * x‖ < 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos p0]
    refine abs_lt_of_sq_lt_sq' ?_ (by norm_num) |>.2
    rw [mul_pow]
    have := mul_lt_mul_of_pos_left hx (pow_pos p0 2)
    nlinarith
  revert h
  refine three (P := fun j ↦ j ≠ i → ‖vec i (cub p) j‖ < 2) i (fun h ↦ absurd rfl h) (fun _ ↦ ?_)
    (fun _ ↦ ?_) j
  · rw [vec_fst]; exact n _ hp.2.2.1
  · rw [vec_snd]; exact n _ hp.2.2.2
lemma one_lt_of_vec {i j : Fin 3} {c : Pl} {p : Pl} {u : ℂ} (hp : p ∈ Dom) (hu : ‖u‖ = 1)
    (h : j ≠ i) (e : vec i (cub p) j = u * vec j c j) : 1 < quad c := by
  have a := vec_small hp h
  rw [e, norm_mul, hu, one_mul, vec_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (scale_pos c), Complex.norm_ofNat] at a
  have s := scale_sq c
  have b := scale_pos c
  have q := quad_nonneg c
  by_contra k
  have : scale c ^ 2 < 1 := by nlinarith
  nlinarith
lemma Far.one_lt {p r : Pl} (hp : p ∈ Dom) (hr : r ∈ Dom) (h : Far p r) :
    1 < clock p ∧ 1 < clock r := by
  obtain ⟨-, -, s, u, hu, e⟩ := h
  have u0 : u ≠ 0 := by rintro rfl; simp at hu
  constructor
  · rw [← quad_cub]
    exact one_lt_of_vec hr hu s (e (sheet p))
  · rw [← quad_cub]
    refine one_lt_of_vec (u := u⁻¹) hp (by rw [norm_inv, hu, inv_one]) s.symm ?_
    rw [e, inv_mul_cancel_left₀ u0]
lemma Far.cub {p r : Pl} (h : Far p r) :
    ∃ T : Pl → Pl, Chiral.Generic.cub r = T (Chiral.Generic.cub p) ∧ ContDiffAt ℝ 1 T (Chiral.Generic.cub p) ∧
      ∀ᶠ c in 𝓝 (Chiral.Generic.cub p), ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ j, vec (sheet r) (T c) j = u * vec (sheet p) c j := by
  obtain ⟨-, -, -, a, -, e⟩ := h
  have n := vec_axis (sheet r) (Chiral.Generic.cub r)
  rw [e] at n
  have n' := right_ne_zero_of_mul n
  have d (j) : ContDiff ℝ 1 (fun c ↦ vec (sheet p) c j) :=  (contDiff_apply ℝ (fun _ => ℂ) j (n := 1)).comp (vec_smooth (sheet p))
  refine ⟨deproject (sheet r) ∘ vec (sheet p), deproject_line e, ?_, ?_⟩
  · have m (j) : ContDiffAt ℝ 1 (fun c ↦ 2 * vec (sheet p) c j / vec (sheet p) c (sheet r))
          (Chiral.Generic.cub p) := by
      simp only [div_eq_mul_inv]
      exact (contDiffAt_const.mul (d j).contDiffAt).mul ((d (sheet r)).contDiffAt.inv n')
    exact (m _).prodMk (m _)
  · filter_upwards [(d (sheet r)).continuous.continuousAt.eventually_ne n'] with c hc
    exact vec_deproject hc (vec_sq _ c)
end Chiral.Generic
namespace Chiral.Generic
open Topology LensTower FreePlug DoubleCyl CapForm GlueCover Chiral.Cap Chiral.Carrier
open scoped unitInterval ComplexConjugate
lemma nine_mem {a : ℂ} (h : a ^ 9 = 1) : ∃ g : G, (g.val : ℂ) = a := by
  have a0 : a ≠ 0 := by rintro rfl; norm_num at h
  exact ⟨⟨Units.mk0 a a0, (mem_rootsOfUnity' _ _).2 h⟩, rfl⟩
lemma spot_smul (g : G) (x : S3) : spot (g • x) = rot g.val (spot x) := rfl
lemma dir_smul {p : Pl} (hp : p ≠ 0) (g : G) : dir (rot g.val p) = g • dir p := by
  have h : rot g.val p ≠ 0 := smul_ne_zero (Units.ne_zero g.val) hp
  apply spot_inj
  rw [spot_smul, spot_dir hp, spot_dir h]
  exact unit_turn (LensBranch.root_pow g) p
lemma q9_rot {a : ℂ} (h : a ^ 9 = 1) {p : Pl} (hp : p ≠ 0) : q9 (dir (rot a p)) = q9 (dir p) := by
  obtain ⟨g, rfl⟩ := nine_mem h
  rw [dir_smul hp]
  exact Quotient.sound ⟨g, rfl⟩
lemma clock_real (r : ℝ) (p : Pl) : clock (r • p) = r ^ 6 * clock p := by
  rw [clock_eq, clock_eq]
  simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, mul_pow, Real.norm_eq_abs]
  rw [show |r| ^ 6 = r ^ 6 by rw [show 6 = 2 * 3 from rfl, pow_mul, sq_abs, ← pow_mul]]
  ring
lemma dir_det {p s : Pl} (hp : p ≠ 0) (hs : s ≠ 0) (c : clock p = clock s) (d : dir p = dir s) :
    p = s := by
  obtain ⟨r, hr, rfl⟩ := dir_eq hp hs d
  rw [clock_real] at c
  have q : r ^ 6 = 1 := mul_right_cancel₀ (clock_pos hp).ne' (by rw [← c, one_mul])
  rw [(pow_eq_one_iff_of_nonneg hr.le (by decide)).1 q, one_smul]
lemma q9_eq {p s : Pl} (hp : p ≠ 0) (hs : s ≠ 0) (c : clock s = clock p)
    (e : q9 (dir p) = q9 (dir s)) : ∃ a : ℂ, a ^ 9 = 1 ∧ s = rot a p := by
  obtain ⟨g, hg⟩ := (show ∃ g : G, g • dir p = dir s from Quotient.exact e.symm)
  have n : ‖((g.val : ℂˣ) : ℂ)‖ = 1 := nine_norm (LensBranch.root_pow g)
  refine ⟨g.val, LensBranch.root_pow g, dir_det hs ?_ ?_ ?_⟩
  · intro z
    have g0 : ((g.val : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
    have z1 := congrArg Prod.fst z
    have z2 := congrArg Prod.snd z
    simp only [rot, Prod.fst_zero, Prod.snd_zero, mul_eq_zero, g0, false_or] at z1 z2
    exact hp (Prod.ext z1 z2)
  · rw [clock_rot n, c]
  · rw [dir_smul hp, hg]
lemma cube_nine {a : ℂ} (h : a ^ 9 = 1) : ∃ g : H, root g = a ^ 3 :=
  cube_lift _ (by rw [← pow_mul]; exact h)
lemma pi_rot {a : ℂ} (h : a ^ 9 = 1) {p : Pl} (hp : p ∈ Dom) :
    FreePlug.π (up (rot a p)) = FreePlug.π (up p) := by
  obtain ⟨g, hg⟩ := cube_nine h
  rw [up_rot hg hp]
  exact quot_smul H (seams inner) (seams FreePlug.face) g (up p)
section Low
variable {W : Type} [TopologicalSpace W] (b : C(Fin 2 × L9, W))
def low9 (i : Fin 2) (p : Pl) : D b (two lowRim) := big b lowRim q9 FreePlug.π i p
lemma low_rim (x : S3) : lowRim (q9 x) = FreePlug.π (rim (q3 x)) := rfl
lemma low9_cont (i : Fin 2) : ContinuousOn (low9 b i) Dom :=
  big_cont b lowRim q9 _ low_rim covering9.toIsQuotientMap.continuous FreePlug.π.continuous i
lemma low9_rot {a : ℂ} (h : a ^ 9 = 1) (i : Fin 2) {p : Pl} (hp : p ∈ Dom) :
    low9 b i (rot a p) = low9 b i p := by
  have c := clock_rot (nine_norm h) p
  unfold low9
  rcases le_total (clock p) (1 / 8) with l | l
  · rw [big_low _ _ _ _ l, big_low _ _ _ _ (c.trans_le l), q9_rot h hp.1, pos, pos, c]
  · rw [big_high _ _ _ _ low_rim hp l, big_high _ _ _ _ low_rim (Dom_rot (nine_norm h) hp)
      (l.trans_eq c.symm), pi_rot h hp]
lemma low9_fib {i j : Fin 2} {p s : Pl} (hp : p ∈ Dom) (hs : s ∈ Dom)
    (h : low9 b i p = low9 b j s) :
    i = j ∧ ∃ a : ℂ, a ^ 9 = 1 ∧ (s = rot a p ∨ Far (rot a p) s) := by
  obtain ⟨e, h⟩ := big_fib b lowRim q9 _ low_rim hp hs h
  refine ⟨e, ?_⟩
  rcases h with ⟨-, c, h⟩ | ⟨l, m, h⟩
  · obtain ⟨a, ha, h⟩ := q9_eq hp.1 hs.1 c h
    exact ⟨a, ha, Or.inl h⟩
  · obtain ⟨g, hg⟩ := (quot_eq H (seams inner) (seams FreePlug.face) _ _).1 h
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (root g) (by decide : 0 < 3)
    have a9 : a ^ 9 = 1 := by rw [show 9 = 3 * 3 from rfl, pow_mul, ha, root_cube]
    have n := nine_norm a9
    rw [← up_rot ha.symm hp] at hg
    rcases up_fib (Dom_rot n hp) hs (l.trans_eq (clock_rot n p).symm) m hg with ⟨c, hc, e⟩ | f
    · refine ⟨c * a, ?_, Or.inl (by rw [e, rot_rot])⟩
      rw [mul_pow, a9, show 9 = 3 * 3 from rfl, pow_mul, hc]; norm_num
    · exact ⟨a, a9, Or.inr f⟩
def Caps (q : Pl → D b (two lowRim)) (u : Pl) : Prop := ∃ i, q = low9 b i ∧ u ∈ Dom
lemma rot_smooth (a : ℂ) : ContDiff ℝ 1 (rot a) := by
  unfold rot
  fun_prop
lemma far_near {p r : Pl} (hp : p ∈ Dom) (hr : r ∈ Dom) (f : Far p r) (i : Fin 2) :
    ∃ g : Pl → Pl, ContDiffAt ℝ 1 g p ∧ g p = r ∧ ∀ᶠ x in 𝓝 p, low9 b i (g x) = low9 b i x := by
  obtain ⟨T, eT, sT, nT⟩ := f.cub
  obtain ⟨cp, cr⟩ := f.one_lt hp hr
  have dp := slit_of hp (by linarith)
  have dr := slit_of hr (by linarith)
  have d0 := Complex.slitPlane_ne_zero dr
  have r1 : r.1 ≠ 0 := fun z ↦ d0 (by rw [disc_eq, z]; simp)
  have r2 : r.2 ≠ 0 := fun z ↦ d0 (by rw [disc_eq, z]; simp)
  have bij : Function.Bijective (dcub r) :=
    ⟨(injective_iff_map_eq_zero _).2 fun d hd ↦ dcub_inj r1 r2 hd, dcub_onto r1 r2⟩
  let L : Pl ≃L[ℝ] Pl := (LinearEquiv.ofBijective (dcub r).toLinearMap bij).toContinuousLinearEquiv
  have hL : HasFDerivAt cub (L : Pl →L[ℝ] Pl) r := by
    have : (L : Pl →L[ℝ] Pl) = dcub r := ContinuousLinearMap.ext fun _ ↦ rfl
    rw [this]; exact cub_deriv r
  have sm : ContDiffAt ℝ 1 cub r := (cub_smooth.of_le (by norm_num)).contDiffAt
  let E := sm.toOpenPartialHomeomorph cub hL (by norm_num)
  have es : r ∈ E.source := sm.mem_toOpenPartialHomeomorph_source hL (by norm_num)
  have ec : ∀ x, E x = cub x := fun x ↦ rfl
  have et : cub r ∈ E.target := E.map_source es
  have si : ContDiffAt ℝ 1 E.symm (cub r) := sm.to_localInverse hL (by norm_num)
  have back : E.symm (cub r) = r := E.left_inv es
  have sg : ContDiffAt ℝ 1 (fun x ↦ E.symm (T (cub x))) p := by
    refine ContDiffAt.comp p (g := E.symm) (f := fun x ↦ T (cub x)) ?_ ?_
    · rw [← eT]; exact si
    · exact ContDiffAt.comp p (g := T) sT (cub_smooth.of_le (by norm_num)).contDiffAt
  have gp : E.symm (T (cub p)) = r := by rw [← eT, back]
  refine ⟨fun x ↦ E.symm (T (cub x)), sg, gp, ?_⟩
  have tc : Filter.Tendsto (fun x ↦ T (cub x)) (𝓝 p) (𝓝 (cub r)) := by
    rw [eT]
    exact (ContDiffAt.comp p (g := T) sT (cub_smooth.of_le (by norm_num)).contDiffAt).continuousAt
  have gc : Filter.Tendsto (fun x ↦ E.symm (T (cub x))) (𝓝 p) (𝓝 r) := by
    have := sg.continuousAt
    rwa [ContinuousAt, gp] at this
  filter_upwards [Dom.open.mem_nhds hp, (isOpen_lt (continuous_const (y := (1 : ℝ))) clock_cont).mem_nhds cp,
    sheet_near dp, gc.eventually (Dom.open.mem_nhds hr),
    gc.eventually ((isOpen_lt (continuous_const (y := (1 : ℝ))) clock_cont).mem_nhds (x := r) cr), gc.eventually (sheet_near dr),
    tc.eventually (E.open_target.mem_nhds et), cub_cont.continuousAt.eventually nT]
    with x x1 x2 x3 x4 x5 x6 x7 ⟨u, hu, x8⟩
  have l : 1 ≤ clock x := le_of_lt x2
  have m : 1 ≤ clock (E.symm (T (cub x))) := le_of_lt x5
  unfold low9
  rw [big_high _ _ _ _ low_rim x1 (by linarith), big_high _ _ _ _ low_rim x4 (by linarith),
    up_high x1 l, up_high x4 m, highUp, highUp, pl_val (mem_quad x1 l _), pl_val (mem_quad x4 m _)]
  refine congrArg (fun v ↦ right b (two lowRim) (i, FreePlug.π (right _ _ v)))
    ((qeq _ _).2 ⟨⟨u, mem_sphere_zero_iff_norm.2 hu⟩, Subtype.ext (funext fun j ↦ ?_)⟩)
  change u * vec (sheet x) (cub x) j = vec (sheet (E.symm (T (cub x)))) (cub (E.symm (T (cub x)))) j
  have back' : cub (E.symm (T (cub x))) = T (cub x) := E.right_inv x7
  rw [back', x6, x3, x8]
lemma Caps.join {q q' : Pl → D b (two lowRim)} {u u' : Pl} (h : Caps b q u) (h' : Caps b q' u')
    (e : q u = q' u') : ∃ g : Pl → Pl, ContDiffAt ℝ 1 g u ∧ g u = u' ∧ ∀ᶠ x in 𝓝 u, q' (g x) = q x := by
  obtain ⟨i, rfl, hu⟩ := h
  obtain ⟨j, rfl, hu'⟩ := h'
  obtain ⟨rfl, a, ha, f⟩ := low9_fib b hu hu' e
  have n := Dom.open.mem_nhds hu
  rcases f with rfl | f
  · refine ⟨rot a, (rot_smooth a).contDiffAt, rfl, ?_⟩
    filter_upwards [n] with x hx
    exact low9_rot b ha i hx
  · have hr := Dom_rot (nine_norm ha) hu
    obtain ⟨g, sg, gr, ng⟩ := far_near b hr hu' f i
    refine ⟨g ∘ rot a, sg.comp u (rot_smooth a).contDiffAt, gr, ?_⟩
    filter_upwards [n, (rot_smooth a).continuous.continuousAt.eventually ng] with x hx k
    exact k.trans (low9_rot b ha i hx)
end Low
end Chiral.Generic
namespace Chiral.Generic
open Topology LensTower FreePlug CapForm Chiral.Carrier
open scoped ComplexConjugate
lemma nine_eq {p s : Pl} (hp : p ≠ 0) (hs : s ≠ 0) (e : q9 (dir p) = q9 (dir s)) :
    ∃ (a : ℂ) (r : ℝ), a ^ 9 = 1 ∧ 0 < r ∧ s = r • rot a p := by
  obtain ⟨g, hg⟩ := (show ∃ g : G, g • dir p = dir s from Quotient.exact e.symm)
  rw [← dir_smul hp] at hg
  have n : rot (g.val : ℂˣ) p ≠ 0 := by
    intro z
    have := clock_rot (nine_norm (LensBranch.root_pow g)) p
    rw [z] at this
    exact (clock_pos hp).ne' (this.symm.trans (by simp [clock]))
  obtain ⟨r, hr, h⟩ := dir_eq n hs hg
  exact ⟨_, r, LensBranch.root_pow g, hr, h⟩
end Chiral.Generic
namespace Chiral.Generic
open Topology LensTower FreePlug DoubleCyl CapForm GlueCover Chiral.Cap Chiral.Carrier
open scoped unitInterval ComplexConjugate
abbrev E4 := EuclideanSpace ℝ (Fin 4)
lemma nine_finite : {a : ℂ | a ^ 9 = 1 ∧ a ≠ 1}.Finite := by
  refine (Polynomial.nthRootsFinset 9 (1 : ℂ)).finite_toSet.subset fun a h ↦ ?_
  exact (Polynomial.mem_nthRootsFinset (by decide) 1).2 h.1
lemma rot_ne {a : ℂ} (h : a ≠ 1) {p : Pl} (hp : p ≠ 0) : rot a p ≠ p := by
  exact fun e ↦ h (smul_left_injective ℂ hp (show a • p = (1 : ℂ) • p by rw [one_smul]; exact e))
variable {W : Type} [TopologicalSpace W] (b : C(Fin 2 × L9, W))
lemma low9_inj (i : Fin 2) {p : Pl} (hp : p ∈ Dom) :
    ∃ U, IsOpen U ∧ p ∈ U ∧ U ⊆ Dom ∧ Set.InjOn (low9 b i) U := by
  have a : ∀ᶠ x : Pl × Pl in 𝓝 (p, p), ∀ a ∈ {a : ℂ | a ^ 9 = 1 ∧ a ≠ 1}, rot a x.1 ≠ x.2 := by
    rw [Filter.eventually_all_finite nine_finite]
    intro a ha
    have c : Continuous fun x : Pl × Pl ↦ rot a x.1 :=
      (rot_smooth a).continuous.comp continuous_fst
    exact (isOpen_ne_fun c continuous_snd).mem_nhds (rot_ne ha.2 hp.1)
  have s : ∀ᶠ x : Pl in 𝓝 p, clock x < 1 ∨ (disc x ≠ 0 ∧ sheet x = sheet p) := by
    rcases hp.2.1 with l | l
    · filter_upwards [(isOpen_lt clock_cont continuous_const).mem_nhds
        (show clock p < 1 by linarith)] with x hx using Or.inl hx
    · filter_upwards [sheet_near l, (Complex.isOpen_slitPlane.preimage disc_cont).mem_nhds l] with x hx hd
      exact Or.inr ⟨Complex.slitPlane_ne_zero hd, hx⟩
  rw [nhds_prod_eq] at a
  obtain ⟨S, hS, a⟩ := Filter.eventually_prod_self_iff'.1 a
  obtain ⟨U, hU, oU, pU⟩ := mem_nhds_iff.1 (Filter.inter_mem (Filter.inter_mem hS s) (Dom.open.mem_nhds hp))
  refine ⟨U, oU, pU, fun x hx ↦ (hU hx).2, fun x hx y hy e ↦ ?_⟩
  obtain ⟨⟨xS, xs⟩, xD⟩ := hU hx
  obtain ⟨⟨yS, ys⟩, yD⟩ := hU hy
  obtain ⟨-, c, hc, f⟩ := low9_fib b xD yD e
  rcases f with f | ⟨f1, f2, f3, -⟩
  · by_cases c1 : c = 1
    · rw [f, c1, rot_one]
    · exact absurd f.symm (a x xS y yS c ⟨hc, c1⟩)
  · have n := nine_norm hc
    rw [clock_rot n] at f1
    rcases xs with xs | xs
    · exact absurd f1 (not_le.2 xs)
    · rcases ys with ys | ys
      · exact absurd f2 (not_le.2 ys)
      · rw [sheet_rot n xs.1, xs.2, ys.2] at f3
        exact absurd rfl f3
end Chiral.Generic
namespace Chiral.Generic
open Topology LensTower FreePlug DoubleCyl CapForm GlueCover Chiral.Cap Chiral.Carrier
open scoped unitInterval ComplexConjugate
def place (x : S3) (t : ℝ) : Pl := (factor x * (t / 8) ^ (6⁻¹ : ℝ)) • spot x
lemma place_cont : Continuous fun p : S3 × ℝ ↦ place p.1 p.2 := by
  unfold place
  refine ((factor_cont.comp continuous_fst).mul ?_).smul (spot_cont.comp continuous_fst)
  exact (continuous_snd.div_const 8).rpow_const fun _ ↦ Or.inr (by norm_num)
lemma clock_spot (x : S3) : clock (spot x) = sextic x.val := clock_eq _
lemma clock_place (x : S3) {t : ℝ} (ht : 0 ≤ t) : clock (place x t) = t / 8 := by
  rw [place, clock_real, clock_spot, mul_pow]
  have h : ((t / 8) ^ (6⁻¹ : ℝ)) ^ 6 = t / 8 := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  rw [h]
  linear_combination (t / 8) * factor_pow x
lemma place_scale (x : S3) {t : ℝ} (ht : 0 < t) : 0 < factor x * (t / 8) ^ (6⁻¹ : ℝ) :=
  mul_pos (factor_pos x) (Real.rpow_pos_of_pos (by positivity) _)
lemma place_ne (x : S3) {t : ℝ} (ht : 0 < t) : place x t ≠ 0 :=
  smul_ne_zero (place_scale x ht).ne' (spot_ne x)
lemma place_smul (g : G) (x : S3) (t : ℝ) : place (g • x) t = rot g.val (place x t) := by
  have n : ‖((g.val : ℂˣ) : ℂ)‖ = 1 := nine_norm (LensBranch.root_pow g)
  have f : factor (g • x) = factor x := by
    have := norm_co (g • x)
    rw [← this, co_smul, norm_smul, n, one_mul, norm_co]
  rw [place, place, f, spot_smul]
  refine Prod.ext ?_ ?_
  · simp [rot]; ring
  · simp [rot]; ring
lemma dir_place (x : S3) {t : ℝ} (ht : 0 < t) : dir (place x t) = x := dir_scale (place_scale x ht) x
lemma place_dir {p : Pl} (hp : p ≠ 0) : place (dir p) (8 * clock p) = p := by
  have c := clock_pos hp
  have c' : 0 < 8 * clock p := by linarith
  refine dir_det (place_ne _ c') hp ?_ (dir_place _ c')
  rw [clock_place _ c'.le]
  ring
end Chiral.Generic
noncomputable section
namespace Chiral.Generic
open Topology LensTower FreePlug DoubleCyl CapForm GlueCover Chiral.Cap Chiral.Carrier
open scoped unitInterval ComplexConjugate
lemma Dom.radial {p : Pl} (hp : p ∈ Dom) {t : ℝ} (m : t ∈ Set.Ioc (0 : ℝ) 1) : t • p ∈ Dom := by
  have a : 0 < t ^ 6 := pow_pos m.1 _
  have b := pow_le_one₀ m.1.le m.2 (n := 6)
  have e : cub (t • p) = t ^ 3 • cub p := by
    ext <;> simp [cub,Complex.real_smul,mul_pow]
  have d : disc (t • p) = ((t ^ 6 : ℝ) : ℂ) * disc p := by
    rw [disc,e,disc]
    simp only [Prod.smul_fst, Prod.smul_snd, Complex.real_smul, Complex.ofReal_pow]
    ring
  have h (x : ℂ) (l : 5 * ‖x‖ ^ 2 < 4 * (4 + clock p)) :
      5 * ‖t ^ 3 • x‖ ^ 2 < 4 * (4 + t ^ 6 * clock p) := by
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,← pow_mul,show 3 * 2 = (6:ℕ) from rfl]
    linarith [mul_lt_mul_of_pos_left l a]
  refine ⟨smul_ne_zero m.1.ne' hp.1,?_,?_⟩
  · rw [clock_real,d]
    rcases hp.2.1 with l | l
    · exact .inl ((mul_le_of_le_one_left (clock_pos hp.1).le b).trans_lt l)
    right
    rcases l with l|l
    · left; rw [Complex.re_ofReal_mul]; exact mul_pos a l
    · right; rw [Complex.im_ofReal_mul]; exact mul_ne_zero a.ne' l
  · rw [clock_real,e]
    exact ⟨h _ hp.2.2.1,h _ hp.2.2.2⟩

variable {W : Type} [TopologicalSpace W] (b : C(Fin 2 × L9, W)) (i : Fin 2)
def layer (z : S3 × J) : D b (two lowRim) := center b (two lowRim) (i,q9 z.1) z.2
lemma layer_open : IsOpenMap (layer b i) := by
  have j := ((openU b (two lowRim)).inter (openV b (two lowRim))).isOpenEmbedding_subtypeVal
  have a : IsOpenMap (fun x : S3 => (i,q9 x)) :=
    (Chiral.Joint.slice_open i).isOpenMap.comp covering9.isCoveringMap.isOpenMap
  have d : IsOpenMap (Prod.map (fun x : S3 => (i,q9 x)) (id : J → J)) :=
    a.prodMap IsOpenEmbedding.id.isOpenMap
  exact (j.comp (DoubleCyl.band b (two lowRim)).symm.isOpenEmbedding).isOpenMap.comp d
lemma layer_place (x : S3) (t : J) : low9 b i (place x t.val) = layer b i (x,t) := by
  have t0 : 0 < (t.val : ℝ) := t.prop.1
  have t1 : (t.val : ℝ) < 1 := t.prop.2
  have e := clock_place x t0.le
  have l : clock (place x t.val) ≤ 1 / 8 := by linarith
  have k : pos (place x t.val) = t.val := Subtype.ext (by
    rw [pos_val (by linarith) l,e]; ring)
  change low9 b i (place x t.val) = _
  rw [low9, big_low _ _ _ _ l, k, dir_place x t0, mid_center]
  rfl
lemma low9_near {p : Pl} (hp : p ≠ 0) (m : clock p < 1 / 8) : p ∈ Germ.openLocus (low9 b i) := by
  let F : S3 × J → Pl := fun z => place z.1 z.2.val
  have c : Continuous F := by
    let q : S3 × J → S3 × ℝ := fun z => (z.1, z.2.val)
    have cq : Continuous q := by unfold q; fun_prop
    have d := place_cont.comp cq
    exact d
  refine ⟨{x | 0 < clock x ∧ clock x < 1 / 8},
    (isOpen_lt (continuous_const (y := (0 : ℝ))) clock_cont).inter (isOpen_lt clock_cont (continuous_const (y := (1 / 8 : ℝ)))),
    ⟨clock_pos hp,m⟩,fun U u s => ?_⟩
  have e : low9 b i '' U = layer b i '' (F ⁻¹' U) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨a,d⟩ : 0 < clock x ∧ clock x < 1 / 8 := s hx
      let t : J := ⟨⟨8 * clock x,by linarith,by linarith⟩,by
        constructor <;> refine Subtype.mk_lt_mk.2 ?_ <;> linarith⟩
      have k : F (dir x,t) = x := place_dir (by
        intro h
        rw [h] at a
        simp [clock] at a)
      refine ⟨(dir x,t),?_,(layer_place b i (dir x) t).symm.trans (congrArg (low9 b i) k)⟩
      rw [Set.mem_preimage,k]
      exact hx
    · rintro ⟨⟨x,t⟩,h,rfl⟩
      exact ⟨_,h,layer_place b i x t⟩
  rw [e]
  exact layer_open b i _ (u.preimage c)

variable [T2Space (D b (two lowRim))] [LocallyCompactSpace (D b (two lowRim))]
  (o : Germ.Ori (D b (two lowRim)))
include o in
lemma low9_locally_open {p : Pl} (hp : p ∈ Dom) : p ∈ Germ.openLocus (low9 b i) := by
  obtain ⟨a⟩ := Germ.orient_plane (E := Pl) o (low9 b i p) (by simp)
  let R : Set Pl := (fun t : ℝ => t • p) '' Set.Ioc (0 : ℝ) 1
  have hR : IsPreconnected R := isPreconnected_Ioc.image _ (by fun_prop)
  have t : (R ∩ Germ.openLocus (low9 b i)).Nonempty := by
    have c : Continuous fun t : ℝ => clock (t • p) := clock_cont.comp (by fun_prop)
    have z : clock ((0 : ℝ) • p) < 1 / 8 := by norm_num [clock]
    have k : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioc (0:ℝ) 1 ∧ clock (t • p) < 1 / 8 :=
      Filter.inter_mem (Ioc_mem_nhdsGT zero_lt_one)
        (mem_nhdsWithin_of_mem_nhds ((isOpen_lt c continuous_const).mem_nhds z))
    obtain ⟨t,j,m⟩ := k.exists
    exact ⟨_,⟨t,j,rfl⟩,low9_near b i (smul_ne_zero j.1.ne' hp.1) m⟩
  have e : p ∈ R := ⟨1,⟨zero_lt_one,le_rfl⟩,one_smul _ _⟩
  refine hR.subset_of_closure_inter_subset (Germ.openLocus_open _) t ?_ e
  rintro x ⟨l,r,hr,rfl⟩
  obtain ⟨U,u,k,s,j⟩ := low9_inj b i (Dom.radial hp hr)
  exact Germ.openLocus_local a o.chart u k ((low9_cont b i).mono s) j l

lemma Caps.soft (o : Germ.Ori (D b (two lowRim))) : Soft (Caps b) where
  emb := by
    rintro _ u ⟨i,rfl,hu⟩
    obtain ⟨U,oU,uU,sU,inj⟩ := low9_inj b i hu
    let e := OpenPartialHomeomorph.ofContinuousOpenRestrict (inj.toPartialEquiv (low9 b i) U)
      ((low9_cont b i).mono sU) (by
        intro O hO
        obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.1 hO
        change IsOpen (U.domRestrict (low9 b i) '' (Subtype.val ⁻¹' V))
        rw [Set.image_domRestrict]
        exact Germ.image_open (hV.inter oU) fun _ h => low9_locally_open b i o (sU h.2)) oU
    exact ⟨e,uU,fun x hx => ⟨rfl,i,rfl,sU hx⟩⟩
  join := Caps.join b
end Chiral.Generic
end
namespace Chiral.Generic
open Topology LensTower FreePlug DoubleCyl CapForm GlueCover Chiral.Cap Chiral.Carrier
open scoped unitInterval ComplexConjugate
structure Lip (η : ℂ) (f Z : Pl → ℂ) : Prop where
  cont_f : ContinuousOn f {p | p ≠ 0}
  cont_Z : ContinuousOn Z {p | p ≠ 0}
  weight_f : Weight f
  weight_Z : Weight Z
  hom : Hom f
  low : ∀ p, clock p ≤ 1 / 32 → Z p = f p
  high : ∀ p, 1 / 16 ≤ clock p → Z p = cap η p
section Data
variable {T : Type} [TopologicalSpace T] (e : C(Fin 2 × L3, T)) (u : C(T, ℂ))
  (c : Fin 2 → ℂ ≃L[ℝ] ℂ) {f Z : Fin 2 → Pl → ℂ} {η : ℂ} (h : ∀ i, Lip η (f i) (Z i))
def band (f Z : Fin 2 → Pl → ℂ) (i : Fin 2) (x : S3) (t : ℝ) : ℂ :=
  if t ≤ 1 / 16 then ((1 - 16 * t : ℝ) : ℂ) * u (e (i, q3 x)) + ((16 * t : ℝ) : ℂ) * c i (f i (spot x))
  else c i (Z i (place x t))
include h in
lemma band_high (i : Fin 2) (x : S3) {t : ℝ} (ht : 1 / 16 ≤ t) :
    band e u c f Z i x t = c i (Z i (place x t)) := by
  rcases ht.eq_or_lt with l | l
  · have t0 : 0 < t := by linarith
    have : t ≤ 1 / 16 := l.ge
    rw [band, ite_eq_left this, ← l, (h i).low _ (by rw [clock_place _ (by norm_num)]; norm_num), place,
      (h i).hom _ (place_scale x (by norm_num))]
    norm_num
  · rw [band, ite_eq_right (not_le.2 l)]
include h in
lemma band_cont (i : Fin 2) : ContinuousOn (fun p : S3 × ℝ ↦ band e u c f Z i p.1 p.2)
    {p | 0 ≤ p.2 ∧ p.2 ≤ 1} := by
  have a : ContinuousOn (fun p : S3 × ℝ ↦ band e u c f Z i p.1 p.2) {p | p.2 ≤ 1 / 16} := by
    have fc : Continuous fun x ↦ f i (spot x) := (h i).cont_f.comp_continuous spot_cont spot_ne
    have qc : Continuous q3 := covering3.toIsQuotientMap.continuous
    have : Continuous fun p : S3 × ℝ ↦ ((1 - 16 * p.2 : ℝ) : ℂ) * u (e (i, q3 p.1)) +
        ((16 * p.2 : ℝ) : ℂ) * c i (f i (spot p.1)) := by
      refine ((Complex.continuous_ofReal.comp (by fun_prop)).mul (u.continuous.comp
        (e.continuous.comp (continuous_const.prodMk (qc.comp continuous_fst))))).add
        ((Complex.continuous_ofReal.comp (by fun_prop)).mul
          ((c i).continuous.comp (fc.comp continuous_fst)))
    exact this.continuousOn.congr fun p hp ↦ ite_eq_left hp
  have b : ContinuousOn (fun p : S3 × ℝ ↦ band e u c f Z i p.1 p.2) {p | 1 / 16 ≤ p.2 ∧ p.2 ≤ 1} := by
    have : ContinuousOn (fun p : S3 × ℝ ↦ c i (Z i (place p.1 p.2))) {p | 1 / 16 ≤ p.2 ∧ p.2 ≤ 1} :=
      (c i).continuous.comp_continuousOn ((h i).cont_Z.comp place_cont.continuousOn
        fun p hp ↦ place_ne _ (by linarith [hp.1]))
    exact this.congr fun p hp ↦ band_high e u c h i _ hp.1
  refine (a.union_of_isClosed b (isClosed_le continuous_snd continuous_const)
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_snd continuous_const))).mono fun p hp ↦ ?_
  rcases le_total p.2 (1 / 16) with l | l
  · exact Or.inl l
  · exact Or.inr ⟨l, hp.2⟩
include h in
lemma band_q3 (i : Fin 2) {x y : S3} (k : q3 x = q3 y) (t : ℝ) :
    band e u c f Z i x t = band e u c f Z i y t := by
  obtain ⟨g, rfl⟩ := (show ∃ g : H, g • y = x from Quotient.exact k)
  have a3 : ((g.val.val : ℂˣ) : ℂ) ^ 3 = 1 := root_cube g
  have a9 : ((g.val.val : ℂˣ) : ℂ) ^ 9 = 1 := by
    linear_combination ((((g.val.val : ℂˣ) : ℂ) ^ 3) ^ 2 + ((g.val.val : ℂˣ) : ℂ) ^ 3 + 1) * a3
  have p1 : f i (spot (g • y)) = f i (spot y) := by
    have := (h i).weight_f _ a9 (spot y)
    rw [a3, one_mul] at this
    exact this
  have p2 : Z i (place (g • y) t) = Z i (place y t) := by
    have := (h i).weight_Z _ a9 (place y t)
    rw [a3, one_mul] at this
    rw [show g • y = g.val • y from rfl, place_smul]
    exact this
  rw [band, band, k, p1, p2]
def strip : (Fin 2 × L3) × I → ℂ := fun z ↦
  Quotient.lift (fun x ↦ band e u c f Z z.1.1 x z.2) (fun _ _ k ↦ band_q3 e u c h _ (Quotient.sound k) _) z.1.2
lemma strip_cont : Continuous (strip e u c h) := by
  have o : IsOpenQuotientMap q3 := covering3.isOpenQuotientMap
  have m : IsOpenQuotientMap (fun z : (Fin 2 × S3) × I ↦ ((z.1.1, q3 z.1.2), z.2)) :=
    (IsOpenQuotientMap.id.prodMap o).prodMap IsOpenQuotientMap.id
  refine m.isQuotientMap.continuous_iff.2 ?_
  have : Continuous fun z : Fin 2 × (S3 × I) ↦ band e u c f Z z.1 z.2.1 z.2.2 := by
    refine continuous_prod_of_discrete_left.2 fun i ↦ ?_
    exact (band_cont e u c h i).comp_continuous
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)) fun p ↦ p.2.2
  exact this.comp ((continuous_fst.comp continuous_fst).prodMk
    ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
variable (hη : η ^ 3 = 1)
lemma rim_value (x : S3) : plug hη (rim (q3 x)) = cap η (place x 1) := by
  have p0 := place_ne x one_pos
  have cl := clock_place x zero_le_one
  have pd : place x 1 ∈ Dom := near_dom p0 cl.le
  have r := up_rim pd cl
  rw [dir_place x one_pos] at r
  rw [← r, plug_up hη pd cl.ge, phasing_zero _ _ (by rw [cl]; norm_num)]
  simp
def glob : C(D e (two rim), ℂ) :=
  desc e (two rim) u ⟨fun z ↦ c z.1 (plug hη z.2),
    continuous_prod_of_discrete_left.2 fun i ↦ (c i).continuous.comp (plug hη).continuous⟩
    ⟨strip e u c h, strip_cont e u c h⟩
    (by
      rintro ⟨i, l⟩
      obtain ⟨x, rfl⟩ := covering3.toIsQuotientMap.surjective l
      change band e u c f Z i x ((0 : I) : ℝ) = _
      rw [band, Set.Icc.coe_zero, ite_eq_left (by norm_num)]
      simp)
    (by
      rintro ⟨i, l⟩
      obtain ⟨x, rfl⟩ := covering3.toIsQuotientMap.surjective l
      change band e u c f Z i x ((1 : I) : ℝ) = c i (plug hη (rim (q3 x)))
      rw [Set.Icc.coe_one, band_high e u c h _ _ (by norm_num), rim_value,
        (h i).high _ (by rw [clock_place _ zero_le_one]; norm_num)])
lemma glob_right (i : Fin 2) (y : Upper) :
    glob e u c h hη (right e (two rim) (i, y)) = c i (plug hη y) := rfl
lemma glob_mid (i : Fin 2) (x : S3) (t : I) :
    glob e u c h hη (mid e (two rim) ((i, q3 x), t)) = band e u c f Z i x t :=
  desc_mid _ _ _ _ _ _ _ _
def high3 (i : Fin 2) (p : Pl) : D e (two rim) := big e rim q3 id i p
lemma high3_cont (i : Fin 2) : ContinuousOn (high3 e i) Dom :=
  big_cont e rim q3 _ (fun _ ↦ rfl) covering3.toIsQuotientMap.continuous continuous_id i
lemma glob_chart (i : Fin 2) {p : Pl} (hp : p ∈ Dom) (l : 1 / 128 ≤ clock p) :
    glob e u c h hη (high3 e i p) =
      c i (phasing η (sheet p) ((4 * clock p - 1) / 3) * Z i p) := by
  have cp := clock_pos hp.1
  rcases le_total (clock p) (1 / 8) with m | m
  · rw [high3, big_low e rim q3 id m]
    refine (glob_mid e u c h hη i (dir p) (pos p)).trans ?_
    rw [pos_val cp.le m, band_high e u c h _ _ (by linarith), place_dir hp.1,
      phasing_zero _ _ (by linarith)]
    simp
  · rw [high3, big_high e rim q3 id (fun _ ↦ rfl) hp m]
    refine (glob_right e u c h hη i (up p)).trans ?_
    rw [plug_up hη hp m, (h i).high _ (by linarith)]
end Data
end Chiral.Generic
namespace Chiral.Hep
open Topology
open scoped unitInterval
variable {E F : Type} [TopologicalSpace E] [CompactSpace E] [T2Space E]
  [TopologicalSpace F] [CompactSpace F]
abbrev Two := ℂ × ℂ
lemma extend {ω : ℂ} (h3 : ω ^ 3 = 1) (r : C(E, E)) (r3 : ∀ x, r (r (r x)) = x)
    {O : Set Two} (hO : IsOpen O) (sO : ∀ v ∈ O, ω • v ∈ O) (f : C(E, Two))
    (ef : ∀ x, f (r x) = ω • f x) (fO : ∀ x, f x ∈ O) (n : C(F, E)) (ni : Function.Injective n)
    (n1 : ∀ x y, r (n x) ≠ n y) (n2 : ∀ x y, r (r (n x)) ≠ n y) (H : C(I × F, Two))
    (H0 : ∀ x, H (0, x) = f (n x)) (HO : ∀ p, H p ∈ O) :
    ∃ g : C(E, Two), (∀ x, g (r x) = ω • g x) ∧ (∀ x, g x ∈ O) ∧ ∀ x, g (n x) = H (1, x) := by
  have h : IsClosedEmbedding (Prod.map (id : I → I) n) :=
    (continuous_id.prodMap n.continuous).isClosedEmbedding (Function.injective_id.prodMap ni)
  obtain ⟨L, hL⟩ := ContinuousMap.exists_extension' h H
  let V : C(I × E, Two) := ⟨fun p ↦ L p - L (0, p.2) + f p.2, by fun_prop⟩
  have V0 (x : E) : V (0, x) = f x := by simp [V]
  have Vn (t : I) (x : F) : V (t, n x) = H (t, x) := by
    have e (t) : L (t, n x) = H (t, x) := congrFun hL (t, x)
    change L _ - L _ + _ = _
    rw [e, e, H0, sub_add_cancel]
  let A : Set E := {x | ∀ t : I, V (t, x) ∈ O}
  have oA : IsOpen A := by
    have : A = (Prod.snd '' (V ⁻¹' O)ᶜ)ᶜ := by
      ext x
      simp only [A, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_image, Prod.exists,
        exists_eq_right, Set.mem_preimage, not_exists, not_not]
    rw [this, isOpen_compl_iff]
    exact isClosedMap_snd_of_compactSpace _ (hO.preimage V.continuous).isClosed_compl
  let N : Set E := Set.range n
  have cN : IsCompact N := isCompact_range n.continuous
  have c1 : IsCompact (r '' N) := cN.image r.continuous
  have c2 : IsCompact (r '' (r '' N)) := c1.image r.continuous
  have d1 : Disjoint N (r '' N ∪ r '' (r '' N)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨y, rfl⟩ (⟨_, ⟨x, rfl⟩, e⟩ | ⟨_, ⟨_, ⟨x, rfl⟩, rfl⟩, e⟩)
    · exact n1 x y e
    · exact n2 x y e
  obtain ⟨P, Q, oP, oQ, NP, NQ, PQ⟩ := SeparatedNhds.of_isCompact_isCompact cN (c1.union c2) d1
  let B : Set E := A ∩ P ∩ (r ⁻¹' Q) ∩ (r ⁻¹' (r ⁻¹' Q))
  have oB : IsOpen B := ((oA.inter oP).inter (oQ.preimage r.continuous)).inter
    ((oQ.preimage r.continuous).preimage r.continuous)
  have NB : N ⊆ B := by
    rintro _ ⟨x, rfl⟩
    refine ⟨⟨⟨fun t ↦ ?_, NP ⟨x, rfl⟩⟩, NQ (.inl ⟨_, ⟨x, rfl⟩, rfl⟩)⟩,
      NQ (.inr ⟨_, ⟨_, ⟨x, rfl⟩, rfl⟩, rfl⟩)⟩
    rw [Vn]; exact HO _
  have b1 {x : E} (hx : x ∈ B) : r x ∉ B := fun k ↦ Set.disjoint_left.1 PQ k.1.1.2 hx.1.2
  have b2 {x : E} (hx : x ∈ B) : r (r x) ∉ B := fun k ↦ Set.disjoint_left.1 PQ k.1.1.2 hx.2
  obtain ⟨u, u0, u1, -⟩ := exists_continuous_zero_one_of_isClosed oB.isClosed_compl cN.isClosed
    (Set.disjoint_left.2 fun x hx k ↦ hx (NB k))
  let u' : C(E, I) := ⟨fun x ↦ Set.projIcc 0 1 zero_le_one (u x), by fun_prop⟩
  have u'0 {x : E} (hx : x ∉ B) : u' x = 0 := by
    change Set.projIcc (0 : ℝ) 1 zero_le_one (u x) = 0
    rw [u0 hx]; exact Set.projIcc_left (zero_le_one' ℝ)
  have u'1 (x : F) : u' (n x) = 1 := by
    change Set.projIcc (0 : ℝ) 1 zero_le_one (u (n x)) = 1
    rw [u1 ⟨x, rfl⟩]; exact Set.projIcc_right (zero_le_one' ℝ)
  let d : C(E, Two) := ⟨fun x ↦ V (u' x, x) - f x, by fun_prop⟩
  have d0 {x : E} (hx : x ∉ B) : d x = 0 := by
    change V (u' x, x) - f x = 0
    rw [u'0 hx, V0, sub_self]
  let g : C(E, Two) := ⟨fun x ↦ f x + d x + ω ^ 2 • d (r x) + ω • d (r (r x)), by fun_prop⟩
  have hg (x : E) : g x = f x + d x + ω ^ 2 • d (r x) + ω • d (r (r x)) := rfl
  have eg (x : E) : g (r x) = ω • g x := by
    rw [hg, hg, r3, ef, smul_add, smul_add, smul_add, smul_smul, smul_smul, ← pow_succ', h3,
      one_smul, ← pow_two]
    abel
  have near {x : E} (hx : x ∈ B) : g x = V (u' x, x) := by
    rw [hg, d0 (b1 hx), d0 (b2 hx), smul_zero, smul_zero, add_zero, add_zero]
    exact add_sub_cancel _ _
  have gB {x : E} (hx : x ∈ B) : g x ∈ O := by rw [near hx]; exact hx.1.1.1 _
  refine ⟨g, eg, fun x ↦ ?_, fun x ↦ ?_⟩
  · by_cases h0 : x ∈ B
    · exact gB h0
    by_cases h1 : r x ∈ B
    · have := sO _ (sO _ (gB h1))
      rw [eg, smul_smul, smul_smul, ← pow_two, ← pow_succ, h3, one_smul] at this
      exact this
    by_cases h2 : r (r x) ∈ B
    · have := sO _ (gB h2)
      rw [eg, eg, smul_smul, smul_smul, ← pow_two, ← pow_succ, h3, one_smul] at this
      exact this
    · rw [hg, d0 h0, d0 h1, d0 h2, smul_zero, smul_zero, add_zero, add_zero, add_zero]
      exact fO x
  · rw [near (NB ⟨x, rfl⟩), u'1, Vn]
end Chiral.Hep
namespace Chiral.Hep
open Topology Module Metric
open scoped unitInterval
def Ok : Set Two := {v | v.1 ≠ 0 ∨ v.2 ^ 3 ∈ Complex.slitPlane}
lemma Ok.open : IsOpen Ok :=
  (isOpen_ne_fun continuous_fst continuous_const).union
    (Complex.isOpen_slitPlane.preimage (continuous_snd.pow 3))
lemma Ok.smul {ω : ℂ} (h3 : ω ^ 3 = 1) : ∀ v ∈ Ok, ω • v ∈ Ok := by
  have w0 : ω ≠ 0 := by rintro rfl; norm_num at h3
  rintro v (hv | hv)
  · exact .inl (mul_ne_zero w0 hv)
  · right
    change (ω * v.2) ^ 3 ∈ _
    rwa [mul_pow, h3, one_mul]
abbrev Circ := ↥(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
def ang (s : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[Real.cos s, Real.sin s]
lemma ang_smooth : ContDiff ℝ 1 ang := by
  rw [contDiff_euclidean]
  intro i; fin_cases i
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin
lemma ang_onto (x : Circ) : ∃ s, ang s = x := by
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
def Way {X : Type} [TopologicalSpace X] (f g : C(X, Two)) : Prop :=
  ∃ H : C(I × X, Two), (∀ x, H (0, x) = f x) ∧ (∀ x, H (1, x) = g x) ∧ ∀ p, H p ∈ Ok
lemma Way.trans {X : Type} [TopologicalSpace X] {f g k : C(X, Two)} (a : Way f g)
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
lemma loop (f : C(Circ, Two)) (ok : ∀ x, f x ∈ Ok) :
    ∃ c : Two, c.1 ≠ 0 ∧ Way f (.const _ c) := by
  let F : C(Circ, ℂ) := ⟨fun x ↦ (f x).1, by fun_prop⟩
  obtain ⟨δ, dp, hδ⟩ := (isCompact_range f.continuous).exists_thickening_subset_open Ok.open
    (by rintro _ ⟨x, rfl⟩; exact ok x)
  obtain ⟨g, hg⟩ := ContinuousMap.exists_extension' (isClosed_sphere.isClosedEmbedding_subtypeVal) F
  obtain ⟨k, ks, kn⟩ := (ContinuousMap.dense_setOfPred_contDiff (E := EuclideanSpace ℝ (Fin 2))
    (F := ℂ)).inter_nhds_nonempty (x := g) <|
      (nhds_basis_uniformity uniformity_basis_dist.compactConvergenceUniformity).mem_of_mem
        (i := (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, δ / 2)) ⟨isCompact_sphere _ _, half_pos dp⟩
  have kc : ContDiff ℝ 1 (k : EuclideanSpace ℝ (Fin 2) → ℂ) :=
    ContDiff.of_le (show ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞)) _ from ks) (by exact_mod_cast le_top)
  have dn : Dense (Set.range (k ∘ ang))ᶜ := by
    refine dense_compl_of_dimH_lt_finrank (((kc.comp ang_smooth).differentiable one_ne_zero).dimH_range_le.trans_lt ?_)
    simp
  obtain ⟨a, ha, da⟩ := dn.exists_mem_open (isOpen_ball (x := 0) (ε := δ / 2))
    ⟨0, mem_ball_self (half_pos dp)⟩
  let b : C(Circ, ℂ) := ⟨fun x ↦ k x - a, by fun_prop⟩
  have bn (x) : b x ≠ 0 := by
    obtain ⟨s, hs⟩ := ang_onto x
    exact sub_ne_zero.2 fun h ↦ ha ⟨s, by rw [Function.comp_apply, hs, h]⟩
  have near (x : Circ) : ‖b x - F x‖ < δ := by
    have m : dist (k x) (g x) < δ / 2 := kn x x.2
    rw [show g x = F x from congrFun hg x, dist_eq_norm] at m
    rw [show b x - F x = k x - F x - a by exact sub_right_comm _ _ _]
    exact (norm_sub_le _ _).trans_lt (by linarith [mem_ball_zero_iff.1 da])
  refine ⟨(1,1), one_ne_zero, Way.trans (g := ⟨fun x ↦ (b x, (f x).2), by fun_prop⟩)
    ⟨⟨fun p ↦ (F p.2 + (p.1 : ℝ) • (b p.2 - F p.2), (f p.2).2), by fun_prop⟩,
      fun x ↦ by simp [F], fun x ↦ by simp, fun p ↦ ?_⟩ (Way.trans
    (g := ⟨fun x ↦ (b x, 1), by fun_prop⟩)
    ⟨⟨fun p ↦ (b p.2, (f p.2).2 + (p.1 : ℝ) • (1 - (f p.2).2)), by fun_prop⟩,
      fun x ↦ by simp, fun x ↦ by simp, fun p ↦ Or.inl (bn p.2)⟩
    ⟨⟨fun p ↦ (b p.2 + (p.1 : ℝ) • (1 - b p.2), 1), by fun_prop⟩,
      fun x ↦ by simp, fun x ↦ by simp, fun _ ↦ Or.inr (by simp)⟩)⟩
  refine hδ (mem_thickening_iff.2 ⟨f p.2, ⟨_, rfl⟩, ?_⟩)
  rw [Prod.dist_eq]
  change max (dist (F p.2 + (p.1 : ℝ) • (b p.2 - F p.2)) (F p.2)) (dist (f p.2).2 (f p.2).2) < _
  rw [dist_self, max_eq_left dist_nonneg, dist_eq_norm]
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg p.1.2.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) p.1.2.2).trans_lt (near _)
lemma torus (f : C((Fin 1 × (I × I)) × Circ, Two))
    (ok : ∀ x, f x ∈ Ok) : ∃ c : Two, c.1 ≠ 0 ∧ Way f (.const _ c) := by
  let f0 : C(Circ, Two) := ⟨fun s ↦ f ((0, (0, 0)), s), by fun_prop⟩
  obtain ⟨c, c1, H, h0, h1, hH⟩ := loop f0 fun s ↦ ok _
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
namespace Chiral.Lifts
open Topology GlueCover CapHomology CapHomology.RealHandle LensTower LensTower.Cyclic
open scoped unitInterval
variable {W T L L' : Type} [TopologicalSpace W] [TopologicalSpace T] [TopologicalSpace L]
  [TopologicalSpace L']
def start (A : Adjunction W L 1) : C(L, W) := ⟨fun x ↦ A.collar (x, 0), by fun_prop⟩
structure Data (A : Adjunction W L 1) (p : C(T, W)) (q : C(L', L)) (e : C(L', T)) (τ : C(T, T))
    (ρ : C(L', L')) : Prop where
  cov : IsCoveringMap p
  square : Cartesian e (start A) q p
  above : ∀ x, p (τ x) = p x
  turn : ∀ x, q (ρ x) = q x
  free : ∀ x, τ x ≠ x
  three : ∀ x, τ (τ (τ x)) = x
  fibre : ∀ x y, p x = p y → x = y ∨ x = τ y ∨ x = τ (τ y)
  comm : ∀ x, e (ρ x) = τ (e x)
namespace Data
variable {A : Adjunction W L 1} {p : C(T, W)} {q : C(L', L)} {e : C(L', T)} {τ : C(T, T)}
  {ρ : C(L', L')} (D : Data A p q e τ ρ)
include D
lemma inj {x y : L'} (h : e x = e y) (k : q x = q y) : x = y :=
  (D.square.fiber (q y) (e y) (D.square.comm y)).unique ⟨k, h⟩ ⟨rfl, rfl⟩
lemma collar : ∃ K : C(L' × I, T), (∀ x, K (x, 0) = e x) ∧ (∀ x t, p (K (x, t)) = A.collar (q x, t)) ∧
    (∀ x t, K (ρ x, t) = τ (K (x, t))) ∧ Function.Injective K := by
  let G : C(I × L', W) := ⟨fun a ↦ A.collar (q a.2, a.1), by fun_prop⟩
  have ha (x : L') : G (0, x) = p (e x) := D.square.comm x
  let F := D.cov.liftHomotopy G e ha
  have lifts (t : I) (x : L') : p (F (t, x)) = A.collar (q x, t) :=
    congrFun (D.cov.liftHomotopy_lifts G e ha) (t, x)
  have init (x : L') : F (0, x) = e x := D.cov.liftHomotopy_zero G e ha x
  refine ⟨⟨fun x ↦ F (x.2, x.1), by fun_prop⟩, init, fun x t ↦ lifts t x, fun x t ↦ ?_, ?_⟩
  · refine congrFun (D.cov.eq_of_comp_eq (g₁ := fun t ↦ F (t, ρ x)) (g₂ := fun t ↦ τ (F (t, x)))
      (by fun_prop) (by fun_prop) ?_ 0 ?_) t
    · funext s
      simp only [Function.comp_apply, D.above, lifts, D.turn]
    · rw [init, init, D.comm]
  · rintro ⟨x, t⟩ ⟨y, s⟩ h
    have u := A.embedded ((lifts t x).symm.trans ((congrArg p h).trans (lifts s y)))
    obtain ⟨u1, rfl⟩ := Prod.mk.inj u
    have k := congrFun (D.cov.eq_of_comp_eq (g₁ := fun t ↦ F (t, x)) (g₂ := fun t ↦ F (t, y))
      (by fun_prop) (by fun_prop) (by funext s; simp only [Function.comp_apply, lifts, u1]) t h) 0
    exact congrArg (·, t) (D.inj ((init x).symm.trans (k.trans (init y))) u1)
lemma handle (s0 : S1) (t0 : T) (h0 : p t0 = A.handle (((0, (0, 0)), s0), 0)) :
    ∃ h : C(Face 1 × I, T), (∀ z, p (h z) = A.handle z) ∧
      ∀ a s s', h ((a, s), 0) = h ((a, s'), 0) := by
  have pt (d : Disk) (s s' : S1) : A.handle (((0, d), s), 0) = A.handle (((0, d), s'), 0) :=
    (A.polar _ _ _ _).2 ⟨rfl, rfl, .inl rfl⟩
  let G : C(I × Disk, W) := ⟨fun a ↦ A.handle (((0, (a.1 * a.2.1, a.1 * a.2.2)), s0), 0), by fun_prop⟩
  have ha (d : Disk) : G (0, d) = p ((ContinuousMap.const Disk t0) d) := by
    change A.handle (((0, ((0 : I) * d.1, (0 : I) * d.2)), s0), 0) = p t0
    rw [zero_mul, zero_mul, h0]
  let F := D.cov.liftHomotopy G _ ha
  have lF (d : Disk) : p (F (1, d)) = A.handle (((0, d), s0), 0) := by
    have := congrFun (D.cov.liftHomotopy_lifts G _ ha) (1, d)
    refine this.trans ?_
    change A.handle (((0, ((1 : I) * d.1, (1 : I) * d.2)), s0), 0) = _
    rw [one_mul, one_mul]
  let G' : C(I × Face 1, W) := ⟨fun a ↦ A.handle (a.2, a.1), by fun_prop⟩
  let f : C(Face 1, T) := ⟨fun z ↦ F (1, z.1.2), by fun_prop⟩
  have ha' (z : Face 1) : G' (0, z) = p (f z) := by
    obtain ⟨⟨i, d⟩, s⟩ := z
    have : i = 0 := Subsingleton.elim _ _
    subst this
    exact (pt d s s0).trans (lF d).symm
  let F' := D.cov.liftHomotopy G' f ha'
  refine ⟨⟨fun z ↦ F' (z.2, z.1), by fun_prop⟩, fun z ↦
    congrFun (D.cov.liftHomotopy_lifts G' f ha') (z.2, z.1), fun a s s' ↦ ?_⟩
  exact (D.cov.liftHomotopy_zero G' f ha' (a, s)).trans
    (D.cov.liftHomotopy_zero G' f ha' (a, s')).symm
lemma attach [T2Space T] [CompactSpace L'] [T2Space L] {K : C(L' × I, T)} (K0 : ∀ x, K (x, 0) = e x)
    (Kp : ∀ x t, p (K (x, t)) = A.collar (q x, t)) {h : C(Face 1 × I, T)}
    (hp : ∀ z, p (h z) = A.handle z) :
    ∃ a : C(Face 1, L'), (∀ z, q (a z) = A.attach z) ∧ ∀ z, K (a z, 1) = h (z, 1) := by
  let G : C(I × Face 1, W) := ⟨fun a ↦ A.collar (A.attach a.2, σ a.1), by fun_prop⟩
  let f : C(Face 1, T) := ⟨fun z ↦ h (z, 1), by fun_prop⟩
  have ha (z : Face 1) : G (0, z) = p (f z) := by
    change A.collar (A.attach z, σ 0) = p (h (z, 1))
    rw [unitInterval.symm_zero, hp]
    exact (A.seam _ _ _).2 ⟨rfl, rfl⟩
  let F := D.cov.liftHomotopy G f ha
  have lF (t : I) (z : Face 1) : p (F (t, z)) = A.collar (A.attach z, σ t) :=
    congrFun (D.cov.liftHomotopy_lifts G f ha) (t, z)
  let E := D.square.equiv q.continuous.isProperMap
  have hE (x : L') : (E x).1 = (q x, e x) := rfl
  let b (z : Face 1) : Pull (start A) p := ⟨(A.attach z, F (1, z)), by
    change A.collar (A.attach z, 0) = p (F (1, z))
    rw [lF, unitInterval.symm_one]⟩
  have bc : Continuous b := Continuous.subtype_mk (by fun_prop) _
  let a : C(Face 1, L') := ⟨fun z ↦ E.symm (b z), by fun_prop⟩
  have ea (z : Face 1) : (q (a z), e (a z)) = (A.attach z, F (1, z)) := by
    rw [← hE]; exact congrArg Subtype.val (E.apply_symm_apply (b z))
  refine ⟨a, fun z ↦ (Prod.mk.inj (ea z)).1, fun z ↦ ?_⟩
  have := congrFun (D.cov.eq_of_comp_eq (g₁ := fun t ↦ K (a z, t)) (g₂ := fun t ↦ F (σ t, z))
    (by fun_prop) (by fun_prop) (by
      funext s
      simp only [Function.comp_apply, Kp, lF, (Prod.mk.inj (ea z)).1, unitInterval.symm_symm]) 0 (by
      rw [K0, unitInterval.symm_zero, (Prod.mk.inj (ea z)).2])) 1
  refine this.trans ?_
  rw [unitInterval.symm_one]
  exact D.cov.liftHomotopy_zero G f ha z
lemma fill [T2Space T] [CompactSpace L'] {ω : ℂ} (h3 : ω ^ 3 = 1) (onto : Function.Surjective q)
    {K : C(L' × I, T)}
    (Kp : ∀ x t, p (K (x, t)) = A.collar (q x, t)) (Kρ : ∀ x t, K (ρ x, t) = τ (K (x, t)))
    (Ki : Function.Injective K) {h : C(Face 1 × I, T)} (hp : ∀ z, p (h z) = A.handle z)
    (h0 : ∀ a s s', h ((a, s), 0) = h ((a, s'), 0)) {a : C(Face 1, L')}
    (Ka : ∀ z, K (a z, 1) = h (z, 1)) {u : C(L', ℂ)} (uw : ∀ x, u (ρ x) = ω * u x) {c : ℂ}
    (near : ∀ z, ‖u (a z) - c‖ < ‖c‖) :
    ∃ Z : C(T, ℂ), (∀ x, Z (τ x) = ω * Z x) ∧ (∀ x t, Z (K (x, t)) = u x) ∧
      ∀ y, Z y = 0 → ∃ x t, u x = 0 ∧ y = K (x, t) := by
  let S := (L' × I) ⊕ (Fin 3 × (Face 1 × I))
  let H : C(Fin 3 × (Face 1 × I), T) := ⟨fun z ↦ τ^[z.1] (h z.2),
    continuous_prod_of_discrete_left.2 fun k ↦ (τ.continuous.iterate k).comp h.continuous⟩
  let Q : C(S, T) := ⟨Sum.elim K H, continuous_sumElim.2 ⟨K.continuous, H.continuous⟩⟩
  let V : C(Fin 3 × (Face 1 × I), ℂ) :=
    ⟨fun z ↦ ω ^ (z.1 : ℕ) * (c + ((z.2.2 : ℝ) : ℂ) * (u (a z.2.1) - c)), by fun_prop⟩
  let v : C(S, ℂ) := ⟨Sum.elim (fun x ↦ u x.1) V,
    continuous_sumElim.2 ⟨by fun_prop, V.continuous⟩⟩
  have Qs : Function.Surjective Q := by
    intro y
    obtain ⟨x | z, e⟩ := A.quotient.surjective (p y)
    · obtain ⟨x, t⟩ := x
      obtain ⟨l, rfl⟩ := onto x
      rcases D.fibre y (K (l, t)) (e.symm.trans (Kp l t).symm) with k | k | k
      · exact ⟨.inl (l, t), k.symm⟩
      · exact ⟨.inl (ρ l, t), (Kρ l t).trans k.symm⟩
      · exact ⟨.inl (ρ (ρ l), t), by
          change K _ = _
          rw [Kρ, Kρ, k]⟩
    · rcases D.fibre y (h z) (e.symm.trans (hp z).symm) with k | k | k
      · exact ⟨.inr (0, z), k.symm⟩
      · exact ⟨.inr (1, z), k.symm⟩
      · exact ⟨.inr (2, z), k.symm⟩
  have quo : IsQuotientMap Q := Q.continuous.isClosedMap.isQuotientMap Q.continuous Qs
  have pH (k : Fin 3) (z : Face 1 × I) : p (H (k, z)) = A.handle z := by
    change p (τ^[k] (h z)) = _
    rw [← hp z]
    fin_cases k
    · rfl
    · exact D.above _
    · exact (D.above _).trans (D.above _)
  have uk (k : ℕ) (x : L') : u (ρ^[k] x) = ω ^ k * u x := by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', uw, ih, pow_succ', mul_assoc]
  have Kk (k : ℕ) (x : L') (t : I) : K (ρ^[k] x, t) = τ^[k] (K (x, t)) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Kρ, ih, Function.iterate_succ_apply']
  have mix (x : L' × I) (k : Fin 3) (z : Face 1 × I) (e : K x = H (k, z)) :
      u x.1 = V (k, z) := by
    obtain ⟨x, t⟩ := x
    obtain ⟨z, r⟩ := z
    have := congrArg p e
    rw [Kp, pH, A.seam] at this
    obtain ⟨e1, rfl⟩ := this
    obtain ⟨-, rfl⟩ := Prod.mk.inj e1
    have e2 : K (x, 1) = K (ρ^[k] (a z), 1) := by rw [Kk, Ka]; exact e
    have e3 : x = ρ^[k] (a z) := (Prod.mk.inj (Ki e2)).1
    change u x = ω ^ (k : ℕ) * (c + ((1 : ℝ) : ℂ) * (u (a z) - c))
    rw [e3, uk]; push_cast; ring
  have τi (y : T) (k m : Fin 3) (e : τ^[k] y = τ^[m] y) : k = m := by
    have f1 := D.free y
    have f2 := D.free (τ y)
    have f3 := D.free (τ (τ y))
    rw [D.three] at f3
    fin_cases k <;> fin_cases m <;> first | rfl | exact absurd e f1.symm | exact absurd e f3 | exact absurd e f1 | exact absurd e f2.symm | exact absurd e f3.symm | exact absurd e f2
  have fac : ∀ x y, Q x = Q y → v x = v y := by
    rintro (x | ⟨k, z, r⟩) (y | ⟨m, w, s⟩) e
    · rw [Ki (show K x = K y from e)]
    · exact mix _ _ _ e
    · exact (mix _ _ _ e.symm).symm
    · have := congrArg p e
      change p (H _) = p (H _) at this
      rw [pH, pH, A.polar] at this
      obtain ⟨rfl, e1, e2⟩ := this
      obtain ⟨z1, z2⟩ := z
      obtain ⟨w1, w2⟩ := w
      obtain rfl : z1 = w1 := e1
      have e3 : h ((z1, z2), r) = h ((z1, w2), r) := by
        rcases e2 with rfl | e2
        · exact h0 _ _ _
        · rw [show z2 = w2 from e2]
      have e4 : k = m := τi (h ((z1, z2), r)) k m (e.trans (congrArg _ e3.symm))
      subst e4
      rcases e2 with rfl | e2
      · change ω ^ (k : ℕ) * (c + ((0 : ℝ) : ℂ) * _) = ω ^ (k : ℕ) * (c + ((0 : ℝ) : ℂ) * _)
        simp
      · rw [show z2 = w2 from e2]
  let Z : C(T, ℂ) := quo.lift v fac
  have hZ (s : S) : Z (Q s) = v s := congrArg (fun k : C(S, ℂ) ↦ k s) (quo.lift_comp v fac)
  refine ⟨Z, fun y ↦ ?_, fun x t ↦ hZ (.inl (x, t)), fun y hy ↦ ?_⟩
  · obtain ⟨x | ⟨k, z⟩, rfl⟩ := Qs y
    · have : τ (Q (.inl x)) = Q (.inl (ρ x.1, x.2)) := (Kρ x.1 x.2).symm
      rw [this, hZ, hZ]; exact uw _
    · rw [hZ]
      fin_cases k
      · refine (hZ (.inr (1, z))).trans ?_
        change ω ^ 1 * _ = ω * (ω ^ 0 * _); ring
      · refine (hZ (.inr (2, z))).trans ?_
        change ω ^ 2 * _ = ω * (ω ^ 1 * _); ring
      · have : τ (Q (.inr (2, z))) = Q (.inr (0, z)) := D.three _
        refine (congrArg Z this).trans ((hZ _).trans ?_)
        change ω ^ 0 * _ = ω * (ω ^ 2 * _)
        rw [← mul_assoc, ← pow_succ', h3, pow_zero]
  · obtain ⟨x | ⟨k, z⟩, rfl⟩ := Qs y
    · exact ⟨x.1, x.2, (hZ (.inl x)).symm.trans hy, rfl⟩
    · exfalso
      rw [hZ] at hy
      have w0 : ω ≠ 0 := by rintro rfl; norm_num at h3
      have : c + ((z.2 : ℝ) : ℂ) * (u (a z.1) - c) = 0 :=
        (mul_eq_zero.1 (show ω ^ (k : ℕ) * _ = 0 from hy)).resolve_left (pow_ne_zero _ w0)
      have n := congrArg norm (eq_neg_of_add_eq_zero_left this)
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg z.2.2.1] at n
      have l := mul_le_of_le_one_left (norm_nonneg (u (a z.1) - c)) z.2.2.2
      linarith [near z.1]
end Data
end Chiral.Lifts
namespace Chiral.Begin
open Topology LensTower FreePlug Chiral.Carrier Chiral.Generic Chiral.Hep
open CapHomology.RealHandle (Face)
open scoped ComplexConjugate unitInterval
abbrev lens : C(L3, L9) := Chiral.Cap.lens
lemma q3_cont : Continuous q3 := covering3.toIsQuotientMap.continuous
def spin (g : G) : C(L3, L3) :=
  ⟨rotate g, covering3.toIsQuotientMap.continuous_iff.2 (q3_cont.comp (continuous_const_smul g))⟩
lemma spin_q3 (g : G) (x : S3) : spin g (q3 x) = q3 (g • x) := rfl
lemma spin_lens (g : G) (x : L3) : lens (spin g x) = lens x := by
  obtain ⟨x, rfl⟩ := covering3.toIsQuotientMap.surjective x
  exact covering9.map_smul g
lemma spin_mul (g h : G) (x : L3) : spin g (spin h x) = spin (g * h) x := by
  obtain ⟨x, rfl⟩ := covering3.toIsQuotientMap.surjective x
  exact congrArg q3 (mul_smul g h x).symm
lemma spin_one (x : L3) : spin 1 x = x := by
  obtain ⟨x, rfl⟩ := covering3.toIsQuotientMap.surjective x
  exact congrArg q3 (one_smul G x)
lemma mem_H (g : G) : g ∈ H ↔ ((g.val : ℂˣ) : ℂ) ^ 3 = 1 := by
  rw [H, Subgroup.mem_subgroupOf, mem_rootsOfUnity]
  exact Units.ext_iff.trans (by push_cast; rfl)
lemma spin_fix (g : G) (x : L3) : spin g x = x ↔ ((g.val : ℂˣ) : ℂ) ^ 3 = 1 := by
  have := rotate_eq_iff g 1 x
  rw [show rotate 1 x = x from spin_one x, QuotientGroup.eq_iff_div_mem, div_one, mem_H] at this
  exact this
lemma spin_three (g : G) (x : L3) : spin g (spin g (spin g x)) = x := by
  rw [spin_mul, spin_mul, spin_fix]
  have := LensBranch.root_pow g
  push_cast
  linear_combination this
lemma spin_pow {g : G} (hg : IsPrimitiveRoot (((g.val : ℂˣ) : ℂ) ^ 3) 3) (h : G) (x : L3) :
    ∃ k : ℕ, spin h x = (spin g)^[k] x ∧ ((h.val : ℂˣ) : ℂ) ^ 3 = (((g.val : ℂˣ) : ℂ) ^ 3) ^ k := by
  have h3 : (((h.val : ℂˣ) : ℂ) ^ 3) ^ 3 = 1 := by rw [← pow_mul]; exact LensBranch.root_pow h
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
def seed (p : Pl) : Two := (p.1 ^ 3 + conj p.2 ^ 6, -(p.1 * p.2 ^ 2))
lemma seed_rot {a : ℂ} (h : a ^ 9 = 1) (p : Pl) : seed (rot a p) = a ^ 3 • seed p := by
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
lemma seed_ok {p : Pl} (h : p ≠ 0) : seed p ∈ Ok := by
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
def seed3 : C(L3, Two) := by
  refine ⟨Quotient.lift (fun x : S3 ↦ seed (spot x)) ?_, ?_⟩
  · rintro x y ⟨g, rfl⟩
    have a3 : ((g.val.val : ℂˣ) : ℂ) ^ 3 = 1 := root_cube g
    change seed (spot (g.val • y)) = seed (spot y)
    rw [spot_smul, seed_rot (LensBranch.root_pow _), a3, one_smul]
  · refine covering3.toIsQuotientMap.continuous_iff.2 ?_
    change Continuous fun x : S3 ↦ seed (spot x)
    have := spot_cont
    unfold seed
    fun_prop
lemma seed3_spin (g : G) (x : L3) : seed3 (spin g x) = ((g.val : ℂˣ) : ℂ) ^ 3 • seed3 x := by
  obtain ⟨x, rfl⟩ := covering3.toIsQuotientMap.surjective x
  change seed (spot (g • x)) = _ • seed (spot x)
  rw [spot_smul, seed_rot (LensBranch.root_pow _)]
lemma seed3_ok (x : L3) : seed3 x ∈ Ok := by
  obtain ⟨x, rfl⟩ := covering3.toIsQuotientMap.surjective x
  exact seed_ok (spot_ne x)
lemma calm {g : G} (hg : IsPrimitiveRoot (((g.val : ℂˣ) : ℂ) ^ 3) 3) {a : C(Face 1, L3)}
    (ha : Function.Injective fun z ↦ lens (a z)) :
    ∃ (c : Two) (F : C(L3, Two)), c.1 ≠ 0 ∧
      (∀ (h : G) x, F (spin h x) = ((h.val : ℂˣ) : ℂ) ^ 3 • F x) ∧ (∀ x, F x ∈ Ok) ∧
      ∀ z, F (a z) = c := by
  obtain ⟨c, c1, H, h0, h1, hH⟩ := Hep.torus (seed3.comp a) fun z ↦ seed3_ok _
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
def down {f : Pl → ℂ} (w : Weight f) (c : ContinuousOn f {p | p ≠ 0}) : C(L3, ℂ) := by
  refine ⟨Quotient.lift (fun x : S3 ↦ f (spot x)) ?_, ?_⟩
  · rintro x y ⟨g, rfl⟩
    have a3 : ((g.val.val : ℂˣ) : ℂ) ^ 3 = 1 := root_cube g
    change f (spot (g.val • y)) = f (spot y)
    rw [spot_smul]
    exact (w _ (LensBranch.root_pow _) _).trans (by rw [a3, one_mul])
  · exact covering3.toIsQuotientMap.continuous_iff.2 (c.comp_continuous spot_cont spot_ne)
lemma down_q3 {f : Pl → ℂ} (w : Weight f) (c : ContinuousOn f {p | p ≠ 0}) (x : S3) :
    down w c (q3 x) = f (spot x) := rfl
lemma down_spin {f : Pl → ℂ} (w : Weight f) (c : ContinuousOn f {p | p ≠ 0}) (g : G) (x : L3) :
    down w c (spin g x) = ((g.val : ℂˣ) : ℂ) ^ 3 * down w c x := by
  obtain ⟨x, rfl⟩ := covering3.toIsQuotientMap.surjective x
  change f (spot (g • x)) = _ * f (spot x)
  rw [spot_smul]
  exact w _ (LensBranch.root_pow _) _
lemma spread (F : C(L3, ℂ)) : ∃ g : Pl → ℂ, Continuous g ∧ ∀ p, p ≠ 0 →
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
lemma fine {ω : ℂ} (h : IsPrimitiveRoot ω 3) (F : C(L3, ℂ))
    (hF : ∀ (g : G) x, F (spin g x) = ((g.val : ℂˣ) : ℂ) ^ 3 * F x) {ε : ℝ} (hε : 0 < ε) :
    ∃ g z w f k, Neck ω g ε z w f k ∧ ∀ x : S3, ‖f (spot x) - F (q3 x)‖ < ε := by
  obtain ⟨g, gc, ge⟩ := spread F
  have ne {p : Pl} (l : len p = 1) : p ≠ 0 := by
    rintro rfl
    simp [len, quad] at l
  obtain ⟨z, w, f, k, N⟩ := neck h gc (fun a ha p l ↦ by
    obtain ⟨b, rfl⟩ := nine_mem ha
    have p0 := ne l
    have r0 : rot (b.val : ℂˣ) p ≠ 0 := smul_ne_zero (Units.ne_zero b.val) p0
    have lr : len (rot (b.val : ℂˣ) p) = 1 := (len_turn ha p).trans l
    change g (rot (b.val : ℂˣ) p) = _
    rw [ge _ r0, ge _ p0, lr, l, dir_smul p0, ← spin_q3, hF]
    ring) hε
  refine ⟨g, z, w, f, k, N, fun x ↦ ?_⟩
  have := N.near (spot x) (spot_ne x)
  have u : unit (spot x) = spot x := by rw [unit, len_spot, inv_one, one_smul]
  rwa [u, ge _ (spot_ne x), len_spot, dir_spot, Complex.ofReal_one, one_mul] at this
end Chiral.Begin
namespace Chiral.Begin
open Topology LensTower FreePlug Chiral.Carrier Chiral.Generic Chiral.Hep Chiral.Lifts GlueCover
open CapHomology CapHomology.RealHandle
open scoped ComplexConjugate unitInterval
lemma lens_eq {x y : L3} (h : lens x = lens y) : ∃ g : G, x = spin g y := by
  obtain ⟨a, rfl⟩ := covering3.toIsQuotientMap.surjective x
  obtain ⟨b, rfl⟩ := covering3.toIsQuotientMap.surjective y
  obtain ⟨g, k⟩ := Quotient.exact h
  exact ⟨g, congrArg q3 k.symm⟩
lemma lens_onto : Function.Surjective lens := by
  intro y
  obtain ⟨a, rfl⟩ := covering9.toIsQuotientMap.surjective y
  exact ⟨q3 a, rfl⟩
variable {W T : Type} [TopologicalSpace W] [TopologicalSpace T]
  {A : Adjunction W L9 1} {p : C(T, W)} {e : C(L3, T)} {τ : C(T, T)} {g : G}
structure Over (A : Adjunction W L9 1) (p : C(T, W)) (e : C(L3, T)) (τ : C(T, T)) (ω : ℂ)
    (K : C(L3 × I, T)) (Z : C(T, ℂ)) (t : C(L3, ℂ)) (f : C(L3, ℂ)) : Prop where
  init : ∀ x, K (x, 0) = e x
  foot : ∀ x s, p (K (x, s)) = A.collar (lens x, s)
  inj : Function.Injective K
  turn : ∀ x, Z (τ x) = ω * Z x
  collar : ∀ x s, Z (K (x, s)) = f x
  zero : ∀ y, Z y = 0 → ∃ x s, f x = 0 ∧ y = K (x, s)
  weight : ∀ (h : G) x, t (spin h x) = ((h.val : ℂˣ) : ℂ) ^ 3 * t x
  slit : ∀ x, f x = 0 → t x ^ 3 ∈ Complex.slitPlane
  off : ∀ x, f x = 0 → ∀ z, A.attach z ≠ lens x
lemma section_over [T2Space T] {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (hg : ((g.val : ℂˣ) : ℂ) ^ 3 = ω)
    (D : Data A p lens e τ (spin g)) (onto : Function.Surjective p) :
    ∃ (b z w f k : Pl → ℂ) (ε : ℝ) (N : Neck ω b ε z w f k) (K : C(L3 × I, T)) (Z : C(T, ℂ)) (t : C(L3, ℂ)),
      Over A p e τ ω K Z t (down N.weight_f fun p hp ↦ (N.smooth_f p hp).continuousAt.continuousWithinAt) := by
  have hgp : IsPrimitiveRoot (((g.val : ℂˣ) : ℂ) ^ 3) 3 := hg ▸ hω
  obtain ⟨K, K0, Kp, Kρ, Ki⟩ := D.collar
  let s0 : S1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨t0, ht0⟩ := onto (A.handle (((0, (0, 0)), s0), 0))
  obtain ⟨h, hp, h0⟩ := D.handle s0 t0 ht0
  obtain ⟨a, qa, Ka⟩ := D.attach K0 Kp hp
  have ia : Function.Injective fun z ↦ lens (a z) := fun x y k ↦
    A.solidTori.injective ((qa x).symm.trans (k.trans (qa y)))
  obtain ⟨c, F, c1, Fw, Fo, Fa⟩ := calm hgp ia
  let F1 : C(L3, ℂ) := ⟨fun x ↦ (F x).1, by fun_prop⟩
  let F2 : C(L3, ℂ) := ⟨fun x ↦ (F x).2, by fun_prop⟩
  let C1 : Set L3 := {x | F2 x ^ 3 ∈ Complex.slitPlane}ᶜ ∪ {x | lens x ∈ Set.range A.attach}
  have cC : IsCompact C1 := by
    refine IsClosed.isCompact (IsClosed.union ?_ ?_)
    · exact (Complex.isOpen_slitPlane.preimage (F2.continuous.pow 3)).isClosed_compl
    · exact (isCompact_range A.attach.continuous).isClosed.preimage lens.continuous
  have nz : ∀ x ∈ C1, F1 x ≠ 0 := by
    rintro x (hx | ⟨z, hz⟩) k
    · rcases Fo x with o | o
      · exact o k
      · exact hx o
    · obtain ⟨b, rfl⟩ := lens_eq (hz.symm.trans (qa z).symm)
      have : F1 (spin b (a z)) = ((b.val : ℂˣ) : ℂ) ^ 3 * c.1 := by
        change (F (spin b (a z))).1 = _
        rw [Fw, Fa]; rfl
      rw [this] at k
      exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) c1 k
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ > 0, ∀ x ∈ C1, δ ≤ ‖F1 x‖ := by
    rcases C1.eq_empty_or_nonempty with k | k
    · exact ⟨1, one_pos, by simp [k]⟩
    · obtain ⟨x, hx, mx⟩ := cC.exists_isMinOn k (f := fun x ↦ ‖F1 x‖) (by fun_prop)
      exact ⟨‖F1 x‖, norm_pos_iff.2 (nz x hx), mx⟩
  obtain ⟨b, z, w, f, k, N, near⟩ := fine hω F1 (fun h x ↦ congrArg Prod.fst (Fw h x))
    (lt_min δ0 (norm_pos_iff.2 c1))
  have near' (x : L3) : ‖down N.weight_f (fun p hp ↦
      (N.smooth_f p hp).continuousAt.continuousWithinAt) x - F1 x‖ < min δ ‖c.1‖ := by
    obtain ⟨x, rfl⟩ := covering3.toIsQuotientMap.surjective x
    exact near x
  obtain ⟨Z, Zt, ZK, Z0⟩ := D.fill hω.pow_eq_one lens_onto Kp Kρ Ki hp h0 Ka
    (u := down N.weight_f fun p hp ↦ (N.smooth_f p hp).continuousAt.continuousWithinAt) (c := c.1)
    (fun x ↦ (down_spin _ _ g x).trans (by rw [hg])) (fun z ↦ by
      have := (near' (a z)).trans_le (min_le_right _ _)
      rwa [show F1 (a z) = c.1 from congrArg Prod.fst (Fa z)] at this)
  have out {x : L3} (hx : down N.weight_f (fun p hp ↦
      (N.smooth_f p hp).continuousAt.continuousWithinAt) x = 0) : x ∉ C1 := fun hc ↦ by
    have := (near' x).trans_le (min_le_left _ _)
    rw [hx, zero_sub, norm_neg] at this
    exact this.not_ge (hδ x hc)
  refine ⟨b, z, w, f, k, _, N, K, Z, F2, K0, Kp, Ki, Zt, ZK, Z0, fun h x ↦ congrArg Prod.snd (Fw h x),
    fun x hx ↦ ?_, fun x hx z hz ↦ ?_⟩
  · by_contra k
    exact out hx (.inl k)
  · exact out hx (.inr ⟨z, hz⟩)
end Chiral.Begin
namespace Chiral.Generic
open Topology LensTower Chiral.Carrier Chiral.Begin
def lens3 (i : Pole) (u : Tri) := q9 (dir (face i u))
lemma dir_face_cont (i : Pole) : Continuous fun u ↦ dir (face i u) :=
  dir_cont.comp_continuous (face_smooth i).continuous (face_ne i)
lemma dir_face_open (i : Pole) : IsOpenEmbedding fun u ↦ dir (face i u) := by
  let U : Set S3 := {x | 0 < depth i (spot x)}
  have hU : IsOpen U := isOpen_lt continuous_const ((depth_smooth i).continuous.comp spot_cont)
  have inj (u) : project i (spot (dir (face i u))) = u := by
    rw [spot_dir (face_ne _ _), project_scale _ _ (inv_ne_zero (len_pos (face_ne _ _)).ne'), project_face]
  have mem (u) : dir (face i u) ∈ U := by
    change 0 < depth i (spot (dir (face i u)))
    rw [spot_dir (face_ne _ _), depth_scale, depth_face, mul_one]
    exact inv_pos.2 (len_pos (face_ne _ _))
  refine .of_continuous_injective_isOpenMap (dir_face_cont i)
    (Function.LeftInverse.injective (g := project i ∘ spot) inj) fun O hO ↦ ?_
  have e : (fun u ↦ dir (face i u)) '' O = U ∩ (project i ∘ spot) ⁻¹' O := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨mem u, by change project i _ ∈ O; rwa [inj]⟩
    · rintro ⟨hx, ho⟩
      have h : 0 < depth i (spot x) := hx
      refine ⟨_, ho, ?_⟩
      change dir (face i (project i (spot x))) = x
      rw [← dir_pos (face_ne _ _) h, face_project h.ne', dir_spot]
  rw [e]
  refine ContinuousOn.isOpen_inter_preimage (fun x hx ↦ ?_) hU hO
  exact ((project_smooth (show 0 < depth i (spot x) from hx).ne').continuousAt.comp
    spot_cont.continuousAt).continuousWithinAt
def Lens3 (q : Tri → L9) (_ : Tri) : Prop := ∃ i, q = lens3 i
lemma Lens3.soft : Soft Lens3 where
  emb := by
    rintro _ u ⟨i, rfl⟩
    obtain ⟨e, hu, he⟩ := covering9.isCoveringMap.isLocalHomeomorph.comp
      (dir_face_open i).isLocalHomeomorph u
    exact ⟨e, hu, fun x _ ↦ ⟨(congrFun he x).symm, i, rfl⟩⟩
  join := by
    rintro _ u _ v ⟨i, rfl⟩ ⟨j, rfl⟩ e
    obtain ⟨a, r, a9, hr, e⟩ := nine_eq (face_ne i u) (face_ne j v) e
    have k : rot a (face i u) = r⁻¹ • face j v := by rw [e, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    have p : 0 < depth j (rot a (face i u)) := by
      rw [k, depth_scale, depth_face, mul_one]; exact inv_pos.2 hr
    have d : ContDiff ℝ 1 (rot a ∘ face i) :=
      (rot_smooth a).comp ((face_smooth i).of_le (by norm_num))
    refine ⟨project j ∘ (rot a ∘ face i), (project_smooth p.ne').comp u d.contDiffAt, ?_, ?_⟩
    · change project j (rot a (face i u)) = v
      rw [k, project_scale _ _ (inv_pos.2 hr).ne', project_face]
    · have c := ((depth_smooth j).comp d).continuous
      filter_upwards [(isOpen_lt (continuous_const (y := (0 : ℝ))) c).mem_nhds (x := u) p] with t ht
      have ht' : 0 < depth j (rot a (face i t)) := ht
      change q9 (dir (face j (project j (rot a (face i t))))) = q9 (dir (face i t))
      rw [← dir_pos (face_ne _ _) ht', face_project ht'.ne', q9_rot a9 (face_ne i t)]
end Chiral.Generic
namespace Chiral.Fit
open Topology LensTower LensTower.Cyclic FreePlug GlueCover DoubleCyl Chiral.Cap Chiral.Cap.Principal
  Chiral.Carrier Chiral.Generic Chiral.Lifts Chiral.Begin
open scoped ComplexConjugate unitInterval
variable (R : SmoothData) {b : R.surgery.trace.W}
  (χ : FundamentalGroup R.surgery.trace.W b →* Deck) (hs : Function.Surjective χ)
lemma seam_root (i : Fin 2) : ∃ g : G, IsPrimitiveRoot (((g.val : ℂˣ) : ℂ) ^ 3) 3 ∧
    ∀ x, seamHom R χ hs i generator • x = spin g x := by
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (seamHom R χ hs i generator)
  refine ⟨g, ?_, fun x ↦ ?_⟩
  · have three : (((g.val : ℂˣ) : ℂ) ^ 3) ^ 3 = 1 := by rw [← pow_mul]; exact LensBranch.root_pow g
    have one : ((g.val : ℂˣ) : ℂ) ^ 3 ≠ 1 := fun k ↦ by
      have := (mem_H g).2 k
      rw [← QuotientGroup.eq_one_iff, hg, ← (seamHom R χ hs i).map_one] at this
      exact generator_ne (seam_inj R χ hs i this)
    exact IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime three one)
  · obtain ⟨x, rfl⟩ := covering3.toIsQuotientMap.surjective x
    rw [← hg]
    exact smul_q3 g x
lemma gen_cases (k : Deck) : k = 1 ∨ k = generator ∨ k = generator ^ 2 := by
  revert k; decide
lemma gen_pow (i j : Fin 3) (h : generator ^ (i : ℕ) = generator ^ (j : ℕ)) : i = j := by
  revert i j; decide
lemma drop_onto : Function.Surjective (drop R.surgery.trace χ) := fun x ↦ by
  have h : Nat.card (pr χ ⁻¹' {x}) ≠ 0 := by rw [Cyclic.degree]; decide
  obtain ⟨z, hz⟩ := (Nat.card_pos_iff.1 (Nat.pos_of_ne_zero h)).1
  exact ⟨z, hz⟩
lemma data {g : G} (hg : ∀ x, seamHom R χ hs 0 generator • x = spin g x) :
    Data (R.surgery.trace.A false) (drop R.surgery.trace χ) Begin.lens (ends R χ hs 0)
      (shift R χ generator) (spin g) where
  cov := HandleChart.cyclicCover (R.surgery.trace.A false) χ
  square := edge R χ hs 0
  above _ := rfl
  turn := spin_lens g
  free x h := generator_ne (shift_cancel R χ x (h.trans (shift_one R χ x).symm))
  three x := by
    rw [← shift_mul, ← shift_mul]
    exact (congrArg (fun k ↦ shift R χ k x) (by decide)).trans (shift_one R χ x)
  fibre := by
    intro x y h
    have e : x = shift R χ (x.tag * y.tag⁻¹) y := by
      obtain ⟨p, s⟩ := x
      obtain ⟨q, r⟩ := y
      obtain rfl : p = q := h
      simp [shift]
    rcases gen_cases (x.tag * y.tag⁻¹) with k | k | k <;> rw [k] at e
    · exact .inl (e.trans (shift_one R χ y))
    · exact .inr (.inl e)
    · rw [pow_two, shift_mul] at e
      exact .inr (.inr e)
  comm x := by rw [← hg, end_shift]
def turns (j : Fin 3) : Top R χ hs → Top R χ hs := step R χ hs (generator ^ (j : ℕ))
lemma turns_ok : Turns (projection R χ hs) (turns R χ hs) where
  cont j := (step R χ hs _).continuous
  foot j y := step_preserves R χ hs _ y
  all y x h := by
    obtain ⟨k, hk⟩ := (fiber R χ hs x y).1 h.symm
    rcases gen_cases k with rfl | rfl | rfl
    · exact ⟨0, hk⟩
    · exact ⟨1, by rw [turns, Fin.val_one, pow_one]; exact hk⟩
    · exact ⟨2, hk⟩
  one i j y h := gen_pow i j (step_free R χ hs y h)
variable {R χ hs} {u : C(Total χ, ℂ)} {c : Fin 2 → ℂ ≃L[ℝ] ℂ} {f Z : Fin 2 → Pl → ℂ} {η ω : ℂ}
  (h : ∀ i, Lip η (f i) (Z i)) (hη : η ^ 3 = 1) {g : Fin 2 → G}
  (hg : ∀ i x, seamHom R χ hs i generator • x = spin (g i) x)
include hg in
lemma plug_root (i : Fin 2) : root (plugHom R χ hs i generator) = (((g i).val : ℂˣ) : ℂ) ^ 3 := by
  have h1 : (1 : ℂ) ^ 3 = 1 := one_pow 3
  obtain ⟨x, hx⟩ : ∃ x : S3, cap 1 (place x 1) ≠ 0 := by
    have p0 : ((1, 0) : Pl) ≠ 0 := fun k ↦ one_ne_zero (congrArg Prod.fst k)
    refine ⟨dir (1, 0), fun k ↦ ?_⟩
    have q0 := place_ne (dir (1, 0)) one_pos
    have q2 : (place (dir (1, 0)) 1).2 = 0 := by
      rw [place, spot_dir p0]; simp
    rw [cap, CapForm.low, cub, q2] at k
    have k' : (place (dir (1, 0)) 1).1 ^ 3 = 0 := by simpa using k
    exact q0 (Prod.ext (pow_eq_zero_iff (by decide) |>.1 k') q2)
  have e := rim_shift R χ hs i generator (q3 x)
  rw [hg i, spin_q3] at e
  have := congrArg (plug h1) e
  rw [plug_smul, rim_value, rim_value, place_smul] at this
  have w := cap_weight 1 _ (LensBranch.root_pow (g i)) (place x 1)
  exact mul_right_cancel₀ hx (this.symm.trans w)
include hg in
lemma glob_step (hu : ∀ x, u (shift R χ generator x) = ω * u x)
    (hc : ∀ i v, c i ((((g i).val : ℂˣ) : ℂ) ^ 3 * v) = ω * c i v) (y : Top R χ hs) :
    glob (both (ends R χ hs)) u c h hη (step R χ hs generator y) =
      ω * glob (both (ends R χ hs)) u c h hη y := by
  refine DoubleCyl.cases (P := fun y ↦ glob (both (ends R χ hs)) u c h hη (step R χ hs generator y) =
      ω * glob (both (ends R χ hs)) u c h hη y) _ _ y hu ?_ ?_
  · rintro ⟨i, a⟩
    change c i (plug hη (plugHom R χ hs i generator • a)) = ω * c i (plug hη a)
    rw [plug_smul, plug_root hg, hc]
  · rintro ⟨i, x⟩ t
    obtain ⟨x, rfl⟩ := covering3.toIsQuotientMap.surjective x
    rw [step_center, ← mid_center, ← mid_center]
    change glob _ u c h hη (mid _ _ ((i, seamHom R χ hs i generator • q3 x), t.val)) = _
    rw [hg i, spin_q3, glob_mid, glob_mid]
    have a := LensBranch.root_pow (g i)
    rw [Generic.band, Generic.band]
    split_ifs with l
    · have e1 : (both (ends R χ hs)) (i, q3 (g i • x)) =
          shift R χ generator (both (ends R χ hs) (i, q3 x)) := by
        change ends R χ hs i (q3 (g i • x)) = shift R χ generator (ends R χ hs i (q3 x))
        rw [← end_shift, hg i, spin_q3]
      have e2 : f i (spot (g i • x)) = (((g i).val : ℂˣ) : ℂ) ^ 3 * f i (spot x) :=
        (h i).weight_f _ a (spot x)
      rw [e1, hu, e2, hc]
      ring
    · have e2 : Z i (place (g i • x) t.val) = (((g i).val : ℂˣ) : ℂ) ^ 3 * Z i (place x t.val) := by
        rw [place_smul]; exact (h i).weight_Z _ a (place x t.val)
      rw [e2, hc]
end Chiral.Fit
namespace Chiral.Box
open Topology Metric
abbrev Sph := ↥(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
open NormedSpace
def coords : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℂ × ℝ := ContinuousLinearEquiv.ofFinrankEq (by simp)
def point (s : Sph) := normalize (coords s)
lemma point_ne (s : Sph) : coords s ≠ 0 := coords.map_ne_zero_iff.2 (ne_zero_of_mem_unit_sphere s)
lemma point_cont : Continuous point := by
  have c := coords.continuous.comp (continuous_subtypeVal (p := fun x ↦ x ∈ sphere 0 1))
  exact (c.norm.inv₀ fun s ↦ norm_ne_zero_iff.2 (point_ne s)).smul c
def bd (s : Sph) := (point s).1
def ht (s : Sph) := (point s).2
lemma bd_cont : Continuous bd := point_cont.fst
lemma ht_cont : Continuous ht := point_cont.snd
lemma bd_max (s : Sph) : max ‖bd s‖ |ht s| = 1 := by
  have h : ‖point s‖ = 1 := norm_normalize (point_ne s)
  rwa [Prod.norm_def, Real.norm_eq_abs] at h
lemma bd_le (s : Sph) : ‖bd s‖ ≤ 1 := (le_max_left _ _).trans (bd_max s).le
lemma ht_le (s : Sph) : |ht s| ≤ 1 := (le_max_right _ _).trans (bd_max s).le
lemma point_inv (s : Sph) : normalize (coords.symm (point s)) = s.val := by
  change NormedSpace.normalize (coords.symm (‖coords s‖⁻¹ • coords s)) = _
  rw [ map_smul, coords.symm_apply_apply,
    normalize_smul_of_pos (inv_pos.2 (norm_pos_iff.2 (point_ne s)))]
  exact normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.1 s.2)
lemma bd_inj {s t : Sph} (a : bd s = bd t) (b : ht s = ht t) : s = t := by
  have e : point s = point t := Prod.ext a b
  exact Subtype.ext (by rw [← point_inv s, e, point_inv])
lemma bd_onto {q : ℂ} {h : ℝ} (e : max ‖q‖ |h| = 1) : ∃ s, bd s = q ∧ ht s = h := by
  have n : ‖(q, h)‖ = 1 := by rwa [Prod.norm_def, Real.norm_eq_abs]
  have a : coords.symm (q,h) ≠ 0 :=
    coords.symm.map_ne_zero_iff.2 (norm_pos_iff.1 (by rw [n]; exact one_pos))
  let s : Sph := ⟨normalize (coords.symm (q,h)), mem_sphere_zero_iff_norm.2 (norm_normalize a)⟩
  refine ⟨s, Prod.ext_iff.1 (show point s = (q,h) from ?_)⟩
  change normalize (coords (‖coords.symm (q,h)‖⁻¹ • coords.symm (q,h))) = _
  rw [map_smul, coords.apply_symm_apply, normalize_smul_of_pos (inv_pos.2 (norm_pos_iff.2 a))]
  exact normalize_eq_self_of_norm_eq_one n
def pull (r t : ℝ) : ℝ := 1 + (Real.exp t - 1) * (max (r - 1 / 2) 0 / max r (1 / 2))
lemma pull_cont : Continuous fun p : ℝ × ℝ ↦ pull p.1 p.2 := by
  have a : Continuous (fun p : ℝ × ℝ ↦ max (p.1 - 1 / 2) 0) := by fun_prop
  have b : Continuous (fun p : ℝ × ℝ ↦ max p.1 (1 / 2)) := by fun_prop
  have n (p : ℝ × ℝ) : max p.1 (1 / 2) ≠ 0 :=
    (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (le_max_right _ _)).ne'
  exact continuous_const.add (((Real.continuous_exp.comp continuous_snd).sub continuous_const).mul (a.div b n))
lemma pull_low {r t : ℝ} (h : r ≤ 1 / 2) : pull r t = 1 := by
  rw [pull, max_eq_right (by linarith), zero_div, mul_zero, add_zero]
lemma pull_high {r t : ℝ} (h : 1 / 2 ≤ r) : pull r t * r = 1 / 2 + Real.exp t * (r - 1 / 2) := by
  rw [pull, max_eq_left (by linarith), max_eq_left h]
  have : r ≠ 0 := by intro k; rw [k] at h; norm_num at h
  field_simp; ring
lemma pull_pos {r t : ℝ} : 0 < pull r t := by
  rcases le_total r (1 / 2) with h | h
  · rw [pull_low h]; exact one_pos
  · have := pull_high (t := t) h
    have k : 0 < pull r t * r := by
      rw [this]; have := mul_nonneg (Real.exp_pos t).le (sub_nonneg.2 h); linarith
    exact (pos_iff_pos_of_mul_pos k).2 (by linarith)
def box (p : Sph × ℝ) : ℂ × ℝ := ((pull ‖bd p.1‖ p.2 : ℝ) * bd p.1, Real.exp p.2 * ht p.1)
lemma box_cont : Continuous box :=
  ((Complex.continuous_ofReal.comp (pull_cont.comp
    ((bd_cont.comp continuous_fst).norm.prodMk continuous_snd))).mul
      (bd_cont.comp continuous_fst)).prodMk
    ((Real.continuous_exp.comp continuous_snd).mul (ht_cont.comp continuous_fst))
lemma box_zero (s : Sph) : box (s, 0) = (bd s, ht s) := by
  simp [box, pull]
lemma box_fst (s : Sph) (t : ℝ) : ‖(box (s, t)).1‖ = pull ‖bd s‖ t * ‖bd s‖ := by
  rw [box, norm_mul, Complex.norm_real, Real.norm_of_nonneg pull_pos.le]
lemma box_snd (s : Sph) (t : ℝ) : |(box (s, t)).2| = Real.exp t * |ht s| := by
  rw [box, abs_mul, abs_of_pos (Real.exp_pos t)]
lemma box_level (s : Sph) (t : ℝ) :
    max |(box (s, t)).2| (2 * ‖(box (s, t)).1‖ - 1) = Real.exp t := by
  have e := Real.exp_pos t
  have a := bd_le s
  have b := ht_le s
  rw [box_fst, box_snd]
  refine le_antisymm (max_le (mul_le_of_le_one_right e.le b) ?_) ?_
  · rcases le_total ‖bd s‖ (1 / 2) with h | h
    · rw [pull_low h]; linarith
    · rw [pull_high h]; nlinarith
  · rcases max_choice ‖bd s‖ |ht s| with k | k
    · rw [bd_max] at k
      refine le_max_of_le_right ?_
      rw [← k, pull_high (by norm_num)]; linarith
    · rw [bd_max] at k
      refine le_max_of_le_left ?_
      rw [← k, mul_one]
def flow (p : ℂ × ℝ) (t : ℝ) := ((pull ‖p.1‖ t : ℝ) * p.1, Real.exp t * p.2)
def level (p : ℂ × ℝ) := max |p.2| (2 * ‖p.1‖ - 1)
lemma flow_back (p : ℂ × ℝ) (t : ℝ) : flow (flow p t) (-t) = p := by
  have n : ‖(flow p t).1‖ = pull ‖p.1‖ t * ‖p.1‖ := by
    rw [flow, norm_mul, Complex.norm_real, Real.norm_of_nonneg pull_pos.le]
  have r : pull ‖(flow p t).1‖ (-t) * pull ‖p.1‖ t = 1 := by
    rw [n]
    rcases le_total ‖p.1‖ (1 / 2) with h | h
    · rw [pull_low h, one_mul, pull_low h, one_mul]
    · have m : 1 / 2 ≤ pull ‖p.1‖ t * ‖p.1‖ := by
        rw [pull_high h]; exact le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 h))
      apply mul_right_cancel₀ (by linarith : ‖p.1‖ ≠ 0)
      rw [mul_assoc, pull_high m, pull_high h, add_sub_cancel_left, ← mul_assoc, ← Real.exp_add,
        neg_add_cancel, Real.exp_zero]; ring
  refine Prod.ext ?_ ?_
  · change (pull ‖(flow p t).1‖ (-t) : ℝ) * ((pull ‖p.1‖ t : ℝ) * p.1) = _
    rw [← mul_assoc, ← Complex.ofReal_mul, r, Complex.ofReal_one, one_mul]
  · change Real.exp (-t) * (Real.exp t * p.2) = _
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
lemma flow_level (p : ℂ × ℝ) (t : ℝ) : level (flow p t) = Real.exp t * level p := by
  have e := Real.exp_pos t
  rw [flow, level, level, abs_mul, abs_of_pos e, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg pull_pos.le, mul_max_of_nonneg _ _ e.le]
  rcases le_total ‖p.1‖ (1 / 2) with a | a
  · rw [pull_low a, one_mul]
    have h : 2 * ‖p.1‖ - 1 ≤ 0 := by linarith
    have n := mul_nonneg e.le (abs_nonneg p.2)
    rw [max_eq_left (h.trans n), max_eq_left ((mul_nonpos_of_nonneg_of_nonpos e.le h).trans n)]
  · rw [pull_high a]
    ring_nf
lemma box_open : IsOpenEmbedding box := by
  let K := Prod.map point (id : ℝ → ℝ)
  have k : IsEmbedding K :=
    (point_cont.isClosedEmbedding (fun _ _ h ↦ bd_inj (congrArg Prod.fst h)
      (congrArg Prod.snd h))).isEmbedding.prodMap IsEmbedding.id
  let back (z : ℂ × ℝ) := (flow z (-Real.log (level z)), Real.log (level z))
  have a (x : Sph × ℝ) : 0 < level (box x) ∧ back (box x) = K x := by
    obtain ⟨s,t⟩ := x
    have l : level (box (s,t)) = Real.exp t := box_level s t
    unfold back
    rw [l, Real.log_exp]
    exact ⟨Real.exp_pos t, Prod.ext (flow_back (point s) t) rfl⟩
  have inj : Function.Injective box := fun x y e ↦ k.injective (by
    rw [← (a x).2, ← (a y).2, e])
  refine .of_continuous_injective_isOpenMap box_cont inj fun U hU ↦ ?_
  obtain ⟨V, oV, e⟩ := k.isInducing.isOpen_iff.1 hU
  have eq : box '' U = {z | 0 < level z} ∩ back ⁻¹' V := by
    rw [← e]
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨(a x).1, ?_⟩
      change back (box x) ∈ V
      rw [(a x).2]; exact hx
    · rintro ⟨hz, hv⟩
      have hz : 0 < level z := hz
      let y := flow z (-Real.log (level z))
      have l : level y = 1 := by
        unfold y
        rw [flow_level, Real.exp_neg, Real.exp_log hz, inv_mul_cancel₀ hz.ne']
      have m : max ‖y.1‖ |y.2| = 1 := by
        unfold level at l
        rw [max_def] at l ⊢
        split_ifs at l ⊢ <;> linarith
      obtain ⟨s, hs, ht⟩ := bd_onto m
      have sy : point s = y := Prod.ext hs ht
      refine ⟨(s, Real.log (level z)), ?_, ?_⟩
      · change (point s, Real.log (level z)) ∈ V
        rw [sy]; exact hv
      · change flow (point s) _ = z
        rw [sy]; simpa only [neg_neg] using flow_back z (-Real.log (level z))
  have c : Continuous level := by unfold level; fun_prop
  rw [eq]
  refine ContinuousOn.isOpen_inter_preimage ?_ (isOpen_lt continuous_const c) oV
  have l : ContinuousOn (fun z ↦ Real.log (level z)) {z | 0 < level z} :=
    c.continuousOn.log fun z hz ↦ (show 0 < level z from hz).ne'
  have p := pull_cont.comp_continuousOn (continuous_fst.norm.continuousOn.prodMk l.neg)
  exact (((Complex.continuous_ofReal.comp_continuousOn p).mul continuousOn_fst).prodMk
    ((l.neg.rexp).mul continuousOn_snd)).prodMk l
lemma box_neg (s : Sph) {t : ℝ} (h : t < 0) : ‖(box (s, t)).1‖ < 1 ∧ |(box (s, t)).2| < 1 := by
  have l := box_level s t
  have e : Real.exp t < 1 := Real.exp_lt_one_iff.2 h
  exact ⟨by linarith [le_max_right |(box (s, t)).2| (2 * ‖(box (s, t)).1‖ - 1)],
    by linarith [le_max_left |(box (s, t)).2| (2 * ‖(box (s, t)).1‖ - 1)]⟩
lemma box_pos (s : Sph) {t : ℝ} (h : 0 < t) :
    ¬ (‖(box (s, t)).1‖ ≤ 1 ∧ |(box (s, t)).2| ≤ 1) := by
  rintro ⟨a, b⟩
  have l := box_level s t
  have e : 1 < Real.exp t := Real.one_lt_exp_iff.2 h
  have := max_le b (show 2 * ‖(box (s, t)).1‖ - 1 ≤ 1 by linarith)
  linarith
lemma box_pole {q : ℂ} (hq : ‖q‖ < 1 / 2) {e : ℝ} (he : |e| = 1) :
    ∃ s, ∀ t, box (s, t) = (q, Real.exp t * e) := by
  obtain ⟨s, a, b⟩ := bd_onto (q := q) (h := e) (by rw [he]; exact max_eq_right (by linarith))
  refine ⟨s, fun t ↦ ?_⟩
  rw [box, a, b, pull_low hq.le, Complex.ofReal_one, one_mul]
end Chiral.Box
namespace Chiral.Carrier
open Topology
variable {N M : Type} [TopologicalSpace N] [TopologicalSpace M]
lemma slit_section {π : C(N, M)} (lh : IsLocalHomeomorph π) (sur : Function.Surjective π)
    {ω : ℂ} (h : IsPrimitiveRoot ω 3) {σ : N → N} (foot : ∀ x, π (σ x) = π x)
    (all : ∀ x y, π x = π y → x = y ∨ x = σ y ∨ x = σ (σ y))
    (t : C(N, ℂ)) (e : ∀ x, t (σ x) = ω * t x)
    {U : Set M} (hU : ∀ x, π x ∈ U → t x ^ 3 ∈ Complex.slitPlane) :
    ∃ s : M → N, ContinuousOn s U ∧ ∀ y, π (s y) = y := by
  let g (x : N) := (t x ^ 3) ^ (3⁻¹ : ℂ)
  have turn (x : N) : g (σ x) = g x := by simp [g, e, mul_pow, h.pow_eq_one]
  have ex (y : M) : ∃ x, π x = y ∧ t x = g x := by
    obtain ⟨x, rfl⟩ := sur y
    by_cases n : t x = 0
    · exact ⟨x, rfl, by simp [g, n, Complex.zero_cpow]⟩
    have q : (g x / t x) ^ 3 = 1 := by rw [div_pow, show g x ^ 3 = _ from Chiral.Generic.cube_root _, div_self (pow_ne_zero _ n)]
    obtain ⟨k, hk, eq⟩ := h.eq_pow_of_pow_eq_one q
    have eq := ((div_eq_iff n).1 eq.symm).symm
    interval_cases k
    · exact ⟨x, rfl, by simpa using eq⟩
    · exact ⟨σ x, foot x, by rw [turn, e]; simpa [mul_comm] using eq⟩
    · exact ⟨σ (σ x), (foot _).trans (foot _), by rw [turn, turn, e, e, ← mul_assoc, ← pow_two]; simpa [mul_comm] using eq⟩
  choose s ps ts using ex
  refine ⟨s, fun y hy ↦ ContinuousAt.continuousWithinAt ?_, ps⟩
  set x := s y
  have py : π x = y := ps y
  have sl := hU x (py ▸ hy)
  have n : t x ≠ 0 := fun k ↦ Complex.slitPlane_ne_zero sl (by simp [k])
  have away (j : ℕ) (hj : 0 < j) (hj' : j < 3) : ∀ᶠ p in 𝓝 x, g p ≠ ω ^ j * t p := by
    apply (ContinuousAt.ne_iff_eventually_ne (f := g) (g := fun p ↦ ω ^ j * t p)
      ((t.continuous.continuousAt.pow 3).cpow continuousAt_const sl)
      (continuousAt_const.mul t.continuous.continuousAt)).1
    intro a
    apply h.pow_ne_one_of_pos_of_lt hj.ne' hj'
    exact mul_right_cancel₀ n (a.symm.trans ((ts y).symm.trans (one_mul _).symm))
  have same : ∀ᶠ p in 𝓝 x, s (π p) = p := by
    filter_upwards [away 1 (by decide) (by decide), away 2 (by decide) (by decide)] with p a b
    have t' := ts (π p)
    rcases all _ p (ps (π p)) with k | k | k
    · exact k
    · rw [k, e, turn] at t'
      exact absurd (by rw [pow_one]; exact t'.symm) a
    · rw [k, e, e, turn, turn,
        ← mul_assoc, ← pow_two] at t'
      exact absurd t'.symm b
  change Filter.Tendsto s (𝓝 y) (𝓝 x)
  rw [← py, ← lh.map_nhds_eq x, Filter.tendsto_map'_iff]
  exact Filter.tendsto_id.congr' (same.mono fun _ h ↦ h.symm)
end Chiral.Carrier
namespace Chiral.Column
open Topology DoubleCyl
open scoped unitInterval
variable {Q L E W C : Type} [TopologicalSpace Q] [TopologicalSpace L] [TopologicalSpace E]
  [TopologicalSpace W] [TopologicalSpace C] (f : C(Fin 2 × L, W)) (g : C(Fin 2 × L, C))
  (i : Fin 2 → C(Q, L)) (k : C(Q × I, W))
def clip (t : ℝ) : I := Set.projIcc 0 1 zero_le_one t
lemma clip_cont : Continuous clip := continuous_projIcc (h := zero_le_one)
lemma clip_val {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : (clip t : ℝ) = t := by
  rw [clip, Set.projIcc_of_mem _ ⟨h0, h1⟩]
lemma clip_zero {t : ℝ} (h : t ≤ 0) : clip t = 0 := Set.projIcc_of_le_left _ h
lemma clip_one {t : ℝ} (h : 1 ≤ t) : clip t = 1 := Set.projIcc_of_right_le _ h
def col (z : Q × ℝ) : D f g :=
  if z.2 ≤ 0 then mid f g ((0, i 0 z.1), clip (-z.2))
  else if z.2 ≤ 1 then left f g (k (z.1, clip z.2)) else mid f g ((1, i 1 z.1), clip (z.2 - 1))
variable {f g i k}
lemma col_low {q : Q} {t : ℝ} (h : t ≤ 0) : col f g i k (q, t) = mid f g ((0, i 0 q), clip (-t)) :=
  ite_eq_left h
variable (h0 : ∀ q, k (q, 0) = f (0, i 0 q)) (h1 : ∀ q, k (q, 1) = f (1, i 1 q))
include h0 in
lemma col_mid {q : Q} {t : ℝ} (h : 0 ≤ t) (h' : t ≤ 1) :
    col f g i k (q, t) = left f g (k (q, clip t)) := by
  rcases h.eq_or_lt with rfl | l
  · rw [col_low le_rfl, neg_zero, clip_zero le_rfl, mid_zero, h0]
  · rw [col, ite_eq_right (not_le.2 l), ite_eq_left h']
include h1 in
lemma col_high {q : Q} {t : ℝ} (h : 1 ≤ t) :
    col f g i k (q, t) = mid f g ((1, i 1 q), clip (t - 1)) := by
  rcases h.eq_or_lt with rfl | l
  · rw [col, ite_eq_right (by norm_num), ite_eq_left le_rfl, clip_one le_rfl, h1, sub_self, clip_zero le_rfl,
      mid_zero]
  · rw [col, ite_eq_right (by simp only; linarith), ite_eq_right (not_le.2 l)]
include h0 h1 in
lemma col_cont : Continuous (col f g i k) := by
  have mc := mid_cont f g
  have cc := clip_cont
  refine Continuous.if_le ?_ (Continuous.if_le ?_ ?_ continuous_snd continuous_const ?_)
    continuous_snd continuous_const ?_
  · exact mc.comp (by fun_prop)
  · exact (left_cont f g).comp (by fun_prop)
  · exact mc.comp (by fun_prop)
  · rintro ⟨q, t⟩ rfl
    simp only
    rw [clip_one le_rfl, h1, sub_self, clip_zero le_rfl, mid_zero]
  · rintro ⟨q, t⟩ rfl
    simp only
    rw [ite_eq_left zero_le_one, neg_zero, clip_zero le_rfl, mid_zero, h0]
lemma mid_in {l : Fin 2 × L} {t : ℝ} (a : 0 < t) (b : t < 1) :
    mid f g (l, clip t) = center f g l ⟨⟨t, a.le, b.le⟩, a, b⟩ := by
  rw [← mid_center]
  congr 2
  exact Subtype.ext (clip_val a.le b.le)
include h0 h1 in
lemma col_inj (k1 : Function.Injective k) (i1 : ∀ j, Function.Injective (i j)) {q q' : Q} {t t' : ℝ}
    (a : -1 < t) (b : t < 2) (a' : -1 < t') (b' : t' < 2)
    (e : col f g i k (q, t) = col f g i k (q', t')) : q = q' ∧ t = t' := by
  have low {q : Q} {t : ℝ} (a : -1 < t) (l : t < 0) : col f g i k (q, t) =
      center f g (0, i 0 q) ⟨⟨-t, by linarith, by linarith⟩, by
        constructor <;> refine Subtype.mk_lt_mk.2 ?_ <;> linarith⟩ := by
    rw [col_low l.le, mid_in (by linarith) (by linarith)]
  have high {q : Q} {t : ℝ} (l : 1 < t) (b : t < 2) : col f g i k (q, t) =
      center f g (1, i 1 q) ⟨⟨t - 1, by linarith, by linarith⟩, by
        constructor <;> refine Subtype.mk_lt_mk.2 ?_ <;> linarith⟩ := by
    rw [col_high h1 l.le, mid_in (by linarith) (by linarith)]
  rcases lt_or_ge t 0 with l | l
  · rw [low a l] at e
    rcases lt_or_ge t' 0 with l' | l'
    · rw [low a' l'] at e
      have := Sum.inr.inj (Sum.inr.inj e)
      obtain ⟨u, v⟩ := Prod.mk.inj this
      have w := congrArg (fun x : J ↦ ((x : I) : ℝ)) v
      exact ⟨i1 0 (Prod.mk.inj u).2, by simpa using w⟩
    rcases le_or_gt t' 1 with m' | m'
    · rw [col_mid h0 l' m'] at e
      exact absurd e (by simp [center, left])
    · rw [high m' b'] at e
      have := (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj e))).1).1
      exact absurd this (by decide)
  rcases le_or_gt t 1 with m | m
  · rw [col_mid h0 l m] at e
    rcases lt_or_ge t' 0 with l' | l'
    · rw [low a' l'] at e
      exact absurd e (by simp [center, left])
    rcases le_or_gt t' 1 with m' | m'
    · rw [col_mid h0 l' m'] at e
      obtain ⟨u, v⟩ := Prod.mk.inj (k1 (Sum.inl.inj e))
      exact ⟨u, by rw [← clip_val l m, v, clip_val l' m']⟩
    · rw [high m' b'] at e
      exact absurd e (by simp [center, left])
  · rw [high m b] at e
    rcases lt_or_ge t' 0 with l' | l'
    · rw [low a' l'] at e
      have := (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj e))).1).1
      exact absurd this (by decide)
    rcases le_or_gt t' 1 with m' | m'
    · rw [col_mid h0 l' m'] at e
      exact absurd e (by simp [center, left])
    · rw [high m' b'] at e
      obtain ⟨u, v⟩ := Prod.mk.inj (Sum.inr.inj (Sum.inr.inj e))
      have w := congrArg (fun x : J ↦ ((x : I) : ℝ)) v
      exact ⟨i1 1 (Prod.mk.inj u).2, by simpa using w⟩
end Chiral.Column
namespace Chiral.Slab
open Topology Chiral.Box Chiral.Carrier Chiral.Generic Module Metric
variable {F M N : Type} [TopologicalSpace F] [TopologicalSpace M] [TopologicalSpace N]
def crust (Λ : (F × ℂ) × ℝ → M) (x : (F × Sph) × ℝ) : M :=
  Λ ((x.1.1, (box (x.1.2, x.2)).1), (box (x.1.2, x.2)).2)
def core (Λ : (F × ℂ) × ℝ → M) : Set M := Λ '' {x | ‖x.1.2‖ < 1 ∧ |x.2| < 1}
def rest (Λ : (F × ℂ) × ℝ → M) : Set M := (Λ '' {x | ‖x.1.2‖ ≤ 1 ∧ |x.2| ≤ 1})ᶜ
variable {Λ : (F × ℂ) × ℝ → M}
omit [TopologicalSpace F] [TopologicalSpace M] in
lemma crust_range : Set.range (crust Λ) ⊆ Set.range Λ := by
  rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩
omit [TopologicalSpace F] [TopologicalSpace M] in
lemma core_range : core Λ ⊆ Set.range Λ := by
  rintro _ ⟨x, -, rfl⟩; exact ⟨x, rfl⟩
lemma wall [CompactSpace F] [T2Space M] (h : IsOpenEmbedding Λ) (k : IsOpenEmbedding (crust Λ)) :
    Wall (crust Λ) (core Λ) (rest Λ) where
  emb := k
  openA := by
    refine h.isOpenMap _ ?_
    exact (isOpen_lt continuous_fst.snd.norm continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const)
  openB := by
    refine (IsCompact.isClosed ?_).isOpen_compl
    refine IsCompact.image ?_ h.continuous
    have e : {x : (F × ℂ) × ℝ | ‖x.1.2‖ ≤ 1 ∧ |x.2| ≤ 1} =
        (Set.univ ×ˢ closedBall 0 1) ×ˢ Set.Icc (-1) 1 := by
      ext ⟨⟨f, q⟩, t⟩
      simp [abs_le]
    rw [e]
    exact (isCompact_univ.prod (isCompact_closedBall _ _)).prod isCompact_Icc
  apart := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, ⟨a, b⟩, rfl⟩ n
    exact n ⟨x, ⟨a.le, b.le⟩, rfl⟩
  all := by
    intro x
    by_cases hx : x ∈ Λ '' {x | ‖x.1.2‖ ≤ 1 ∧ |x.2| ≤ 1}
    · obtain ⟨⟨⟨f, q⟩, t⟩, ⟨a, b⟩, rfl⟩ := hx
      by_cases c : ‖q‖ < 1 ∧ |t| < 1
      · exact .inl ⟨_, c, rfl⟩
      · right; right
        obtain ⟨s, hs, hs'⟩ := bd_onto (q := q) (h := t) (by
          rw [not_and_or, not_lt, not_lt] at c
          exact le_antisymm (max_le a b) (le_max_iff.2 c))
        refine ⟨(f, s), ?_⟩
        simp only [crust, box_zero, hs, hs']
    · exact .inr (.inl hx)
  neg := by
    rintro ⟨f, s⟩ t ht
    exact ⟨_, box_neg s ht, rfl⟩
  pos := by
    rintro ⟨f, s⟩ t ht ⟨x, hx, e⟩
    rw [h.injective e] at hx
    exact box_pos s ht hx
lemma open_crust {F M : Type} [TopologicalSpace F] [TopologicalSpace M] {Λ : (F × ℂ) × ℝ → M}
    (h : IsOpenEmbedding Λ) : IsOpenEmbedding (crust Λ) := by
  exact h.comp ((Homeomorph.prodAssoc F ℂ ℝ).symm.isOpenEmbedding.comp
    ((IsOpenEmbedding.id.prodMap box_open).comp (Homeomorph.prodAssoc F Sph ℝ).isOpenEmbedding))
lemma slab_sheets {π : C(N, M)} (sur : Function.Surjective π) (h : IsOpenEmbedding Λ)
    {l : (F × ℂ) × ℝ → N} (c : Continuous l) (e : ∀ x, π (l x) = Λ x) :
    Sheets π (core Λ ∪ Set.range (crust Λ)) := by
  let s := Function.extend Λ l (Function.surjInv sur)
  have sl (x) : s (Λ x) = l x := h.injective.extend_apply _ _ _
  refine Sheets.mono (U := Set.range Λ) ⟨s, ?_, ?_⟩ (Set.union_subset core_range crust_range)
  · rintro _ ⟨x, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    rw [← h.continuousAt_iff, show s ∘ Λ = l from funext sl]
    exact c.continuousAt
  · rintro _ ⟨x,rfl⟩
    rw [sl,e]
end Chiral.Slab
namespace Chiral.Fit
open Topology LensTower FreePlug Chiral.Carrier Chiral.Generic Chiral.Begin Module
open scoped ComplexConjugate
lemma spin_cases {g : G} (hg : IsPrimitiveRoot (((g.val : ℂˣ) : ℂ) ^ 3) 3) {x y : L3}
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
lemma lens_local : IsLocalHomeomorph Begin.lens := lensCover.isCoveringMap.isLocalHomeomorph
variable {ω : ℂ} {b z w f k : Pl → ℂ} {ε : ℝ}
abbrev sec (N : Neck ω b ε z w f k) : C(L3, ℂ) :=
  down N.weight_f fun p hp ↦ (N.smooth_f p hp).continuousAt.continuousWithinAt
lemma sec_dir (N : Neck ω b ε z w f k) {p : Pl} (hp : p ≠ 0) : sec N (q3 (dir p)) = f p := by
  refine (down_q3 _ _ _).trans ?_
  rw [spot_dir hp]
  exact N.hom_f _ (inv_pos.2 (len_pos hp)) p
lemma sec_reg (N : Neck ω b ε z w f k) {O : Set L9} (hO : IsOpen O) {s : L9 → L3}
    (cs : ContinuousOn s O) (hs : ∀ y ∈ O, Begin.lens (s y) = y) {y : L9} (hy : y ∈ O)
    (z0 : sec N (s y) = 0) :
    ∃ q u, Lens3 q u ∧ q u = y ∧ ContDiffAt ℝ 1 ((fun y ↦ sec N (s y)) ∘ q) u ∧
      Function.Surjective (fderiv ℝ ((fun y ↦ sec N (s y)) ∘ q) u) := by
  obtain ⟨x, hx⟩ := covering3.toIsQuotientMap.surjective (s y)
  obtain ⟨i, u, r, hr, k⟩ := ray (spot x) (spot_ne x)
  let l (v : Tri) := q3 (dir (face i v))
  have cl : Continuous l := q3_cont.comp (dir_face_cont i)
  have ly : l u = s y := by
    change q3 (dir (face i u)) = _
    rw [← dir_pos (face_ne i u) hr, ← k, dir_spot]
    exact hx
  have qy : lens3 i u = y := (congrArg Begin.lens ly).trans (hs _ hy)
  have form : ((fun y ↦ sec N (s y)) ∘ lens3 i) =ᶠ[𝓝 u] f ∘ face i := by
    have q : Continuous (lens3 i) := Begin.lens.continuous.comp cl
    obtain ⟨φ, hφ, eφ⟩ := lens_local (s y)
    have a : ContinuousAt s (lens3 i u) := qy ▸ cs.continuousAt (hO.mem_nhds hy)
    have m := (a.comp q.continuousAt) (φ.open_source.mem_nhds (by rw [Function.comp_apply, qy]; exact hφ))
    have n := cl.continuousAt (φ.open_source.mem_nhds (by rw [ly]; exact hφ))
    filter_upwards [m, n, q.continuousAt (hO.mem_nhds (qy ▸ hy))] with v h1 h2 h3
    have e : s (lens3 i v) = l v := φ.injOn h1 h2 (by rw [← eφ, Function.comp_apply, hs _ h3]; rfl)
    exact (congrArg (sec N) e).trans (sec_dir N (face_ne _ _))
  refine ⟨_, u, ⟨i, rfl⟩, qy, ?_, ?_⟩
  · exact (((N.smooth_f _ (face_ne i u)).comp u (face_smooth i).contDiffAt).of_le (by norm_num)).congr_of_eventuallyEq form
  · rw [form.fderiv_eq]
    exact N.onto_f i u (form.self_of_nhds.symm.trans (by simp only [Function.comp_apply, qy, z0]))
lemma tube_zero (N : Neck ω b ε z w f k) {t : C(L3, ℂ)}
    (tw : ∀ (a : G) x, t (spin a x) = ((a.val : ℂˣ) : ℂ) ^ 3 * t x)
    {g : G} (hg : IsPrimitiveRoot (((g.val : ℂˣ) : ℂ) ^ 3) 3) {C : Set L9} (hC : IsClosed C)
    (slit : ∀ x, sec N x = 0 → t x ^ 3 ∈ Complex.slitPlane)
    (off : ∀ x, sec N x = 0 → Begin.lens x ∉ C) :
    ∃ (F : Type) (_ : TopologicalSpace F) (_ : CompactSpace F)
      (τ : C(F × ℂ, L9)) (s : C(F × ℂ, L3)), IsOpenEmbedding τ ∧ (∀ q, Begin.lens (s q) = τ q) ∧
      (∀ q, τ q ∉ C) ∧ (∀ x, sec N x = 0 → ∃ a, Begin.lens x = τ (a, 0)) := by
  let bad : Set L3 := (({x : L3 | t x ^ 3 ∈ Complex.slitPlane} : Set L3))ᶜ
  have cb : IsClosed bad := (Complex.isOpen_slitPlane.preimage (t.continuous.pow 3)).isClosed_compl
  let O : Set L9 := (Begin.lens '' bad)ᶜ ∩ Cᶜ
  have hO : IsOpen O := ((Begin.lens.continuous.isClosedMap _ cb).isOpen_compl).inter hC.isOpen_compl
  have cube (a : G) : (((a.val : ℂˣ) : ℂ) ^ 3) ^ 3 = 1 := by rw [← pow_mul]; exact LensBranch.root_pow a
  have inO {x : L3} (hx : sec N x = 0) : Begin.lens x ∈ O := by
    refine ⟨?_, off x hx⟩
    rintro ⟨y, hy, e⟩
    obtain ⟨a, rfl⟩ := lens_eq e
    refine hy ?_
    change t (spin a x) ^ 3 ∈ Complex.slitPlane
    rw [tw, mul_pow, cube, one_mul]
    exact slit x hx
  obtain ⟨S, cS, lS⟩ := slit_section (π := Begin.lens) (σ := spin g) (U := O) lens_local lens_onto
    hg (spin_lens g) (fun x y e ↦ spin_cases hg e) t (tw g) fun x hx ↦ by
      by_contra k
      exact hx.1 ⟨x, k, rfl⟩
  let v (y : L9) : ℂ := sec N (S y)
  have vz (x : L3) (hx : sec N x = 0) : v (Begin.lens x) = 0 := by
    obtain ⟨a, ha⟩ := lens_eq (lS (Begin.lens x))
    change sec N (S (Begin.lens x)) = 0
    rw [ha]
    exact (down_spin _ _ a x).trans (by rw [show down _ _ x = 0 from hx, mul_zero])
  have sub : ∀ y ∈ O, v y = 0 → ∃ q u, Lens3 q u ∧ q u = y ∧ ContDiffAt ℝ 1 (v ∘ q) u ∧
      Function.Surjective (fderiv ℝ (v ∘ q) u) :=
    fun y hy e ↦ sec_reg N hO cS (fun y _ ↦ lS y) hy e
  have set_eq : {y | y ∈ O ∧ v y = 0} = Begin.lens '' {x | sec N x = 0} := by
    ext y
    constructor
    · rintro ⟨hy, e⟩; exact ⟨S y, e, lS y⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨inO hx, vz x hx⟩
  have cF : IsCompact {y | y ∈ O ∧ v y = 0} := by
    rw [set_eq]
    exact ((isClosed_singleton.preimage (sec N).continuous).isCompact).image Begin.lens.continuous
  obtain ⟨τ, oτ, τ0, τO, -⟩ := Chiral.Carrier.tube Lens3.soft hO cF sub (𝒬 := fun _ p ↦ p ∈ O) fun y hy _ ↦
    (continuousAt_snd (p := (y, y))) (hO.mem_nhds hy)
  refine ⟨Chiral.Carrier.Zeros O v, inferInstance, isCompact_iff_compactSpace.1 cF,
    ⟨τ, oτ.continuous⟩,
    ⟨fun q ↦ S (τ q), cS.comp_continuous oτ.continuous fun q ↦ τO q.1 q.2⟩, oτ,
    fun q ↦ lS _, fun q ↦ (τO q.1 q.2).2, fun x hx ↦ ?_⟩
  exact ⟨⟨Begin.lens x, inO hx, vz x hx⟩, (τ0 ⟨Begin.lens x, inO hx, vz x hx⟩).symm⟩
end Chiral.Fit
namespace Chiral.Fit
open Topology LensTower LensTower.Cyclic FreePlug GlueCover DoubleCyl Chiral.Cap Chiral.Cap.Principal
  Chiral.Carrier Chiral.Generic Chiral.Begin Dual
open scoped ComplexConjugate unitInterval
variable (R : SmoothData) {b : R.surgery.trace.W}
  (χ : FundamentalGroup R.surgery.trace.W b →* Deck) (hs : Function.Surjective χ)
def late (i : Fin 2) (t : ℝ) : ℝ := if i = 0 then -t else 1 + t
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
  j : Fin 2 → C(F × ℂ, L9)
  p : C((F × ℂ) × I, R.surgery.trace.W)
  p0 : ∀ q, p (q, 0) = both (bottom R.surgery.trace) (0, j 0 q)
  p1 : ∀ q, p (q, 1) = both (bottom R.surgery.trace) (1, j 1 q)
  p_inj : Function.Injective p
  j_inj : ∀ m, Function.Injective (j m)
  p_open : IsOpenEmbedding p
  j_open : ∀ m, IsOpenEmbedding (j m)
  contact : ∀ q t m y, p (q,t) = both (bottom R.surgery.trace) (m,y) → y = j m q ∧ (t : ℝ) = late m 0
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
lemma tune {ω η : ℂ} (h : IsPrimitiveRoot ω 3) (h' : IsPrimitiveRoot η 3) :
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
lemma rear {F : Type} [TopologicalSpace F] {τ : C(F × ℂ,L9)} (oτ : IsOpenEmbedding τ)
    {x : C(F × ℂ,R.surgery.X)} (hx : ∀ q, R.surgery.F.i (x q) = τ q)
    (off : ∀ q, τ q ∉ Set.range R.surgery.F.a) :
    IsOpenEmbedding (R.surgery.G.i.comp x) := by
  have i : Function.Injective (R.surgery.G.i.comp x) :=
    fun q q' e ↦ oτ.injective (by rw [← hx, ← hx]; exact congrArg _ (R.surgery.G.inj e))
  refine .of_continuous_injective_isOpenMap (ContinuousMap.continuous _) i fun U hU ↦ ?_
  have o : IsOpen (x '' U) := by
    have e : x '' U = R.surgery.F.i ⁻¹' (τ '' U) := by
      ext y
      exact ⟨fun ⟨q,hq,eq⟩ ↦ ⟨q,hq,by rw [← hx,eq]⟩,
        fun ⟨q,hq,eq⟩ ↦ ⟨q,hq,R.surgery.F.inj ((hx q).trans eq)⟩⟩
    rw [e]
    exact (oτ.isOpenMap _ hU).preimage R.surgery.F.i.continuous
  have eq : (R.surgery.G.i.comp x) '' U =
      (R.surgery.G.i '' (x '' U)ᶜ ∪ Set.range R.surgery.G.a)ᶜ := by
    ext y
    constructor
    · rintro ⟨q,hq,rfl⟩ (⟨v,hv,e⟩|⟨⟨⟨m,d⟩,s⟩,e⟩)
      · exact hv ⟨q,hq,(R.surgery.G.inj e).symm⟩
      · obtain ⟨⟨s',r'⟩,rfl⟩ := standard.onto d
        obtain rfl : m = 0 := Subsingleton.elim _ _
        obtain ⟨e',-⟩ := (R.surgery.G.seam (x q) s' s r').1 e.symm
        refine off q ⟨((0, standard.q (s, 1)), s'), ?_⟩
        rw [← hx q]
        exact ((R.surgery.F.seam (x q) s s' 1).2 ⟨e', rfl⟩).symm
    · intro h
      obtain ⟨v,rfl⟩ := (R.surgery.G.cover y).resolve_right fun a ↦ h (.inr a)
      have vU : v ∈ x '' U := by
        by_contra k
        exact h (.inl ⟨v,k,rfl⟩)
      obtain ⟨q,hq,rfl⟩ := vU
      exact ⟨q,hq,rfl⟩
  rw [eq]
  exact ((o.isClosed_compl.isCompact.image R.surgery.G.i.continuous).isClosed.union
    (isCompact_range R.surgery.G.a.continuous).isClosed).isOpen_compl
lemma front {F : Type} [TopologicalSpace F] {τ : C(F × ℂ,L9)} (oτ : IsOpenEmbedding τ)
    (off : ∀ q, τ q ∉ Set.range R.surgery.F.a) :
    IsOpenEmbedding (R.surgery.first.collar.comp (τ.prodMap (.id I))) := by
  let A := R.surgery.first
  let z := Prod.map τ (id : I → I)
  have e : IsOpenEmbedding z := oτ.prodMap IsOpenEmbedding.id
  have c := e.continuous
  refine .of_continuous_injective_isOpenMap (A.collar.continuous.comp c)
    (A.embedded.comp e.injective) fun U hU ↦ ?_
  change IsOpen ((A.collar ∘ z) '' U)
  rw [Set.image_comp, ← A.quotient.isOpen_preimage,isOpen_sum_iff]
  change IsOpen (A.collar ⁻¹' (A.collar '' (z '' U))) ∧ IsOpen (A.handle ⁻¹' (A.collar '' (z '' U)))
  rw [Set.preimage_image_eq _ A.embedded]
  refine ⟨e.isOpenMap _ hU, ?_⟩
  rw [show A.handle ⁻¹' (A.collar '' (z '' U)) = ∅ by
    apply Set.eq_empty_of_forall_notMem
    rintro ⟨v,r⟩ ⟨_,⟨q,_,rfl⟩,d⟩
    exact off q.1 ⟨v, (congrArg Prod.fst ((A.seam _ v r).mp d).1).symm⟩]
  exact isOpen_empty
lemma far_end {F : Type} [TopologicalSpace F] {τ : C(F × ℂ, L9)}
    (inj : IsOpenEmbedding τ) {r : ℝ} (hr : 0 < r) (u : C(L3, ℂ))
    (hu : ∀ y, u y = 0 → ∃ a, Begin.lens y = τ (a, 0)) :
    ∃ ε > 0, ∀ y, ‖u y‖ < ε → ∃ a q, ‖q‖ < r ∧ Begin.lens y = τ (a, q) := by
  let W := τ '' {q | ‖q.2‖ < r}
  have oW : IsOpen W := inj.isOpenMap _ (isOpen_lt continuous_snd.norm continuous_const)
  let D := Begin.lens ⁻¹' Wᶜ
  have cD : IsCompact D := (oW.isClosed_compl.preimage Begin.lens.continuous).isCompact
  have nz : 0 ∈ (u '' D)ᶜ := by
    rintro ⟨y, hy, e⟩
    obtain ⟨a, ha⟩ := hu y e
    exact hy ⟨(a, 0), by simpa using hr, ha.symm⟩
  obtain ⟨ε, ε0, e⟩ := Metric.isOpen_iff.1 (cD.image u.continuous).isClosed.isOpen_compl 0 nz
  refine ⟨ε, ε0, fun y hy ↦ ?_⟩
  have h : Begin.lens y ∈ W := by
    by_contra k
    exact e (show u y ∈ Metric.ball 0 ε by simpa using hy) ⟨y, k, rfl⟩
  obtain ⟨⟨a, q⟩, hq, e⟩ := h
  exact ⟨a, q, hq, e.symm⟩
lemma pow_weight {g : G} (hg : IsPrimitiveRoot (((g.val : ℂˣ) : ℂ) ^ 3) 3) {u : L3 → ℂ}
    (hu : ∀ x, u (spin g x) = ((g.val : ℂˣ) : ℂ) ^ 3 * u x) (h : G) (x : L3) :
    u (spin h x) = ((h.val : ℂˣ) : ℂ) ^ 3 * u x := by
  obtain ⟨k, e1, e2⟩ := spin_pow hg h x
  rw [e1, e2]
  clear e1 e2
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', hu, ih, ← mul_assoc, ← pow_succ' (((g.val : ℂˣ) : ℂ) ^ 3)]
lemma stage : Nonempty (Stage R χ hs) := by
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
  obtain ⟨F, top, cpt, τ, s, oτ, ls, off, zF⟩ := tube_zero N0 O.weight r0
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
  have i1 := rear R oτ (x := X) hx off
  obtain ⟨ε1, ε10, far⟩ := far_end i1 (r := 1 / 2) (by norm_num) u1 u1z
  have u1w (y : L3) : u1 (spin g1 y) = ((g1.val : ℂˣ) : ℂ) ^ 3 * u1 y := by
    apply c1.injective
    change c1 (c1.symm (Z (ends R χ hs 1 (spin g1 y)))) = c1 (_ * c1.symm (Z (ends R χ hs 1 y)))
    rw [c1.apply_symm_apply, hc1, c1.apply_symm_apply, ← hg1, end_shift, O.turn]
  obtain ⟨b1, z1, w1, f1, k1, N1, near⟩ := fine r0 u1 (pow_weight r1 u1w) ε10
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
    j := ![τ, R.surgery.G.i.comp X]
    p := A.collar.comp (τ.prodMap (.id I))
    p0 := fun q ↦ rfl
    p1 := fun q ↦ by
      change A.collar (τ q, 1) = R.surgery.second.collar (R.surgery.G.i (x q), 0)
      rw [← hx, flip, unitInterval.symm_one]
    p_inj := fun q q' e ↦ by
      obtain ⟨e1, e2⟩ := Prod.mk.inj (A.embedded e)
      exact Prod.ext (oτ.injective e1) e2
    j_inj := Fin.forall_fin_two.2 ⟨oτ.injective, i1.injective⟩
    p_open := front R oτ off
    j_open := Fin.forall_fin_two.2 ⟨oτ, i1⟩
    contact := by
      intro q t m y h
      change A.collar (τ q, t) = _ at h
      fin_cases m
      · change A.collar (τ q, t) = A.collar (y,0) at h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (A.embedded h)
        exact ⟨rfl,by norm_num [late]⟩
      · change A.collar (τ q, t) = R.surgery.second.collar (y,0) at h
        rw [← hx q, flip] at h
        obtain ⟨e,z⟩ := Prod.mk.inj (R.surgery.second.embedded h)
        refine ⟨e.symm, ?_⟩
        have z' : 1 - (t : ℝ) = 0 := congrArg Subtype.val z
        change (t : ℝ) = 1 + 0
        linarith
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
namespace Chiral.Generic
open Topology LensTower FreePlug DoubleCyl CapForm GlueCover Chiral.Cap Chiral.Carrier
open scoped unitInterval ComplexConjugate
lemma phase_near {η : ℂ} {p : Pl} (hp : p ∈ Dom) :
    ContDiffAt ℝ 1 (fun x ↦ phasing η (sheet x) ((4 * clock x - 1) / 3)) p := by
  have s (i : Fin 3) : ContDiffAt ℝ 1 (fun x ↦ phasing η i ((4 * clock x - 1) / 3)) p :=
    (((phasing_smooth η i).of_le (by norm_num)).contDiffAt).comp p
      (((contDiffAt_const.mul (clock_smooth.of_le (by norm_num)).contDiffAt).sub contDiffAt_const).div_const _)
  rcases hp.2.1 with l | l
  · refine (s 0).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt clock_cont continuous_const).mem_nhds
      (show clock p < 1 / 4 by linarith)] with x hx
    have hx' : clock x < 1 / 4 := hx
    rw [phasing_zero _ _ (by linarith), phasing_zero _ _ (by linarith)]
  · refine (s (sheet p)).congr_of_eventuallyEq ?_
    filter_upwards [sheet_near l] with x hx
    rw [hx]
lemma deriv_mul_zero {a f : Pl → ℂ} {p : Pl} (ha : DifferentiableAt ℝ a p) (hf : DifferentiableAt ℝ f p)
    (z : f p = 0) (d : Pl) : fderiv ℝ (fun x ↦ a x * f x) p d = a p * fderiv ℝ f p d := by
  rw [fderiv_fun_mul ha hf]
  simp [z]
section Data
variable {ω : ℂ} (h : IsPrimitiveRoot ω 3) {g : Pl → ℂ} {ε : ℝ} {z w f k : Pl → ℂ}
  (N : Neck ω g ε z w f k)
include N in
lemma Neck.lip_z : Lip ω f z where
  cont_f := fun p hp ↦ (N.smooth_f p hp).continuousAt.continuousWithinAt
  cont_Z := fun p hp ↦ (N.smooth_z p hp).continuousAt.continuousWithinAt
  weight_f := N.weight_f
  weight_Z := N.weight_z
  hom := N.hom_f
  low := N.low_z
  high := N.high_z
include N in
lemma Neck.lip_w : Lip (ω ^ 2) k w where
  cont_f := fun p hp ↦ (N.smooth_k p hp).continuousAt.continuousWithinAt
  cont_Z := fun p hp ↦ (N.smooth_w p hp).continuousAt.continuousWithinAt
  weight_f := N.weight_k
  weight_Z := N.weight_w
  hom := N.hom_k
  low := N.low_w
  high := N.high_w
def full (η : ℂ) (z : Pl → ℂ) (p : Pl) : ℂ := phasing η (sheet p) ((4 * clock p - 1) / 3) * z p
def rate (ω : ℂ) (z w : Pl → ℂ) (p : Pl) : ℂ := full ω z p / full (ω ^ 2) w p
include N in
lemma rate_reg {p : Pl} (hp : p ∈ Dom) (a : z p = 0) (b : w p ≠ 0) :
    ContDiffAt ℝ 1 (rate ω z w) p ∧ Function.Surjective (fderiv ℝ (rate ω z w) p) := by
  have c1 := coef_ne ω (sheet p) ((4 * clock p - 1) / 3)
  have c2 := coef_ne (ω ^ 2) (sheet p) ((4 * clock p - 1) / 3)
  have sz := (N.smooth_z p hp.1).of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  have sw := (N.smooth_w p hp.1).of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  let m : Pl → ℂ := fun x ↦ phasing ω (sheet x) ((4 * clock x - 1) / 3) *
    (phasing (ω ^ 2) (sheet x) ((4 * clock x - 1) / 3))⁻¹ * (w x)⁻¹
  have sm : ContDiffAt ℝ 1 m p := ((phase_near hp).mul ((phase_near hp).inv c2)).mul (sw.inv b)
  have e : rate ω z w = fun x ↦ m x * z x := by
    funext x
    simp only [rate, full, m]
    ring
  have m0 : m p ≠ 0 := mul_ne_zero (mul_ne_zero c1 (inv_ne_zero c2)) (inv_ne_zero b)
  rw [e]
  refine ⟨sm.mul sz, fun y ↦ ?_⟩
  obtain ⟨d, hd⟩ := N.onto p hp.1 a b ((m p)⁻¹ * y)
  refine ⟨d, ?_⟩
  rw [deriv_mul_zero (sm.differentiableAt one_ne_zero) (sz.differentiableAt one_ne_zero) a, hd,
    mul_inv_cancel_left₀ m0]
include N in
lemma full_twin {p : Pl} (hp : p ∈ Dom) (a : z p = 0) (b : w p = 0) :
    ContDiffAt ℝ 1 (full ω z) p ∧ ContDiffAt ℝ 1 (full (ω ^ 2) w) p ∧
      ∀ d, fderiv ℝ (full ω z) p d = 0 → fderiv ℝ (full (ω ^ 2) w) p d = 0 → d = 0 := by
  have c1 := coef_ne ω (sheet p) ((4 * clock p - 1) / 3)
  have c2 := coef_ne (ω ^ 2) (sheet p) ((4 * clock p - 1) / 3)
  have sz := (N.smooth_z p hp.1).of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  have sw := (N.smooth_w p hp.1).of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  have s1 := phase_near (η := ω) hp
  have s2 := phase_near (η := ω ^ 2) hp
  unfold full
  refine ⟨s1.mul sz, s2.mul sw, fun d hd hd' ↦ ?_⟩
  rw [deriv_mul_zero (s1.differentiableAt one_ne_zero) (sz.differentiableAt one_ne_zero) a] at hd
  rw [deriv_mul_zero (s2.differentiableAt one_ne_zero) (sw.differentiableAt one_ne_zero) b] at hd'
  exact N.twin p hp.1 a b d ((mul_eq_zero.1 hd).resolve_left c1)
    ((mul_eq_zero.1 hd').resolve_left c2)
end Data
end Chiral.Generic
namespace Chiral.Fit
open Topology LensTower LensTower.Cyclic FreePlug GlueCover DoubleCyl Chiral.Cap Chiral.Cap.Principal
  Chiral.Carrier Chiral.Generic Chiral.Begin
open scoped unitInterval
def lev {A B L : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace L]
    (f : C(L, A)) (g : C(L, B)) : D f g → ℝ :=
  Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 1) fun z ↦ ((z.2 : I) : ℝ))
section Lev
variable {A B L : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace L]
  (f : C(L, A)) (g : C(L, B))
lemma lev_left (x : A) : lev f g (left f g x) = 0 := rfl
lemma lev_right (x : B) : lev f g (right f g x) = 1 := rfl
lemma lev_mid (l : L) (t : I) : lev f g (mid f g (l, t)) = t := by
  rcases eq_or_ne t 0 with rfl | h0
  · rw [mid_zero]; rfl
  rcases eq_or_ne t 1 with rfl | h1
  · rw [mid_one]; rfl
  · exact congrArg (lev f g) (mid_center f g l ⟨t, unitInterval.pos_iff_ne_zero.2 h0, unitInterval.lt_one_iff_ne_one.2 h1⟩)
lemma mid_inj {l l' : L} {t t' : I} (h0 : 0 < t) (h1 : t < 1)
    (e : mid f g (l, t) = mid f g (l', t')) : l = l' ∧ t = t' := by
  have k := congrArg (lev f g) e
  rw [lev_mid, lev_mid] at k
  obtain rfl : t = t' := Subtype.ext k
  have a := mid_center f g l ⟨t, h0, h1⟩
  have b := mid_center f g l' ⟨t, h0, h1⟩
  exact ⟨(Prod.mk.inj (Sum.inr.inj (Sum.inr.inj (a.symm.trans (e.trans b))))).1, rfl⟩
lemma split (y : D f g) : (∃ a, y = left f g a) ∨ (∃ a, y = right f g a) ∨
    ∃ l, ∃ t : I, 0 < t ∧ t < 1 ∧ y = mid f g (l, t) :=
  DoubleCyl.cases (P := fun y ↦ (∃ a, y = left f g a) ∨ (∃ a, y = right f g a) ∨
    ∃ l, ∃ t : I, 0 < t ∧ t < 1 ∧ y = mid f g (l, t)) f g y (fun a ↦ .inl ⟨a, rfl⟩)
    (fun a ↦ .inr (.inl ⟨a, rfl⟩))
    fun l t ↦ .inr (.inr ⟨l, t, t.2.1, t.2.2, (mid_center f g l t).symm⟩)
end Lev
lemma sq_root {ω : ℂ} (h : IsPrimitiveRoot ω 3) : (ω ^ 2) ^ 3 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, h.pow_eq_one, one_pow]
variable {R : SmoothData} {b : R.surgery.trace.W}
  {χ : FundamentalGroup R.surgery.trace.W b →* Deck} {hs : Function.Surjective χ}
  (S : Stage R χ hs)
def zed : C(Top R χ hs, ℂ) :=
  glob (both (ends R χ hs)) S.u S.c (fun i ↦ (S.N i).lip_z) S.root.pow_eq_one
def wye : C(Top R χ hs, ℂ) :=
  glob (both (ends R χ hs)) 0 S.c (fun i ↦ (S.N i).lip_w) (sq_root S.root)
lemma zed_turn (j : Fin 3) (y : Top R χ hs) : zed S (turns R χ hs j y) = S.ω ^ (j : ℕ) * zed S y := by
  have one (y : Top R χ hs) : zed S (step R χ hs generator y) = S.ω * zed S y :=
    glob_step _ _ S.hg S.hu S.hc y
  fin_cases j
  · change zed S (step R χ hs (generator ^ 0) y) = S.ω ^ 0 * _
    rw [pow_zero, pow_zero, step_one, one_mul]
  · change zed S (step R χ hs (generator ^ 1) y) = S.ω ^ 1 * _
    rw [pow_one, pow_one, one]
  · change zed S (step R χ hs (generator ^ 2) y) = S.ω ^ 2 * _
    rw [pow_two, step_mul, one, one, pow_two, mul_assoc]
lemma wye_turn (j : Fin 3) (y : Top R χ hs) : wye S (turns R χ hs j y) = S.ω ^ (j : ℕ) * wye S y := by
  have one (y : Top R χ hs) : wye S (step R χ hs generator y) = S.ω * wye S y :=
    glob_step _ _ S.hg (fun _ ↦ (mul_zero _).symm) S.hc y
  fin_cases j
  · change wye S (step R χ hs (generator ^ 0) y) = S.ω ^ 0 * _
    rw [pow_zero, pow_zero, step_one, one_mul]
  · change wye S (step R χ hs (generator ^ 1) y) = S.ω ^ 1 * _
    rw [pow_one, pow_one, one]
  · change wye S (step R χ hs (generator ^ 2) y) = S.ω ^ 2 * _
    rw [pow_two, step_mul, one, one, pow_two, mul_assoc]
def upper (i : Fin 2) (x : S3) (t : I) : Top R χ hs := mid (both (ends R χ hs)) (two rim) ((i, q3 x), t)
def lower (i : Fin 2) (x : L9) (t : I) : Chiral.Cap.Base R := mid (both (bottom R.surgery.trace)) (two lowRim) ((i, x), t)
lemma under (i : Fin 2) (x : S3) (t : I) :
    projection R χ hs (upper i x t) = lower i (q9 x) t := project_mid _ _ _
lemma zed_slow (i : Fin 2) (x : S3) {t : I} (h : 1 / 16 ≤ (t : ℝ)) (h' : (t : ℝ) ≤ 1 / 4) :
    zed S (upper i x t) = S.c i (S.f i (spot x)) := by
  have t0 : 0 < (t : ℝ) := by linarith
  refine (glob_mid _ _ _ _ _ i x t).trans ?_
  rw [band_high _ _ _ (fun i ↦ (S.N i).lip_z) i x h, (S.N i).low_z _ (by rw [clock_place _ t0.le]; linarith),
    place, (S.N i).hom_f _ (place_scale x t0)]
lemma wye_slow (i : Fin 2) (x : S3) {t : I} (h : 1 / 16 ≤ (t : ℝ)) (h' : (t : ℝ) ≤ 1 / 4) :
    wye S (upper i x t) = S.c i (S.k i (spot x)) := by
  have t0 : 0 < (t : ℝ) := by linarith
  refine (glob_mid _ _ _ _ _ i x t).trans ?_
  rw [band_high _ _ _ (fun i ↦ (S.N i).lip_w) i x h, (S.N i).low_w _ (by rw [clock_place _ t0.le]; linarith),
    place, (S.N i).hom_k _ (place_scale x t0)]
lemma zed_tube {i : Fin 2} {x : S3} {t : I} (h : (t : ℝ) ≤ 1 / 4) (e : zed S (upper i x t) = 0) :
    ∃ a q, ‖q‖ < 1 / 2 ∧ q9 x = S.j i (a, q) := by
  rcases le_total (t : ℝ) (1 / 16) with l | l
  · have k := (glob_mid _ _ _ _ _ i x t).symm.trans e
    rw [Generic.band, ite_eq_left l] at k
    exact S.zero_end i x (16 * t) (by linarith [t.2.1]) (by linarith) k
  · rw [zed_slow S i x l h] at e
    exact S.zero_end i x 1 zero_le_one le_rfl (by rw [e]; simp)
lemma high_low (i : Fin 2) {p : Pl} (l : clock p ≤ 1 / 8) :
    high3 (both (ends R χ hs)) i p = upper i (dir p) (pos p) := big_low _ rim q3 id l
lemma place_dom (x : S3) {t : ℝ} (h : 0 < t) (h' : t ≤ 1) : place x t ∈ Dom :=
  near_dom (place_ne x h) (by rw [clock_place x h.le]; linarith)
lemma high_place (i : Fin 2) (x : S3) {t : I} (h : 0 < (t : ℝ)) :
    high3 (both (ends R χ hs)) i (place x t) = upper i x t := by
  have c := clock_place x h.le
  rw [high_low i (by rw [c]; linarith [t.2.2]), dir_place x h]
  congr 1
  apply Subtype.ext
  rw [pos_val (by rw [c]; positivity) (by rw [c]; linarith [t.2.2]), c]
  ring
lemma high_under (i : Fin 2) {p : Pl} (hp : p ∈ Dom) :
    projection R χ hs (high3 (both (ends R χ hs)) i p) = low9 (both (bottom R.surgery.trace)) i p := by
  rcases le_total (clock p) (1 / 8) with l | l
  · rw [high_low i l, under, low9, big_low _ lowRim q9 _ l]; rfl
  · rw [high3, big_high _ rim q3 id (fun _ ↦ rfl) hp l, low9,
      big_high _ lowRim q9 _ (fun x ↦ low_rim x) hp l]
    rfl
lemma zeros {y : Top R χ hs} (e : zed S y = 0) :
    (∃ a t, projection R χ hs y = left (both (bottom R.surgery.trace)) (two lowRim) (S.p ((a, 0), t))) ∨
    (∃ i x t, y = upper i x t ∧ (t : ℝ) ≤ 1 / 4 ∧ ∃ a q, ‖q‖ < 1 / 2 ∧ q9 x = S.j i (a, q)) ∨
    ∃ i p, p ∈ Dom ∧ 1 / 32 < clock p ∧ y = high3 (both (ends R χ hs)) i p := by
  rcases split _ _ y with ⟨y, rfl⟩ | ⟨⟨i, y⟩, rfl⟩ | ⟨⟨i, l⟩, t, t0, -, rfl⟩
  · obtain ⟨a, t, h⟩ := S.zero_in y e
    exact .inl ⟨a, t, congrArg (left (both (bottom R.surgery.trace)) (two lowRim)) h⟩
  · have e' : S.c i (plug S.root.pow_eq_one y) = 0 := e
    obtain ⟨p, hp, l, h⟩ := plug_zero S.root y ((S.c i).map_eq_zero_iff.1 e')
    refine .inr (.inr ⟨i, p, hp, by linarith, ?_⟩)
    rw [high3, big_high _ rim q3 id (fun _ ↦ rfl) hp l, h]; rfl
  · obtain ⟨x, rfl⟩ := covering3.toIsQuotientMap.surjective l
    rcases le_or_gt (t : ℝ) (1 / 4) with k | k
    · exact .inr (.inl ⟨i, x, t, rfl, k, zed_tube S k e⟩)
    · have t0 : 0 < (t : ℝ) := t0
      exact .inr (.inr ⟨i, place x t, place_dom x t0 t.2.2,
        by rw [clock_place x t0.le]; linarith, (high_place i x t0).symm⟩)
lemma zed_chart (i : Fin 2) {p : Pl} (hp : p ∈ Dom) (l : 1 / 128 ≤ clock p) :
    zed S (high3 (both (ends R χ hs)) i p) = S.c i (full S.ω (S.z i) p) :=
  glob_chart _ _ _ _ _ i hp l
lemma wye_chart (i : Fin 2) {p : Pl} (hp : p ∈ Dom) (l : 1 / 128 ≤ clock p) :
    wye S (high3 (both (ends R χ hs)) i p) = S.c i (full (S.ω ^ 2) (S.w i) p) :=
  glob_chart _ _ _ _ _ i hp l
end Chiral.Fit
namespace Chiral.Fit
open Topology LensTower LensTower.Cyclic FreePlug GlueCover DoubleCyl Chiral.Cap Chiral.Cap.Principal
  Chiral.Carrier Chiral.Generic Chiral.Begin Chiral.Column Chiral.Slab Chiral.Box
open scoped unitInterval
def hour (h : ℝ) : ℝ := 1 / 2 + 5 / 4 * (h / (1 + |h|))
lemma hour_cont : Continuous hour := by
  unfold hour
  have d : Continuous (fun h : ℝ => 1 + |h|) := continuous_const.add continuous_id.abs
  have hn (h : ℝ) : 1 + |h| ≠ 0 := by positivity
  exact continuous_const.add (continuous_const.mul (continuous_id.div d hn))
lemma frac_lt (h : ℝ) : |h / (1 + |h|)| < 1 := by
  rw [abs_div, abs_of_pos (by positivity : 0 < 1 + |h|), div_lt_one (by positivity)]
  linarith
lemma hour_low (h : ℝ) : -1 < hour h := by
  have := (abs_lt.1 (frac_lt h)).1
  rw [hour]; linarith
lemma hour_high (h : ℝ) : hour h < 2 := by
  have := (abs_lt.1 (frac_lt h)).2
  rw [hour]; linarith
lemma hour_frac (h : ℝ) : (hour h - 1 / 2) * (4 / 5) = h / (1 + |h|) := by rw [hour]; ring
lemma frac_back (h : ℝ) : h / (1 + |h|) / (1 - |h / (1 + |h|)|) = h := by
  have p : 0 < 1 + |h| := by positivity
  rw [abs_div, abs_of_pos p]
  field_simp
  ring
lemma hour_inj : Function.Injective hour := fun a b e ↦ by
  rw [← frac_back a, ← frac_back b, ← hour_frac, ← hour_frac, e]
lemma hour_in {h : ℝ} (a : |h| ≤ 1) : -(1 / 8) ≤ hour h ∧ hour h ≤ 9 / 8 := by
  have p : 0 < 1 + |h| := by positivity
  have k : |h / (1 + |h|)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos p, div_le_iff₀ p]; linarith
  obtain ⟨u, v⟩ := abs_le.1 k
  rw [hour]; constructor <;> linarith
lemma hour_onto {s : ℝ} (a : -(1 / 8) < s) (b : s < 9 / 8) : ∃ h, |h| < 1 ∧ hour h = s := by
  have k : s ∈ Set.Ioo (hour (-1)) (hour 1) := by
    constructor <;> norm_num [hour] <;> linarith
  obtain ⟨x, hx, e⟩ := intermediate_value_Ioo (by norm_num : (-1 : ℝ) ≤ 1) hour_cont.continuousOn k
  exact ⟨x, abs_lt.2 hx, e⟩
lemma hour_exp {e : ℝ} (he : |e| = 1) (t : ℝ) : hour (Real.exp t * e) = 1 / 2 + 5 / 4 * e * Real.sigmoid t := by
  rw [hour, abs_mul, he, mul_one, abs_of_pos (Real.exp_pos t), Real.sigmoid_def, Real.exp_neg]
  have := Real.exp_pos t
  field_simp
  ring
lemma hour_flip {e : ℝ} (he : |e| = 1) (t : ℝ) :
    hour (Real.exp (-t) * e) = 1 + 5 / 4 * e - hour (Real.exp t * e) := by
  rw [hour_exp he, hour_exp he, Real.sigmoid_neg]
  ring
def side (i : Fin 2) : ℝ := if i = 0 then -1 else 1
lemma side_abs (i : Fin 2) : |side i| = 1 := by fin_cases i <;> simp [side]
lemma late_flip (i : Fin 2) (t : ℝ) : 1 + 5 / 4 * side i - late i t = late i (1 / 4 - t) := by
  fin_cases i <;> simp [side, late] <;> ring
lemma late_exp (i : Fin 2) {t : ℝ} (h0 : 0 < t) (h1 : t < 1 / 4) :
    ∃ s, hour (Real.exp s * side i) = late i t := by
  let r : ℝ := (t + 1 / 2) * (4 / 5)
  have k : r ∈ Set.range Real.sigmoid := by
    rw [Real.range_sigmoid]
    constructor <;> simp only [r] <;> linarith
  obtain ⟨s, hs⟩ := k
  refine ⟨s, ?_⟩
  rw [hour_exp (side_abs i), hs]
  fin_cases i <;> simp [side, late, r] <;> ring
open Topology DoubleCyl Chiral.Column
open scoped unitInterval
lemma hour_open : IsOpenEmbedding hour := by
  refine .of_continuous_injective_isOpenMap hour_cont hour_inj fun U hU ↦ ?_
  let a (s : ℝ) := (s - 1 / 2) * (4 / 5)
  have ca : Continuous a := by unfold a; fun_prop
  have eq : hour '' U = {s | |a s| < 1} ∩ (fun s ↦ a s / (1 - |a s|)) ⁻¹' U := by
    ext s
    constructor
    · rintro ⟨h, m, rfl⟩
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, a, hour_frac, frac_back]
      exact ⟨frac_lt h, m⟩
    · rintro ⟨k, m⟩
      refine ⟨_, m, ?_⟩
      have p : 0 < 1 - |a s| := sub_pos.2 k
      have e : a s / (1 - |a s|) / (1 + |a s / (1 - |a s|)|) = a s := by
        rw [abs_div, abs_of_pos p]
        field_simp; ring
      rw [hour, e]; unfold a; ring
  rw [eq]
  exact (ca.continuousOn.div (continuous_const.sub ca.abs).continuousOn
    fun _ h ↦ (sub_pos.2 h).ne').isOpen_inter_preimage (isOpen_lt ca.abs continuous_const) hU
variable {Q L W C : Type} [TopologicalSpace Q] [TopologicalSpace L]
  [TopologicalSpace W] [TopologicalSpace C] {f : C(Fin 2 × L, W)} {g : C(Fin 2 × L, C)}
  {i : Fin 2 → C(Q, L)} {k : C(Q × I, W)}
lemma col_open (h0 : ∀ q, k (q, 0) = f (0, i 0 q)) (h1 : ∀ q, k (q, 1) = f (1, i 1 q))
    (ki : IsOpenEmbedding k) (ii : ∀ j, IsOpenEmbedding (i j))
    (contact : ∀ q t j x, k (q,t) = f (j,x) → x = i j q ∧ (t : ℝ) = late j 0)
    {U : Set (Q × ℝ)} (oU : IsOpen U) (inU : ∀ x ∈ U, -1 < x.2 ∧ x.2 < 2) :
    IsOpen (col f g i k '' U) := by
  let F (j : Fin 2) (p : Q × I) := ((j,i j p.1),p.2)
  let T (j : Fin 2) : Set (Q × I) := {p | (p.1, late j p.2) ∈ U}
  let V : Set (Q × I) := {p | (p.1,(p.2 : ℝ)) ∈ U}
  have along (j : Fin 2) (p : Q × I) :
      col f g i k (p.1,late j p.2) = mid f g (F j p) := by
    fin_cases j
    · change col f g i k (p.1,-(p.2 : ℝ)) = _
      rw [col_low (neg_nonpos.2 p.2.prop.1), neg_neg, show clip (p.2 : ℝ) = p.2 from
        Subtype.ext (clip_val p.2.prop.1 p.2.prop.2)]
      rfl
    · change col f g i k (p.1,1 + (p.2 : ℝ)) = _
      rw [col_high h1 (le_add_of_nonneg_right p.2.prop.1), add_sub_cancel_left,
        show clip (p.2 : ℝ) = p.2 from Subtype.ext (clip_val p.2.prop.1 p.2.prop.2)]
      rfl
  have liftK (p : Q × I) : col f g i k (p.1,p.2) = left f g (k p) := by
    rw [col_mid h0 p.2.prop.1 p.2.prop.2, show clip (p.2 : ℝ) = p.2 from
      Subtype.ext (clip_val p.2.prop.1 p.2.prop.2)]
  have cases {y : D f g} (hy : y ∈ col f g i k '' U) :
      (∃ p ∈ V, left f g (k p) = y) ∨
      ∃ j p, p ∈ T j ∧ ∃ s : J, p.2 = s.val ∧ center f g (j,i j p.1) s = y := by
    obtain ⟨⟨q,t⟩,hu,rfl⟩ := hy
    obtain ⟨a,b⟩ : -1 < t ∧ t < 2 := inU _ hu
    rcases lt_or_ge t 0 with l|l
    · let s : J := ⟨⟨-t, by linarith, by linarith⟩, by
        constructor <;> refine Subtype.mk_lt_mk.2 ?_ <;> linarith⟩
      refine .inr ⟨0,(q,s.val),?_,s,rfl,?_⟩
      · change (q,- -t) ∈ U; rwa [neg_neg]
      · rw [col_low l.le, mid_in (by linarith) (by linarith)]
    rcases le_or_gt t 1 with m|m
    · exact .inl ⟨(q,⟨t,l,m⟩),hu,(liftK _).symm⟩
    · let s : J := ⟨⟨t-1, by linarith, by linarith⟩, by
        constructor <;> refine Subtype.mk_lt_mk.2 ?_ <;> linarith⟩
      refine .inr ⟨1,(q,s.val),?_,s,rfl,?_⟩
      · change (q,1 + (t-1)) ∈ U; rwa [add_sub_cancel]
      · rw [col_high h1 m.le, mid_in (by linarith) (by linarith)]
  rw [DoubleCyl.open_iff]
  refine ⟨?_, ?_, ?_⟩
  · convert ki.isOpenMap _ (show IsOpen V from oU.preimage
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))) using 1
    ext y
    constructor
    · intro hy
      rcases cases hy with ⟨p,hp,e⟩|⟨_,_,_,_,_,e⟩
      · exact ⟨p,hp,Sum.inl.inj e⟩
      · exact nomatch e
    · rintro ⟨p,hp,rfl⟩
      exact ⟨_, hp, liftK p⟩
  · rw [show right f g ⁻¹' (col f g i k '' U) = ∅ by
      apply Set.eq_empty_of_forall_notMem
      intro y hy
      rcases cases hy with ⟨_,_,e⟩|⟨_,_,_,_,_,e⟩ <;> exact nomatch e]
    exact isOpen_empty
  · have e : mid f g ⁻¹' (col f g i k '' U) = ⋃ j, F j '' T j := by
      ext ⟨⟨j,x⟩,t⟩
      rw [Set.mem_preimage, Set.mem_iUnion]
      constructor
      · intro hy
        rcases cases hy with ⟨⟨q,r⟩,hr,e⟩|⟨b,⟨q,r⟩,hr,s,h,e⟩
        · have z : t = 0 := by
            by_contra h
            rw [mid, dite_eq_right h] at e
            split_ifs at e <;> exact nomatch e
          subst t
          rw [mid_zero] at e
          obtain ⟨rfl,eq⟩ := contact _ _ _ _ (Sum.inl.inj e)
          refine ⟨j,(q,0),?_,rfl⟩
          change (q,late j 0) ∈ U
          rw [← eq]
          exact hr
        · have e' : ((j,x),t) = F b (q,r) := by
            rw [mid] at e
            split_ifs at e
            · exact nomatch e
            · exact nomatch e
            obtain ⟨v,w⟩ := Prod.mk.inj (Sum.inr.inj (Sum.inr.inj e))
            exact Prod.ext v.symm ((congrArg Subtype.val w).symm.trans h.symm)
          exact ⟨b,(q,r),hr,e'.symm⟩
      · rintro ⟨b,p,hp,e⟩
        exact ⟨_,hp,(along b p).trans (congrArg _ e)⟩
    rw [e]
    refine isOpen_iUnion fun j ↦ ?_
    have cj : Continuous (late j) := by unfold late; split_ifs <;> fun_prop
    have ot : IsOpen (T j) := oU.preimage (continuous_fst.prodMk
      (cj.comp (continuous_subtypeVal.comp continuous_snd)))
    exact (((Chiral.Joint.slice_open j).comp (ii j)).prodMap IsOpenEmbedding.id).isOpenMap _ ot
variable {R : SmoothData} {b : R.surgery.trace.W}
  {χ : FundamentalGroup R.surgery.trace.W b →* Deck} {hs : Function.Surjective χ}
  (S : Stage R χ hs)
instance : TopologicalSpace S.F := S.top
instance : CompactSpace S.F := S.cpt
def slab (x : (S.F × ℂ) × ℝ) : Chiral.Cap.Base R :=
  col (both (bottom R.surgery.trace)) (two lowRim) S.j S.p (x.1, hour x.2)
def lift (x : (S.F × ℂ) × ℝ) : Top R χ hs :=
  col (both (ends R χ hs)) (two rim) S.i S.l (x.1, hour x.2)
lemma slab_cont : Continuous (slab S) :=
  (col_cont S.p0 S.p1).comp (continuous_fst.prodMk (hour_cont.comp continuous_snd))
lemma lift_cont : Continuous (lift S) :=
  (col_cont S.l0 S.l1).comp (continuous_fst.prodMk (hour_cont.comp continuous_snd))
lemma slab_inj : Function.Injective (slab S) := by
  rintro ⟨q, h⟩ ⟨q', h'⟩ e
  obtain ⟨rfl, k⟩ := col_inj S.p0 S.p1 S.p_inj S.j_inj (hour_low h) (hour_high h) (hour_low h')
    (hour_high h') e
  rw [hour_inj k]
lemma open_slab : IsOpenEmbedding (slab S) := by
  refine .of_continuous_injective_isOpenMap (slab_cont S) (slab_inj S) fun U hU ↦ ?_
  change IsOpen ((col _ _ S.j S.p ∘ Prod.map id hour) '' U)
  rw [Set.image_comp]
  refine col_open S.p0 S.p1 S.p_open S.j_open S.contact
    ((IsOpenEmbedding.id.prodMap hour_open).isOpenMap _ hU) ?_
  rintro _ ⟨p,_,rfl⟩
  exact ⟨hour_low _, hour_high _⟩
lemma lift_slab (x : (S.F × ℂ) × ℝ) : projection R χ hs (lift S x) = slab S x := by
  obtain ⟨q, h⟩ := x
  rw [lift, slab]
  simp only
  rcases le_total (hour h) 0 with a | a
  · rw [col_low a, col_low a]
    refine (project_mid _ _ _).trans ?_
    exact congrArg (fun y ↦ lower 0 y (clip (-hour h))) (S.hi 0 q)
  rcases le_total (hour h) 1 with c | c
  · rw [col_mid S.l0 a c, col_mid S.p0 a c]
    exact congrArg (left (both (bottom R.surgery.trace)) (two lowRim)) (S.hl _)
  · rw [col_high S.l1 c, col_high S.p1 c]
    refine (project_mid _ _ _).trans ?_
    exact congrArg (fun y ↦ lower 1 y (clip (hour h - 1))) (S.hi 1 q)
lemma slab_late (i : Fin 2) (q : S.F × ℂ) {t : I} {h : ℝ} (e : hour h = late i t) :
    slab S (q, h) = lower i (S.j i q) t := by
  rw [slab]
  simp only
  rw [e]
  fin_cases i
  · change col _ _ _ _ (q, -(t : ℝ)) = _
    rw [col_low (by linarith [t.2.1]), neg_neg]
    exact congrArg (lower 0 (S.j 0 q)) (Subtype.ext (clip_val t.2.1 t.2.2))
  · change col _ _ _ _ (q, 1 + (t : ℝ)) = _
    rw [col_high S.p1 (by linarith [t.2.1]), add_sub_cancel_left]
    exact congrArg (lower 1 (S.j 1 q)) (Subtype.ext (clip_val t.2.1 t.2.2))
lemma slab_left (q : S.F × ℂ) {t : I} {h : ℝ} (e : hour h = t) :
    slab S (q, h) = left (both (bottom R.surgery.trace)) (two lowRim) (S.p (q, t)) := by
  rw [slab]
  simp only
  rw [e, col_mid S.p0 t.2.1 t.2.2]
  congr 3
  exact Subtype.ext (clip_val t.2.1 t.2.2)
lemma slab_lev (q : S.F × ℂ) {h : ℝ} (a : |h| ≤ 1) :
    lev (both (bottom R.surgery.trace)) (two lowRim) (slab S (q, h)) ≤ 1 / 8 := by
  obtain ⟨u, v⟩ := hour_in a
  rcases le_total (hour h) 0 with l | l
  · rw [slab_late S 0 q (t := ⟨-hour h, by linarith, by linarith⟩) (by simp [late]), lower, lev_mid]
    change -hour h ≤ _
    linarith
  rcases le_total (hour h) 1 with c | c
  · rw [slab_left S q (t := ⟨hour h, l, c⟩) rfl, lev_left]; norm_num
  · rw [slab_late S 1 q (t := ⟨hour h - 1, by linarith, by linarith⟩) (by simp [late]), lower, lev_mid]
    change hour h - 1 ≤ _
    linarith
lemma flip_late (i : Fin 2) {a : S.F} {q : ℂ} (hq : ‖q‖ < 1 / 2) {t t' : I} (h0 : 0 < (t : ℝ))
    (h1 : (t : ℝ) < 1 / 4) (e : (t' : ℝ) = 1 / 4 - t) :
    turnover (crust (slab S)) (lower i (S.j i (a, q)) t) = lower i (S.j i (a, q)) t' := by
  obtain ⟨s, hs⟩ := late_exp i h0 h1
  obtain ⟨p, hp⟩ := box_pole hq (side_abs i)
  have k (s : ℝ) : crust (slab S) ((a, p), s) = slab S ((a, q), Real.exp s * side i) := by
    rw [crust]; simp only; rw [hp]
  rw [← slab_late S i (a, q) hs, ← k, turnover_apply ((open_crust (open_slab S)).injective)]
  change crust (slab S) ((a, p), -s) = _
  rw [k]
  exact slab_late S i (a, q) (by rw [hour_flip (side_abs i), hs, late_flip, e])
end Chiral.Fit
namespace Chiral.Fit
open Topology LensTower LensTower.Cyclic FreePlug GlueCover DoubleCyl Chiral.Cap Chiral.Cap.Principal
  Chiral.Carrier Chiral.Generic Chiral.Begin Chiral.Column Chiral.Slab Chiral.Box
open scoped unitInterval
def bounce (p : Pl) : Pl := ((1 / 32 - clock p) / clock p) ^ (6⁻¹ : ℝ) • p
lemma bounce_place (x : S3) {t : ℝ} (h0 : 0 < t) (h1 : t < 1 / 4) :
    bounce (place x t) = place x (1 / 4 - t) := by
  rw [bounce, clock_place x h0.le, place, place, smul_smul]
  congr 1
  rw [mul_left_comm, ← Real.mul_rpow (div_nonneg (by linarith) (by linarith)) (by linarith),
    div_mul_cancel₀ _ (by linarith)]
  congr 2
  ring
lemma bounce_smooth {p : Pl} (h0 : 0 < clock p) (h1 : clock p < 1 / 32) : ContDiffAt ℝ 1 bounce p := by
  have c : ContDiffAt ℝ 1 clock p := (clock_smooth.of_le (by norm_num)).contDiffAt
  exact (((contDiffAt_const.sub c).div c h0.ne').rpow_const_of_ne
    (div_pos (by linarith) h0).ne').smul contDiffAt_id
lemma div_map {c : ℂ ≃L[ℝ] ℂ} (h : ∀ x y, c (x * y) = c x * c y) (x y : ℂ) :
    c x / c y = c (x / y) := by
  rcases eq_or_ne y 0 with rfl | k
  · simp
  · have k' : c y ≠ 0 := fun e ↦ k (c.map_eq_zero_iff.1 e)
    rw [div_eq_iff k', ← h, div_mul_cancel₀ _ k]
def back (i : Fin 2) (s : ℝ) : ℝ := if i = 0 then -s else s - 1
lemma late_back (i : Fin 2) (s : ℝ) : late i (back i s) = s := by
  fin_cases i <;> simp [late, back]
lemma back_late (i : Fin 2) (s : ℝ) : back i (late i s) = s := by
  fin_cases i <;> simp [late, back]
lemma back_cont (i : Fin 2) : Continuous (back i) := by
  unfold back
  split_ifs <;> fun_prop
variable {R : SmoothData} {b : R.surgery.trace.W}
  {χ : FundamentalGroup R.surgery.trace.W b →* Deck} {hs : Function.Surjective χ}
  (S : Stage R χ hs)
lemma slab_core {q : S.F × ℂ} (hq : ‖q.2‖ < 1 / 2) {s : ℝ} (h0 : -(1 / 8) < s) (h1 : s < 9 / 8)
    {x : Chiral.Cap.Base R} (h : ∀ h, hour h = s → slab S (q, h) = x) : x ∈ core (slab S) := by
  obtain ⟨u, hu, e⟩ := hour_onto h0 h1
  exact ⟨(q, u), ⟨by simp only; linarith, hu⟩, h u e⟩
lemma late_in (i : Fin 2) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1 / 8) :
    -(1 / 8) < late i t ∧ late i t < 9 / 8 := by
  fin_cases i <;> simp only [late] <;> constructor <;> norm_num <;> linarith
lemma wall_out (p : S.F × Sph) : crust (slab S) (p, 0) ∉ core (slab S) := by
  rintro ⟨⟨⟨a, q⟩, h⟩, ⟨u, v⟩, e⟩
  have k := slab_inj S e
  rw [box_zero] at k
  obtain ⟨k1, rfl⟩ := Prod.mk.inj k
  obtain ⟨-, rfl⟩ := Prod.mk.inj k1
  exact (max_lt u v).ne (bd_max _)
lemma zero_out {y : Top R χ hs} (e : zed S y = 0) (o : projection R χ hs y ∉ core (slab S)) :
    ∃ i p, p ∈ Dom ∧ 1 / 64 ≤ clock p ∧ y = high3 (both (ends R χ hs)) i p := by
  rcases zeros S e with ⟨a, t, h⟩ | ⟨i, x, t, rfl, h, a, q, hq, hx⟩ | ⟨i, p, hp, l, rfl⟩
  · refine absurd (slab_core S (q := (a, 0)) (by norm_num) (s := t) (by linarith [t.2.1])
      (by linarith [t.2.2]) fun h' e' ↦ ?_) o
    rw [h, slab_left S _ e']
  · rcases lt_or_ge (t : ℝ) (1 / 8) with l | l
    · obtain ⟨u, v⟩ := late_in i t.2.1 l
      refine absurd (slab_core S (q := (a, q)) hq u v fun h' e' ↦ ?_) o
      rw [slab_late S i _ e', under, hx]
    · have t0 : 0 < (t : ℝ) := by linarith
      exact ⟨i, place x t, place_dom x t0 t.2.2, by rw [clock_place x t0.le]; linarith,
        (high_place i x t0).symm⟩
  · exact ⟨i, p, hp, by linarith, rfl⟩
lemma zero_wall {y : Top R χ hs} (e : zed S y = 0) {p : S.F × Sph}
    (o : crust (slab S) (p, 0) = projection R χ hs y) :
    ∃ i x, ∃ t : I, (t : ℝ) = 1 / 8 ∧ y = upper i x t ∧ ∃ a q, ‖q‖ < 1 / 2 ∧ q9 x = S.j i (a, q) := by
  obtain ⟨i, p', hp, l, rfl⟩ := zero_out S e (o ▸ wall_out S p)
  have lv : lev (both (bottom R.surgery.trace)) (two lowRim)
      (projection R χ hs (high3 (both (ends R χ hs)) i p')) ≤ 1 / 8 := by
    rw [← o, crust, box_zero]
    exact slab_lev S _ (ht_le _)
  rw [high_under i hp] at lv
  have cp := clock_pos hp.1
  rcases le_total (clock p') (1 / 8) with m | m
  · rw [low9, big_low _ lowRim q9 _ m, lev_mid, pos_val cp.le m] at lv
    have t8 : ((pos p' : I) : ℝ) = 1 / 8 := by rw [pos_val cp.le m]; linarith
    rw [high_low i m] at e ⊢
    exact ⟨i, dir p', pos p', t8, rfl, zed_tube S (by rw [t8]; norm_num) e⟩
  · rw [low9, big_high _ lowRim q9 _ (fun x ↦ low_rim x) hp m, lev_right] at lv
    norm_num at lv
def zone (i : Fin 2) : Set (Chiral.Cap.Base R) :=
  slab S '' {z | ‖z.1.2‖ < 1 / 2 ∧ 1 / 16 < back i (hour z.2) ∧ back i (hour z.2) < 3 / 16}
lemma zone_open (o : IsOpenEmbedding (slab S)) (i : Fin 2) : IsOpen (zone S i) := by
  have c : Continuous fun z : (S.F × ℂ) × ℝ ↦ back i (hour z.2) :=
    (back_cont i).comp (hour_cont.comp continuous_snd)
  exact o.isOpenMap _ ((isOpen_lt continuous_fst.snd.norm (continuous_const (y := (1 / 2 : ℝ)))).inter
    ((isOpen_lt (continuous_const (y := (1 / 16 : ℝ))) c).inter (isOpen_lt c (continuous_const (y := (3 / 16 : ℝ))))))
lemma zone_mem {i : Fin 2} {a : S.F} {q : ℂ} (hq : ‖q‖ < 1 / 2) {t : I} (h0 : 1 / 16 < (t : ℝ))
    (h1 : (t : ℝ) < 3 / 16) : lower i (S.j i (a, q)) t ∈ zone S i := by
  obtain ⟨s, hs⟩ := late_exp i (show 0 < (t : ℝ) by linarith) (by linarith)
  exact ⟨((a, q), _), ⟨hq, by simp only [hs, back_late]; exact ⟨h0, h1⟩⟩, slab_late S i _ hs⟩
lemma zone_out {i : Fin 2} {x : Chiral.Cap.Base R} (h : x ∈ zone S i) : ∃ a q, ∃ t : I, ‖q‖ < 1 / 2 ∧
    1 / 16 < (t : ℝ) ∧ (t : ℝ) < 3 / 16 ∧ x = lower i (S.j i (a, q)) t := by
  obtain ⟨⟨⟨a, q⟩, h⟩, ⟨hq, u, v⟩, rfl⟩ := h
  exact ⟨a, q, ⟨back i (hour h), by linarith, by linarith⟩, hq, u, v,
    slab_late S i _ (late_back i _).symm⟩
lemma low_place (i : Fin 2) (x : S3) {t : I} (h : 0 < (t : ℝ)) :
    low9 (both (bottom R.surgery.trace)) i (place x t) = lower i (q9 x) t := by
  rw [low9, big_low _ lowRim q9 _ (by rw [clock_place x h.le]; linarith [t.2.2]), dir_place x h]
  refine congrArg (lower i (q9 x)) (Subtype.ext ?_)
  rw [pos_val (by rw [clock_place x h.le]; positivity) (by rw [clock_place x h.le]; linarith [t.2.2]),
    clock_place x h.le]
  ring
lemma flip_fits (o : IsOpenEmbedding (slab S))
    {i : Fin 2} {x : Chiral.Cap.Base R} (h : x ∈ zone S i) :
    Fits (Caps (both (bottom R.surgery.trace))) (turnover (crust (slab S))) x := by
  obtain ⟨a, q, t, hq, t0, t1, rfl⟩ := zone_out S h
  obtain ⟨x, hx⟩ := covering9.toIsQuotientMap.surjective (S.j i (a, q))
  have hx : q9 x = S.j i (a, q) := hx
  let t' : I := ⟨1 / 4 - t, by linarith, by linarith⟩
  have t0' : 0 < (t : ℝ) := by linarith
  have t2 : 0 < (t' : ℝ) := by change 0 < 1 / 4 - (t : ℝ); linarith
  have hp := place_dom x t0' t.2.2
  have hc := clock_place x t0'.le
  refine ⟨_, place x t, _, place x t', bounce, ⟨i, rfl, hp⟩, by rw [low_place i x t0', hx],
    ⟨i, rfl, place_dom x t2 t'.2.2⟩, ?_, bounce_smooth (by rw [hc]; positivity) (by rw [hc]; linarith),
    bounce_place x t0' (by linarith), ?_⟩
  · rw [low_place i x t2, hx, flip_late S i hq t0' (by linarith) (t' := t') rfl]
  · have c := (low9_cont (b := both (bottom R.surgery.trace)) i).continuousAt (Dom.open.mem_nhds hp)
    have z : low9 (both (bottom R.surgery.trace)) i (place x t) ∈ zone S i := by
      rw [low_place i x t0', hx]; exact h
    filter_upwards [c.preimage_mem_nhds ((zone_open S o i).mem_nhds z), Dom.open.mem_nhds hp,
      (isOpen_lt clock_cont continuous_const).mem_nhds (show clock (place x t) < 1 / 32 by rw [hc]; linarith)]
      with r r1 r2 r3
    have r3 : clock r < 1 / 32 := r3
    have cr := clock_pos r2.1
    have pr := pos_val cr.le (show clock r ≤ 1 / 8 by linarith)
    have pp : 0 < ((pos r : I) : ℝ) := by rw [pr]; linarith
    obtain ⟨a', q', s, hq', -, -, k⟩ := zone_out S r1
    have er : r = place (dir r) (pos r) := by rw [pr, place_dir r2.1]
    have k1 : low9 (both (bottom R.surgery.trace)) i r = lower i (q9 (dir r)) (pos r) := by
      rw [low9, big_low _ lowRim q9 _ (by linarith)]; rfl
    have k2 : q9 (dir r) = S.j i (a', q') := by
      obtain ⟨m, -⟩ := mid_inj _ _ pp (show ((pos r : I) : ℝ) < 1 by rw [pr]; linarith) (k1.symm.trans k)
      exact (Prod.mk.inj m).2
    let s' : I := ⟨1 / 4 - pos r, by rw [pr]; linarith, by linarith⟩
    have s0 : 0 < (s' : ℝ) := by change 0 < 1 / 4 - ((pos r : I) : ℝ); rw [pr]; linarith
    rw [k1, k2, flip_late S i hq' pp (by rw [pr]; linarith) (t' := s') rfl, er,
      bounce_place _ pp (by rw [pr]; linarith), low_place i (dir r) (t := s') s0, k2]
end Chiral.Fit
namespace Chiral.Fit
open Topology LensTower LensTower.Cyclic FreePlug GlueCover DoubleCyl Chiral.Cap Chiral.Cap.Principal
  Chiral.Carrier Chiral.Generic Chiral.Begin Chiral.Column Chiral.Slab Chiral.Box
lemma quotient {M N : Type} [TopologicalSpace M] [TopologicalSpace N] {π : C(N, M)}
    {σ : Fin 3 → N → N} (T : Turns π σ) (sur : Function.Surjective π) {ω : ℂ} (h : ω ≠ 0) {z w : N → ℂ}
    (hz : ∀ j y, z (σ j y) = ω ^ (j : ℕ) * z y) (hw : ∀ j y, w (σ j y) = ω ^ (j : ℕ) * w y) :
    ∃ v : M → ℂ, ∀ y, v (π y) = z y / w y := by
  refine ⟨fun x ↦ z (Function.surjInv sur x) / w (Function.surjInv sur x), fun y ↦ ?_⟩
  obtain ⟨j, hj⟩ := T.all y _ (Function.surjInv_eq sur (π y)).symm
  simp only
  rw [← hj, hz, hw, mul_div_mul_left _ _ (pow_ne_zero _ h)]
variable {R : SmoothData} {b : R.surgery.trace.W}
  {χ : FundamentalGroup R.surgery.trace.W b →* Deck} {hs : Function.Surjective χ}
  (S : Stage R χ hs)
lemma full_zero {η : ℂ} {z : Pl → ℂ} {p : Pl} : full η z p = 0 ↔ z p = 0 :=
  mul_eq_zero.trans (or_iff_right (coef_ne _ _ _))
lemma near_chart {p : Pl} (hp : p ∈ Dom) (l : 1 / 64 ≤ clock p) :
    ∀ᶠ r in 𝓝 p, r ∈ Dom ∧ 1 / 128 ≤ clock r := by
  filter_upwards [Dom.open.mem_nhds hp, (isOpen_lt (continuous_const (y := (1 / 128 : ℝ))) clock_cont).mem_nhds (x := p)
    (show 1 / 128 < clock p by linarith)] with r a b
  exact ⟨a, le_of_lt b⟩
variable {S} in
lemma turn_wall (o : IsOpenEmbedding (slab S)) {v : Chiral.Cap.Base R → ℂ}
    (hv : ∀ y, v (projection R χ hs y) = zed S y / wye S y) {y : Top R χ hs} (e : zed S y = 0)
    {p : S.F × Sph} (hp : crust (slab S) (p, 0) = projection R χ hs y) :
    wye S y ≠ 0 ∧ ∀ᶠ x in 𝓝 (projection R χ hs y),
      Fits (Caps (both (bottom R.surgery.trace))) (turnover (crust (slab S))) x ∧
        v (turnover (crust (slab S)) x) = v x := by
  obtain ⟨i, x, t, ht, rfl, a, q, hq, hx⟩ := zero_wall S e hp
  constructor
  · rw [zed_slow S i x (by rw [ht]; norm_num) (by rw [ht]; norm_num)] at e
    rw [wye_slow S i x (by rw [ht]; norm_num) (by rw [ht]; norm_num)]
    intro k
    rcases (S.N i).apart (spot x) (spot_ne x) with l | l
    · exact l ((S.c i).map_eq_zero_iff.1 e)
    · exact l ((S.c i).map_eq_zero_iff.1 k)
  · have m : projection R χ hs (upper i x t) ∈ zone S i := by
      rw [under, hx]
      exact zone_mem S hq (by rw [ht]; norm_num) (by rw [ht]; norm_num)
    filter_upwards [(zone_open S o i).mem_nhds m] with y hy
    refine ⟨flip_fits S o hy, ?_⟩
    obtain ⟨a, q, t, hq, t0, t1, rfl⟩ := zone_out S hy
    obtain ⟨x, hx⟩ := covering9.toIsQuotientMap.surjective (S.j i (a, q))
    have hx : q9 x = S.j i (a, q) := hx
    let t' : unitInterval := ⟨1 / 4 - t, by linarith, by linarith⟩
    have h0 : 1 / 16 ≤ (t' : ℝ) := by change 1 / 16 ≤ 1 / 4 - (t : ℝ); linarith
    have h1 : (t' : ℝ) ≤ 1 / 4 := by change 1 / 4 - (t : ℝ) ≤ 1 / 4; linarith
    rw [flip_late S i hq (by linarith) (by linarith) (t' := t') rfl, ← hx, ← under (χ := χ) (hs := hs),
      ← under (χ := χ) (hs := hs), hv, hv,
      zed_slow S i x h0 h1, wye_slow S i x h0 h1, zed_slow S i x t0.le (by linarith),
      wye_slow S i x t0.le (by linarith)]
variable {S} in
lemma reg_chart {v : Chiral.Cap.Base R → ℂ}
    (hv : ∀ y, v (projection R χ hs y) = zed S y / wye S y) {i : Fin 2} {p : Pl} (hp : p ∈ Dom)
    (l : 1 / 64 ≤ clock p) (e : zed S (high3 (both (ends R χ hs)) i p) = 0)
    (e' : wye S (high3 (both (ends R χ hs)) i p) ≠ 0) :
    ContDiffAt ℝ 1 (v ∘ low9 (both (bottom R.surgery.trace)) i) p ∧
      Function.Surjective (fderiv ℝ (v ∘ low9 (both (bottom R.surgery.trace)) i) p) := by
  rw [zed_chart S i hp (by linarith), (S.c i).map_eq_zero_iff, full_zero] at e
  rw [wye_chart S i hp (by linarith), Ne, (S.c i).map_eq_zero_iff, full_zero] at e'
  obtain ⟨sm, on⟩ := rate_reg (S.N i) hp e e'
  have k : v ∘ low9 (both (bottom R.surgery.trace)) i =ᶠ[𝓝 p] S.c i ∘ rate S.ω (S.z i) (S.w i) := by
    filter_upwards [near_chart hp l] with r hr
    rw [Function.comp_apply, Function.comp_apply, ← high_under (χ := χ) (hs := hs) i hr.1, hv,
      zed_chart S i hr.1 hr.2, wye_chart S i hr.1 hr.2, div_map (S.cm i), rate]
  refine ⟨((S.c i).contDiff.contDiffAt.comp p sm).congr_of_eventuallyEq k, ?_⟩
  rw [k.fderiv_eq, (S.c i).comp_fderiv]
  exact (S.c i).surjective.comp on
lemma twin_chart {i : Fin 2} {p : Pl} (hp : p ∈ Dom)
    (l : 1 / 64 ≤ clock p) (e : zed S (high3 (both (ends R χ hs)) i p) = 0)
    (e' : wye S (high3 (both (ends R χ hs)) i p) = 0) :
    ContDiffAt ℝ 1 (fun t ↦ (zed S (high3 (both (ends R χ hs)) i t),
        wye S (high3 (both (ends R χ hs)) i t))) p ∧
      Function.Bijective (fderiv ℝ (fun t ↦ (zed S (high3 (both (ends R χ hs)) i t),
        wye S (high3 (both (ends R χ hs)) i t))) p) := by
  rw [zed_chart S i hp (by linarith), (S.c i).map_eq_zero_iff, full_zero] at e
  rw [wye_chart S i hp (by linarith), (S.c i).map_eq_zero_iff, full_zero] at e'
  obtain ⟨s1, s2, inj⟩ := full_twin (S.N i) hp e e'
  have k : (fun t ↦ (zed S (high3 (both (ends R χ hs)) i t), wye S (high3 (both (ends R χ hs)) i t)))
      =ᶠ[𝓝 p] fun t ↦ (S.c i (full S.ω (S.z i) t), S.c i (full (S.ω ^ 2) (S.w i) t)) := by
    filter_upwards [near_chart hp l] with r hr
    rw [zed_chart S i hr.1 hr.2, wye_chart S i hr.1 hr.2]
  have c1 := (S.c i).contDiff.contDiffAt.comp p s1
  have c2 := (S.c i).contDiff.contDiffAt.comp p s2
  refine ⟨(c1.prodMk c2).congr_of_eventuallyEq k, ?_⟩
  rw [k.fderiv_eq]
  have d := (c1.differentiableAt one_ne_zero).hasFDerivAt.prodMk (c2.differentiableAt one_ne_zero).hasFDerivAt
  have d' := d.fderiv
  rw [show fderiv ℝ (fun t ↦ (S.c i (full S.ω (S.z i) t), S.c i (full (S.ω ^ 2) (S.w i) t))) p = _ from d']
  have j : Function.Injective ((fderiv ℝ (S.c i ∘ full S.ω (S.z i)) p).prod
      (fderiv ℝ (S.c i ∘ full (S.ω ^ 2) (S.w i)) p)) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    obtain ⟨h1, h2⟩ := Prod.mk.inj hx
    rw [(S.c i).comp_fderiv] at h1 h2
    exact inj x ((S.c i).map_eq_zero_iff.1 h1) ((S.c i).map_eq_zero_iff.1 h2)
  exact ⟨j, LinearMap.surjective_of_injective (f := (_ : Pl →L[ℝ] ℂ × ℂ).toLinearMap) j⟩
lemma local_side (orient : Germ.Ori (Chiral.Cap.Base R)) : ∃ v : Chiral.Cap.Base R → ℂ,
    Side (projection R χ hs) (crust (slab S)) (rest (slab S)) (turns R χ hs) S.ω
      (Caps (both (bottom R.surgery.trace))) (zed S) (wye S) v := by
  have := baseHaus R
  have := baseCompact R
  have o := open_slab S
  have k := open_crust (open_slab S)
  have W := wall o k
  obtain ⟨v, hv⟩ := quotient (turns_ok R χ hs) (Chiral.Cap.Principal.onto R χ hs) (S.root.ne_zero (by decide))
    (zed_turn S) (wye_turn S)
  refine ⟨v, ?_⟩
  exact {
    soft := Caps.soft _ orient
    surj := Chiral.Cap.Principal.onto R χ hs
    turns := turns_ok R χ hs
    root := S.root
    turn_z := zed_turn S
    turn_w := wye_turn S
    quot := hv
    reg := fun y hy e e' ↦ by
      have out : projection R χ hs y ∉ core (slab S) := by
        rcases hy with h | ⟨p, h⟩
        · exact fun k ↦ Set.disjoint_left.1 W.apart k h
        · exact h ▸ wall_out S p
      obtain ⟨i, p, hp, l, rfl⟩ := zero_out S e out
      exact ⟨_, p, ⟨i, rfl, hp⟩, (high_under i hp).symm, reg_chart hv hp l e e'⟩
    wall := fun y p h e ↦ turn_wall o hv e h
    twin := fun y hy e e' ↦ by
      obtain ⟨i, p, hp, l, rfl⟩ := zero_out S e fun k ↦ Set.disjoint_left.1 W.apart k hy
      refine ⟨_, p, high3 (both (ends R χ hs)) i, ⟨i, rfl, hp⟩, rfl, ?_, twin_chart S hp l e e'⟩
      filter_upwards [Dom.open.mem_nhds hp] with r hr
      exact ⟨(high3_cont _ i).continuousAt (Dom.open.mem_nhds hr), high_under i hr⟩ }
lemma sheets :
    Sheets (projection R χ hs) (core (slab S) ∪ Set.range (crust (slab S))) :=
  slab_sheets (Chiral.Cap.Principal.onto R χ hs) (open_slab S)
    (lift_cont S) (lift_slab S)
end Chiral.Fit
end
noncomputable section
open Module Topology
namespace Chiral.Fit
open LensTower LensTower.Cyclic FreePlug GlueCover DoubleCyl Chiral.Cap Chiral.Cap.Principal
open Chiral.Carrier Chiral.Generic Chiral.Slab Chiral.Relative Chiral.Links

-- The degree and pushforward identify the orientations in index_law. The
-- geometric construction supplies Side.law for this particular covering.
lemma capped_law (R : SmoothData) {b : R.surgery.trace.W}
    (χ : FundamentalGroup R.surgery.trace.W b →* Deck) (hs : Function.Surjective χ)
    (u : H4 (Chiral.Cap.Base R)) (v : H4 (Chiral.Cap.Top R χ hs)) (hu : u ≠ 0)
    (push : push4 (projection R χ hs) v = (3 : ℚ) • u) : signature v = 3 * signature u := by
  obtain ⟨charts⟩ := Chiral.Joint.manifoldStep R
  have := Cap.baseCompact R
  have := Cap.baseHaus R
  have := Cap.totalCompact R χ hs
  have := Cap.totalHaus R χ hs
  have := top_connected R χ hs
  let _ := Principal.action R χ hs
  have q : IsQuotientCoveringMap (projection R χ hs) Deck := Principal.principal R χ hs
  have hπ : IsLocalHomeomorph (projection R χ hs) := q.isCoveringMap.isLocalHomeomorph
  have : ConnectedSpace (Chiral.Cap.Base R) := (Chiral.Cap.Principal.onto R χ hs).connectedSpace (projection R χ hs).continuous
  obtain ⟨S⟩ := stage R χ hs
  have T := turns_ok R χ hs
  obtain ⟨y⟩ := (inferInstance : Nonempty (Chiral.Cap.Top R χ hs))
  let _ := S.top
  let _ := S.cpt
  have : T2Space S.F := T2Space.of_injective_continuous (f := fun a : S.F ↦ S.j 0 (a, 0))
    (fun _ _ e ↦ (Prod.ext_iff.1 (S.j_inj 0 e)).1) (by fun_prop)
  refine index_law (E := E4) (by simp) (projection R χ hs) hπ (projection R χ hs y)
    (fun j ↦ turns R χ hs j y) (fun i j e ↦ T.one i j y e) ?_ (fun o ↦ ?_) hu push
  · ext x
    refine ⟨fun h ↦ T.all y x h.symm, ?_⟩
    rintro ⟨j, rfl⟩
    exact T.foot j y
  · obtain ⟨f, hf⟩ := local_side S o
    exact hf.law hπ o (wall (open_slab S)
      (open_crust (open_slab S))) (sheets S)
end Chiral.Fit
end
open Chiral.Fit Chiral.Links Chiral.Joint in
theorem Chiral.Fit.disproof : ¬ ((ChiralBand.ConvertibleBySingleSmoothing (ChiralBand.torusKnot 9) (ChiralBand.torusKnot (-9)))) := by
  intro hm
  obtain ⟨R, b, χ, hs, u, _, _, _, _, _, _, _, push, low, big, _⟩ := forced_gap hm
  have ne : u ≠ 0 := by
    intro h
    rw [h, signature_zero] at low
    omega
  have eq := capped_law R χ hs u _ ne push
  omega
