-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Law.Radial
public import ChiralBand.Law.CapForm

@[expose] public section

/-! The two sections on the collar of the lens space.

`good_pair` : a homogeneous pair without common zeros whose first member is a
submersion at its zeros and is close to a given continuous section. -/

set_option linter.unusedSectionVars false

noncomputable section

namespace Chiral.Generic

open ComplexConjugate Module Topology MeasureTheory

/-- Real coordinates of the plane. -/
def crd : (Fin 4 → ℝ) ≃L[ℝ] Pl := ContinuousLinearEquiv.ofFinrankEq (by simp)

/-- The faces of a cube around the origin. -/
def face (k : Fin 4) (s : ℝ) (u : Fin 3 → ℝ) : Pl := crd (Fin.insertNth k s u)

theorem face_crd (k : Fin 4) (s : ℝ) (u : Fin 3 → ℝ) : crd.symm (face k s u) k = s := by
  simp [face]

theorem face_ne (k : Fin 4) {s : ℝ} (hs : s ≠ 0) (u : Fin 3 → ℝ) : face k s u ≠ 0 := fun e ↦ by
  have := face_crd k s u
  rw [e, map_zero] at this
  exact hs this.symm

/-- The linear part of a face. -/
def tilt (k : Fin 4) : (Fin 3 → ℝ) →L[ℝ] Pl :=
  crd.toContinuousLinearMap.comp (LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ Fin.insertNth k (0 : ℝ) u
      map_add' := fun u v ↦ by
        funext i
        induction i using Fin.succAboveCases k <;> simp
      map_smul' := fun r v ↦ by
        funext i
        induction i using Fin.succAboveCases k <;> simp })

theorem tilt_apply (k : Fin 4) (u : Fin 3 → ℝ) : tilt k u = crd (Fin.insertNth k (0 : ℝ) u) := rfl

theorem face_tilt (k : Fin 4) (s : ℝ) (u : Fin 3 → ℝ) :
    face k s u = crd (Fin.insertNth k s 0) + tilt k u := by
  rw [face, tilt_apply, ← map_add]
  congr 1
  funext i
  induction i using Fin.succAboveCases k <;> simp

theorem face_deriv (k : Fin 4) (s : ℝ) (u : Fin 3 → ℝ) : HasFDerivAt (face k s) (tilt k) u := by
  rw [show face k s = fun u ↦ crd (Fin.insertNth k s 0) + tilt k u from funext (face_tilt k s)]
  exact (tilt k).hasFDerivAt.const_add _

theorem face_smooth (k : Fin 4) (s : ℝ) : ContDiff ℝ 2 (face k s) := by
  rw [show face k s = fun u ↦ crd (Fin.insertNth k s 0) + tilt k u from funext (face_tilt k s)]
  exact contDiff_const.add (tilt k).contDiff

theorem face_inj (k : Fin 4) {s : ℝ} (hs : s ≠ 0) (u : Fin 3 → ℝ) :
    Function.Injective (fderiv ℝ (unit ∘ face k s) u) := by
  apply (injective_iff_map_eq_zero _).2
  intro h e
  have ne := face_ne k hs u
  have hr := ((len_smooth ne).differentiableAt two_ne_zero).hasFDerivAt.comp u (face_deriv k s u)
  have hn : HasFDerivAt (unit ∘ face k s) (fderiv ℝ (unit ∘ face k s) u) u :=
    (((unit_smooth ne).comp u (face_smooth k s).contDiffAt).differentiableAt
      two_ne_zero).hasFDerivAt
  have hm := hr.smul hn
  have eq : (fun v ↦ (len ∘ face k s) v • (unit ∘ face k s) v) = face k s :=
    funext fun v ↦ unit_len (face_ne k hs v)
  have k₁ := hm.congr_of_eventuallyEq (f₁ := face k s)
    (Filter.Eventually.of_forall fun v ↦ (congrFun eq v).symm)
  have k₂ := congrArg (fun L ↦ L h) (k₁.unique (face_deriv k s u))
  simp only [add_apply, smul_apply, e, smul_zero, zero_add, ContinuousLinearMap.smulRight_apply]
    at k₂
  -- The coordinate `k` of a face is constant.
  have k₃ := congrFun (congrArg crd.symm k₂) k
  rw [tilt_apply, crd.symm_apply_apply, Fin.insertNth_apply_same, map_smul] at k₃
  have ne' : crd.symm ((unit ∘ face k s) u) k ≠ 0 := by
    intro z
    have := congrFun (congrArg crd.symm (congrFun eq u)) k
    rw [map_smul, face_crd, Pi.smul_apply, z, smul_zero] at this
    exact hs this.symm
  rw [Pi.smul_apply, smul_eq_mul] at k₃
  rw [(mul_eq_zero.1 k₃).resolve_right ne', zero_smul, tilt_apply] at k₂
  have k₄ := crd.injective (k₂.symm.trans (map_zero crd).symm)
  funext j
  simpa using congrFun k₄ (k.succAbove j)

/-- Every ray meets a face. -/
theorem ray (p : Pl) (hp : p ≠ 0) : ∃ (k : Fin 4) (s : ℝ) (u : Fin 3 → ℝ) (r : ℝ),
    (s = 1 ∨ s = -1) ∧ 0 < r ∧ p = r • face k s u := by
  have x0 : crd.symm p ≠ 0 := fun e ↦ hp (by simpa using congrArg crd e)
  obtain ⟨k, hk⟩ := Function.ne_iff.1 x0
  have hk : crd.symm p k ≠ 0 := hk
  refine ⟨k, SignType.sign (crd.symm p k), fun j ↦ |crd.symm p k|⁻¹ * crd.symm p (k.succAbove j),
    |crd.symm p k|, ?_, abs_pos.2 hk, ?_⟩
  · rcases lt_or_gt_of_ne hk with h | h
    · right
      simp [sign_neg h]
    · left
      simp [sign_pos h]
  · apply crd.symm.injective
    rw [map_smul, face, crd.symm_apply_apply]
    funext i
    have a := abs_pos.2 hk
    induction i using Fin.succAboveCases k with
    | x => simp [abs_mul_sign]
    | p j =>
      simp only [Pi.smul_apply, Fin.insertNth_apply_succAbove, smul_eq_mul]
      rw [mul_inv_cancel_left₀ a.ne']

/-- Derivatives of a function that is constant along rays. -/
theorem hom_onto {f : Pl → ℂ} (hf : Hom f) (sm : ∀ p ≠ 0, ContDiffAt ℝ 2 f p) {q : Pl} (hq : q ≠ 0)
    {r : ℝ} (hr : 0 < r) (h : Function.Surjective (fderiv ℝ f q)) :
    Function.Surjective (fderiv ℝ f (r • q)) := by
  have ne : r • q ≠ 0 := smul_ne_zero hr.ne' hq
  have a : HasFDerivAt (fun p : Pl ↦ r • p) (r • ContinuousLinearMap.id ℝ Pl) q :=
    (hasFDerivAt_id q).const_smul r
  have b := ((sm _ ne).differentiableAt two_ne_zero).hasFDerivAt.comp q a
  have e : f ∘ (fun p : Pl ↦ r • p) = f := funext fun p ↦ hf r hr p
  rw [e] at b
  rw [b.fderiv] at h
  exact Function.Surjective.of_comp h

theorem jet_bound (c : Co) (p : Pl) (h₁ : ‖p.1‖ ≤ 1) (h₂ : ‖p.2‖ ≤ 1) : ‖jet c p‖ ≤ 10 * ‖c‖ := by
  have one (c : Fin 5 → ℂ) {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
      ‖x ^ 3 * inv c x y‖ ≤ 5 * ‖c‖ := by
    have n (i) : ‖c i‖ ≤ ‖c‖ := norm_le_pi_norm c i
    have m {a : ℂ} (i : Fin 5) (ha : ‖a‖ ≤ 1) : ‖c i * a‖ ≤ ‖c‖ := by
      rw [norm_mul]
      exact (mul_le_mul (n i) ha (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
    have t {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ 1 := by
      rw [norm_mul]
      exact mul_le_one₀ ha (norm_nonneg _) hb
    have cx : ‖conj x‖ ≤ 1 := by rwa [Complex.norm_conj]
    have cy : ‖conj y‖ ≤ 1 := by rwa [Complex.norm_conj]
    have pw (k : ℕ) : ‖x ^ k‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hx
    have s : ‖inv c x y‖ ≤ 5 * ‖c‖ := by
      unfold inv
      refine (norm_add_le _ _).trans ?_
      refine (add_le_add_left (norm_add_le _ _) _).trans ?_
      refine (add_le_add_left (add_le_add_left (norm_add_le _ _) _) _).trans ?_
      refine (add_le_add_left (add_le_add_left (add_le_add_left (norm_add_le _ _) _) _) _).trans ?_
      have := n 0
      have := m 1 (pw 9)
      have := m 2 (t hx cx)
      have := m 3 (t cx hy)
      have := m 4 (t hx cy)
      linarith
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pw 3)).trans s
  have a := (one c.1 h₁ h₂).trans (mul_le_mul_of_nonneg_left (norm_fst_le c) (by norm_num))
  have b := (one c.2 h₂ h₁).trans (mul_le_mul_of_nonneg_left (norm_snd_le c) (by norm_num))
  exact (norm_add_le _ _).trans (by linarith)

/-- The family with an idle second parameter. -/
theorem Fam.idle {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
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

theorem unit_le {p : Pl} (hp : p ≠ 0) : ‖(unit p).1‖ ≤ 1 ∧ ‖(unit p).2‖ ≤ 1 := by
  have h := len_unit hp
  have e : quad (unit p) = 1 := by
    have := Real.sq_sqrt (quad_pos (unit_ne hp)).le
    rw [← this, show √(quad (unit p)) = 1 from h, one_pow]
  rw [quad_eq] at e
  constructor <;> nlinarith [sq_nonneg ‖(unit p).1‖, sq_nonneg ‖(unit p).2‖,
    norm_nonneg (unit p).1, norm_nonneg (unit p).2]

theorem pos_co : 0 < finrank ℝ Co := finrank_pos

theorem good_pair {g : Pl → ℂ} (hg : Continuous g)
    (wt : ∀ a : ℂ, a ^ 9 = 1 → ∀ p, len p = 1 → g (a * p.1, a * p.2) = a ^ 3 * g p) {ε : ℝ}
    (hε : 0 < ε) : ∃ f k : Pl → ℂ, (∀ p ≠ 0, ContDiffAt ℝ 2 f p) ∧ (∀ p ≠ 0, ContDiffAt ℝ 2 k p) ∧
      Weight f ∧ Weight k ∧ Hom f ∧ Hom k ∧ (∀ p ≠ 0, ‖f p - g (unit p)‖ < ε) ∧
      (∀ p ≠ 0, f p = 0 → Function.Surjective (fderiv ℝ f p)) ∧
      ∀ p ≠ 0, f p ≠ 0 ∨ k p ≠ 0 := by
  obtain ⟨f₀, sm, w₀, h₀, near⟩ := smoothing hg wt (half_pos hε)
  let sg (b : Bool) : ℝ := if b then 1 else -1
  have sg0 (b) : sg b ≠ 0 := by cases b <;> simp [sg]
  let Ψ (i : Fin 4 × Bool) : Co → (Fin 3 → ℝ) → ℂ := fun c u ↦ jet c (unit (face i.1 (sg i.2) u))
  have H (i) : Fam Set.univ (Ψ i) :=
    jet_fam.pull isOpen_univ (j := unit ∘ face i.1 (sg i.2))
      (fun u _ ↦ (unit_smooth (face_ne _ (sg0 _) u)).comp u (face_smooth _ _).contDiffAt)
      (fun u _ ↦ unit_ne (face_ne _ (sg0 _) u)) fun u _ ↦ face_inj _ (sg0 _) u
  let z (i : Fin 4 × Bool) : (Fin 3 → ℝ) → ℂ := f₀ ∘ face i.1 (sg i.2)
  have hz (i) : ∀ u ∈ Set.univ, ContDiffAt ℝ 2 (z i) u := fun u _ ↦
    (sm _ (face_ne _ (sg0 _) u)).comp u (face_smooth _ _).contDiffAt
  let S₁ (i : Fin 4 × Bool) : Set (Co × Co) := {a | ∃ p ∈ Set.univ, z i p + Ψ i a.1 p = 0 ∧
    ¬Function.Surjective (fderiv ℝ (fun q ↦ z i q + Ψ i a.1 q) p)}
  let S₂ (i : Fin 4 × Bool) : Set (Co × Co) := {a | ∃ p ∈ Set.univ, z i p + Ψ i a.1 p = 0 ∧
    (0 : ℂ) + Ψ i a.2 p = 0}
  have pos : 0 < finrank ℝ (Co × Co) := by
    rw [finrank_prod]
    have := pos_co
    omega
  have d₁ (i) : dimH (S₁ i) < finrank ℝ (Co × Co) := (H i).idle.reg (hz i) pos
  have d₂ (i) : dimH (S₂ i) < finrank ℝ (Co × Co) :=
    (H i).apart (w₀ := fun _ ↦ 0) (hz i) (fun _ _ ↦ contDiffAt_const) (by simp) pos_co
  have all : dimH (⋃ i, S₁ i ∪ S₂ i) < finrank ℝ (Co × Co) := by
    rw [dimH_iUnion]
    obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i ↦ dimH (S₁ i ∪ S₂ i))
    rw [← hi, dimH_union]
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
  have idx {k : Fin 4} {s : ℝ} (hs : s = 1 ∨ s = -1) : ∃ i : Fin 4 × Bool, i.1 = k ∧ sg i.2 = s := by
    rcases hs with rfl | rfl
    · exact ⟨(k, true), rfl, rfl⟩
    · exact ⟨(k, false), rfl, rfl⟩
  refine ⟨f, k, fs, fun p hp ↦ js d hp, fun a ha p ↦ ?_, weight_unit (jet_weight d), fh, kh,
    fun p hp ↦ ?_, fun p hp e ↦ ?_, fun p hp ↦ ?_⟩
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
  · obtain ⟨j, s, u, r, hs, hr, rfl⟩ := ray p hp
    obtain ⟨i, rfl, rfl⟩ := idx (k := j) hs
    have ne := face_ne i.1 (sg0 i.2) u
    refine hom_onto fh fs ne hr ?_
    rw [fh r hr] at e
    have h := (good i).1
    simp only [S₁, Set.mem_ofPred_eq, Set.mem_univ, true_and, not_exists, not_and, not_not] at h
    have on := h u e
    have ch : HasFDerivAt (fun q ↦ z i q + Ψ i c q) _ u :=
      ((fs _ ne).differentiableAt two_ne_zero).hasFDerivAt.comp u (face_deriv i.1 (sg i.2) u)
    rw [ch.fderiv] at on
    exact Function.Surjective.of_comp on
  · by_contra con
    push Not at con
    obtain ⟨e₁, e₂⟩ := con
    obtain ⟨j, s, u, r, hs, hr, rfl⟩ := ray p hp
    obtain ⟨i, rfl, rfl⟩ := idx (k := j) hs
    rw [fh r hr] at e₁
    rw [kh r hr] at e₂
    exact (good i).2 ⟨u, trivial, e₁, (zero_add _).trans e₂⟩

end Chiral.Generic
