-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.CapTrace
public import ChiralBand.Law.Loop

@[expose] public section

/-! The collar and the handle of a trace, lifted to a covering. -/

noncomputable section

namespace Chiral.Lifts

open Topology GlueCover CapHomology CapHomology.RealHandle LensTower LensTower.Cyclic
open scoped unitInterval

variable {W T L L' : Type} [TopologicalSpace W] [TopologicalSpace T] [TopologicalSpace L]
  [TopologicalSpace L']

/-- The start of the collar. -/
def start (A : Adjunction W L 1) : C(L, W) := ⟨fun x ↦ A.collar (x, 0), by fun_prop⟩

/-- A handle and its lifted boundary, compatible with a turn of order three. -/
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

theorem inj {x y : L'} (h : e x = e y) (k : q x = q y) : x = y :=
  (D.square.fiber (q y) (e y) (D.square.comm y)).unique ⟨k, h⟩ ⟨rfl, rfl⟩

/-- The lifted collar. -/
theorem collar : ∃ K : C(L' × I, T), (∀ x, K (x, 0) = e x) ∧ (∀ x t, p (K (x, t)) = A.collar (q x, t)) ∧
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

/-- The lifted handle. -/
theorem handle (s0 : S1) (t0 : T) (h0 : p t0 = A.handle (((0, (0, 0)), s0), 0)) :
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

/-- The attaching map, lifted. -/
theorem attach [T2Space T] [CompactSpace L'] [T2Space L] {K : C(L' × I, T)} (K0 : ∀ x, K (x, 0) = e x)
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

/-- A function on the cover: constant along the collar, and close to a constant on the handle. -/
theorem fill [T2Space T] [CompactSpace L'] {ω : ℂ} (h3 : ω ^ 3 = 1) (onto : Function.Surjective q)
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
