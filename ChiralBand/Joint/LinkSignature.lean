-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.JoinSigns
public import ChiralBand.Joint.ShuffleEval
public import ChiralBand.Joint.BordismCapEval

@[expose] public section

/-! Signature of the actual rational degree-two pairing. These are
algebraic indices, without any nonsingularity or manifold assumption. -/
noncomputable section
namespace Chiral.Links
open Module Relative LocalForm Calibration Cap QuadraticForm
open LensTower.Cyclic
open CapHomology hiding Deck
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def formOf (u : H4 X) : QuadraticForm ℚ (LocalForm.Dual X) :=
  LinearMap.BilinMap.toQuadraticMap ((Module.Dual.eval ℚ (H2 X)).comp (capH4 X u))

def signature (u : H4 X) : ℤ := (sigPos (formOf u) : ℤ) - sigNeg (formOf u)

theorem positive_index {A B : Type} [AddCommGroup A] [Module ℚ A] [AddCommGroup B]
    [Module ℚ B] [FiniteDimensional ℚ B] (q : QuadraticForm ℚ B) (f : A →ₗ[ℚ] B)
    (h : ∀ x, x ≠ 0 → 0 < q (f x)) : finrank ℚ A ≤ sigPos q := by
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    by_contra hn
    have := h x hn
    simp [hx] at this
  rw [(LinearEquiv.ofInjective f hf).finrank_eq]
  apply le_sigPos_of_posDef
  rintro ⟨_,x,rfl⟩ hn
  exact h x (by rintro rfl; simp at hn)

theorem pos_mono {A B : Type} [AddCommGroup A] [Module ℚ A] [AddCommGroup B]
    [Module ℚ B] [FiniteDimensional ℚ A] [FiniteDimensional ℚ B]
    (p : QuadraticForm ℚ A) (q : QuadraticForm ℚ B) (f : A →ₗ[ℚ] B)
    (h : ∀ x, 0 < p x → 0 < q (f x)) : sigPos p ≤ sigPos q := by
  obtain ⟨S,hs,hp⟩ := exists_finrank_eq_sigPos_and_posDef p
  rw [← hs]
  exact positive_index q (f.comp S.subtype) fun x hx => h _ (hp x hx)

theorem pull_indices [FiniteDimensional ℚ (H2 X)] [FiniteDimensional ℚ (H2 Y)]
    (f : C(Y,X)) (u : H4 X) (v : H4 Y) {d : ℚ} (hd : 0 < d) (h : push4 f v = d • u) :
    sigPos (formOf u) ≤ sigPos (formOf v) ∧ sigNeg (formOf u) ≤ sigNeg (formOf v) := by
  have scale (x : LocalForm.Dual X) : formOf v (pull f x) = d * formOf u x :=
    capH4_degree f v u d h x x
  constructor
  · apply pos_mono _ _ (pull f)
    intro x hx
    rw [scale]
    exact mul_pos hd hx
  · rw [← sigPos_neg, ← sigPos_neg]
    apply pos_mono (-(formOf u)) (-(formOf v)) (pull f)
    intro x hx
    change 0 < -(formOf u x) at hx
    change 0 < -(formOf v (pull f x))
    rw [scale,← mul_neg]
    exact mul_pos hd hx

theorem gap (R : SmoothData) {b : R.surgery.trace.W}
    (χ : FundamentalGroup R.surgery.trace.W b →* Deck) (hs : Function.Surjective χ)
    (u : H4 (Cap.Base R)) (d : Fin 2 → Directions) (t : ∀ j, tests (piece R χ hs u j) (d j))
    (v : H4 (Cap.Top R χ hs)) {degree : ℚ} (hp : 0 < degree)
    (h : push4 (projection R χ hs) v = degree • u) :
    5 ≤ signature u ∧ 8 ≤ 3 * signature u - signature v ∧ 3 * signature u - signature v ≤ 16 := by
  obtain ⟨l,r⟩ := capped_ranks R χ hs
  have := l.finite
  have := r.finite
  have six := positive_index (formOf u) (embedBoth R d) ((positive_iff R χ hs u d).mp t)
  rw [cap_rank] at six
  obtain ⟨plus,minus⟩ := pull_indices (projection R χ hs) u v hp h
  have a := (formOf u).sigPos_add_sigNeg_add_radical
  have b' := (formOf v).sigPos_add_sigNeg_add_radical
  rw [Subspace.dual_finrank_eq] at a b'
  have := l.rank
  have := r.rank
  unfold signature
  omega

/-- A band would force an explicit signature gap on a genuine compact
principal cover. There is no assertion of manifold charts here. -/
theorem forced_gap (hm : ChiralBand.ConvertibleBySingleSmoothing (ChiralBand.torusKnot 9) (ChiralBand.torusKnot (-9))) :
    ∃ (R : SmoothData) (b : R.surgery.trace.W)
      (χ : FundamentalGroup R.surgery.trace.W b →* Deck) (hs : Function.Surjective χ)
      (u : H4 (Cap.Base R)),
      letI := Principal.action R χ hs
      let v := transfer4 R χ hs u
      CompactSpace (Cap.Base R) ∧ T2Space (Cap.Base R) ∧
      CompactSpace (Cap.Top R χ hs) ∧ T2Space (Cap.Top R χ hs) ∧
      IsQuotientCoveringMap (projection R χ hs) Deck ∧
      (∀ x, Nat.card (projection R χ hs ⁻¹' {x}) = 3) ∧
      (∀ j, push4 (basePinch R j) u = push4 (basePinch R 0) u) ∧
      push4 (projection R χ hs) v = (3 : ℚ) • u ∧
      5 ≤ signature u ∧ 8 ≤ 3 * signature u - signature v ∧ 3 * signature u - signature v ≤ 16 := by
  obtain ⟨R,b,χ,hs⟩ := order_three hm
  obtain ⟨u,d,e,t⟩ := ShellRep.oriented R Join.signs
  have h := push4_transfer4 R χ hs u
  exact ⟨R,b,χ,hs,u,Cap.baseCompact R,Cap.baseHaus R,Cap.totalCompact R χ hs,
    Cap.totalHaus R χ hs,
    Principal.principal R χ hs,Cap.degree R χ hs,e,h,
    gap R χ hs u (fun _ => d) (t b χ hs) _ (by norm_num : (0:ℚ) < 3) h⟩

end Chiral.Links
