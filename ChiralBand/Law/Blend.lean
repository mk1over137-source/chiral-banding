-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import Mathlib
public import ChiralBand.Law.Turn

@[expose] public section

/-! Gluing local functions that never vanish, and the map to the circle that a
nowhere zero function on a triple cover gives. -/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Chiral.Carrier

open TopologicalSpace Topology ComplexConjugate

section Blend

variable {X Y ι : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [Fintype ι]

/-- Local functions that lie in a common half plane at every point can be
averaged to a function without zeros. The weights come from the base. -/
theorem blend (π : C(X, Y)) (O : ι → Set Y) (hO : ∀ i, IsOpen (O i)) (cov : ∀ y, ∃ i, y ∈ O i)
    (g : ι → X → ℂ) (hg : ∀ i x, π x ∈ O i → ContinuousAt (g i) x) (e : X → ℂ)
    (he : ∀ i x, π x ∈ O i → 0 < (g i x * conj (e x)).re) :
    ∃ ρ : ι → Y → ℝ, (∀ i y, ρ i y ≠ 0 → y ∈ O i) ∧
      Continuous (fun x ↦ ∑ i, (ρ i (π x) : ℂ) * g i x) ∧
      ∀ x, ∑ i, (ρ i (π x) : ℂ) * g i x ≠ 0 := by
  obtain ⟨f, hf⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ O hO
    fun y _ ↦ Set.mem_iUnion.2 (cov y)
  have mem (i y) (h : f i y ≠ 0) : y ∈ O i := hf i (subset_tsupport _ h)
  refine ⟨fun i y ↦ f i y, mem, continuous_finsetSum _ fun i _ ↦ ?_, fun x h ↦ ?_⟩
  · refine continuous_iff_continuousAt.2 fun x ↦ ?_
    by_cases hx : π x ∈ tsupport (f i)
    · have := ((f i).continuous.comp π.continuous).continuousAt (x := x)
      exact (Complex.continuous_ofReal.continuousAt.comp this).mul (hg i x (hf i hx))
    · have near : ∀ᶠ y in 𝓝 x, (f i (π y) : ℂ) * g i y = 0 := by
        filter_upwards [π.continuous.continuousAt.eventually
          ((isClosed_tsupport (f i)).isOpen_compl.mem_nhds hx)] with y hy
        rw [image_eq_zero_of_notMem_tsupport hy, Complex.ofReal_zero, zero_mul]
      exact (continuousAt_const (y := (0 : ℂ))).congr (near.mono fun y h ↦ h.symm)
  · have s := f.sum_eq_one (Set.mem_univ (π x))
    rw [finsum_eq_sum_of_fintype] at s
    have pos : 0 < ∑ i, f i (π x) * (g i x * conj (e x)).re := by
      obtain ⟨i, hi⟩ := f.exists_pos (Set.mem_univ (π x))
      refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨i, Finset.mem_univ _, mul_pos hi (he i x (mem i _ hi.ne'))⟩
      by_cases h : f j (π x) = 0
      · rw [h, zero_mul]
      · exact mul_nonneg (f.nonneg j _) (he j x (mem j _ h)).le
    have : (∑ i, (f i (π x) : ℂ) * g i x) * conj (e x) =
        ∑ i, (f i (π x) : ℂ) * (g i x * conj (e x)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
    have := congrArg Complex.re this
    rw [h, zero_mul, Complex.zero_re, Complex.re_sum] at this
    simp only [Complex.re_ofReal_mul] at this
    linarith

end Blend

section Descend

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A nowhere zero function that turns with the sheets of a triple cover shows
that the cover is pulled back from cubing on the circle. -/
theorem cube_of {π : C(X, Y)} (hπ : IsLocalHomeomorph π) (sur : Function.Surjective π)
    (s : C(X, ℂ)) (ne : ∀ x, s x ≠ 0)
    (move : ∀ x (c : ℂ), c ^ 3 = 1 → ∃ y, π y = π x ∧ s y = c * s x)
    (orbit : ∀ x y, π x = π y → ∃ c : ℂ, c ^ 3 = 1 ∧ s y = c * s x)
    (one : ∀ x y, π x = π y → s x = s y → x = y) :
    ∃ θ : C(Y, Circle), Cube θ π ⟨fun x ↦ way (s x), way_cont.comp_continuous s.continuous ne⟩ := by
  have root {c : ℂ} (h : c ^ 3 = 1) : c ≠ 0 ∧ way c ^ 3 = 1 := by
    have hc : c ≠ 0 := fun e ↦ by simp [e] at h
    refine ⟨hc, ?_⟩
    have : way c ^ 3 = way (c ^ 3) := by
      rw [pow_succ, pow_two, pow_succ, pow_two, way_mul_way (mul_ne_zero hc hc) hc,
        way_mul_way hc hc]
    rw [this, h]
    exact_mod_cast way_real one_pos
  have q : IsQuotientMap π := hπ.isOpenMap.isQuotientMap π.continuous sur
  let φ : C(X, Circle) := ⟨fun x ↦ way (s x), way_cont.comp_continuous s.continuous ne⟩
  have same (x y) (h : π x = π y) : φ x ^ 3 = φ y ^ 3 := by
    obtain ⟨c, hc, e⟩ := orbit x y h
    change way (s x) ^ 3 = way (s y) ^ 3
    rw [e, way_mul_way (root hc).1 (ne x), mul_pow, (root hc).2, one_mul]
  let ψ : C(X, Circle) := ⟨fun x ↦ φ x ^ 3, φ.continuous.pow 3⟩
  let θ : C(Y, Circle) := q.lift ψ fun x y h ↦ same x y h
  have hθ (x) : θ (π x) = φ x ^ 3 :=
    DFunLike.congr_fun (q.lift_comp ψ fun x y h ↦ same x y h) x
  refine ⟨θ, fun x ↦ (hθ x).symm, fun x y h e ↦ ?_, fun y z hz ↦ ?_⟩
  · obtain ⟨c, hc, k⟩ := orbit x y h
    have e : way (s x) = way (s y) := e
    rw [k, way_mul_way (root hc).1 (ne x)] at e
    have w1 : way c = 1 := mul_eq_right.1 e.symm
    have n : ‖c‖ = 1 := by
      have : ‖c‖ ^ 3 = 1 := by rw [← norm_pow, hc, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg c) (by norm_num)).1 this
    have : c = 1 := by rw [← way_mul c, w1, n]; simp
    exact one x y h (by rw [k, this, one_mul])
  · obtain ⟨x, rfl⟩ := sur y
    have e : (z * (φ x)⁻¹) ^ 3 = 1 := by rw [mul_pow, hz, hθ, inv_pow, mul_inv_cancel]
    obtain ⟨y, hy, k⟩ := move x ((z * (φ x)⁻¹ : Circle) : ℂ) (by exact_mod_cast congrArg Circle.coeHom e)
    refine ⟨y, hy, ?_⟩
    change way (s y) = z
    rw [k, way_mul_way (Circle.coe_ne_zero _) (ne x), way_circle]
    exact inv_mul_cancel_right _ _

end Descend

end Chiral.Carrier
