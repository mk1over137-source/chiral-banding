-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Law.Moves

@[expose] public section

/-! The local conditions under which the signature law is proved. -/

noncomputable section

namespace Chiral.Carrier

open Topology

section Defs

variable {M N V P : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Reflection in the line factor. -/
def flop (P : Type) [TopologicalSpace P] : P × ℝ ≃ₜ P × ℝ :=
  (Homeomorph.refl P).prodCongr (Homeomorph.neg ℝ)

/-- The image of a collar has the two sides `A` and `B`. -/
structure Wall (κ : P × ℝ → M) (A B : Set M) : Prop where
  emb : IsOpenEmbedding κ
  openA : IsOpen A
  openB : IsOpen B
  apart : Disjoint A B
  all : ∀ x, x ∈ A ∨ x ∈ B ∨ ∃ p, κ (p, 0) = x
  neg : ∀ p t, t < 0 → κ (p, t) ∈ A
  pos : ∀ p t, 0 < t → κ (p, t) ∈ B

/-- Over `U` the cover is three disjoint copies of `U`. -/
def Sheets (π : C(N, M)) (U : Set M) : Prop :=
  ∃ s : Fin 3 → M → N, (∀ r, ContinuousOn (s r) U) ∧ (∀ r, ∀ x ∈ U, π (s r x) = x) ∧
    (∀ r t, ∀ x ∈ U, s r x = s t x → r = t) ∧ ∀ y, π y ∈ U → ∃ r, s r (π y) = y

/-- The three sheet changes of a triple cover. -/
structure Turns (π : C(N, M)) (σ : Fin 3 → N → N) : Prop where
  cont : ∀ j, Continuous (σ j)
  foot : ∀ j y, π (σ j y) = π y
  all : ∀ y x, π y = π x → ∃ j, σ j y = x
  one : ∀ i j y, σ i y = σ j y → i = j

/-- The map `φ` is `C¹` at `x` in charts. -/
def Fits (𝒜 : (V → M) → V → Prop) (φ : M → M) (x : M) : Prop :=
  ∃ q u q' u', ∃ g : V → V, 𝒜 q u ∧ q u = x ∧ 𝒜 q' u' ∧ q' u' = φ x ∧ ContDiffAt ℝ 1 g u ∧
    g u = u' ∧ ∀ᶠ t in 𝓝 u, q' (g t) = φ (q t)

/-- The reflection of the collar. -/
def turnover (κ : P × ℝ → M) (x : M) : M := by
  classical exact if k : ∃ q, κ q = x then κ (flop P k.choose) else x

/-- The local conditions on the side `B` of a wall. -/
structure Side (π : C(N, M)) (κ : P × ℝ → M) (B : Set M) (σ : Fin 3 → N → N) (ω : ℂ)
    (𝒜 : (V → M) → V → Prop) (z w : C(N, ℂ)) (v : M → ℂ) : Prop where
  soft : Soft 𝒜
  surj : Function.Surjective π
  turns : Turns π σ
  root : IsPrimitiveRoot ω 3
  turn_z : ∀ j y, z (σ j y) = ω ^ (j : ℕ) * z y
  turn_w : ∀ j y, w (σ j y) = ω ^ (j : ℕ) * w y
  quot : ∀ y, v (π y) = z y / w y
  reg : ∀ y, (π y ∈ B ∨ ∃ p, κ (p, 0) = π y) → z y = 0 → w y ≠ 0 →
    ∃ q u, 𝒜 q u ∧ q u = π y ∧ ContDiffAt ℝ 1 (v ∘ q) u ∧
      Function.Surjective (fderiv ℝ (v ∘ q) u)
  wall : ∀ y p, κ (p, 0) = π y → z y = 0 → w y ≠ 0 ∧
    ∀ᶠ x in 𝓝 (π y), Fits 𝒜 (turnover κ) x ∧ v (turnover κ x) = v x
  twin : ∀ y, π y ∈ B → z y = 0 → w y = 0 → ∃ (q : V → M) (u : V) (l : V → N), 𝒜 q u ∧
    l u = y ∧ (∀ᶠ t in 𝓝 u, ContinuousAt l t ∧ π (l t) = q t) ∧
    ContDiffAt ℝ 1 (fun t ↦ (z (l t), w (l t))) u ∧
    Function.Bijective (fderiv ℝ (fun t ↦ (z (l t), w (l t))) u)

end Defs

theorem turnover_apply {M P : Type} [TopologicalSpace P] {κ : P × ℝ → M}
    (i : Function.Injective κ) (q : P × ℝ) : turnover κ (κ q) = κ (flop P q) := by
  have k : ∃ q', κ q' = κ q := ⟨q, rfl⟩
  rw [turnover, dite_eq_left k, i k.choose_spec]

end Chiral.Carrier
