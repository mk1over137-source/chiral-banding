-- Credit: @myonlinecode1988 (formal statement), Left to Solve, Apache-2.0
-- Source: https://lefttosolve.com/p/arxiv-1809.07619
module

public import Mathlib

/-!
# Knots, bands and band moves

The definitions of the formal statement `arxiv-1809.07619` of Left to Solve, by @myonlinecode1988,
in a new namespace. `Challenge.lean` contains the same definitions and explains how they model the
question.
-/

@[expose] public section

namespace ChiralBand
open scoped ContDiff

-- BEGIN DEFINITIONS
/-- Euclidean three-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The standard parametrisation of the torus knot `T(2,m)` (for odd `m`) on the torus of
revolution with core radius `2` and tube radius `1` around the `z`-axis. -/
noncomputable def torusKnotPoint (m : ℤ) (t : ℝ) : E3 :=
  !₂[(2 + Real.cos (m * t)) * Real.cos (2 * t),
     (2 + Real.cos (m * t)) * Real.sin (2 * t),
     Real.sin (m * t)]

/-- The torus knot `T(2,m)` as a subset of `ℝ³`. -/
noncomputable def torusKnot (m : ℤ) : Set E3 := Set.range (torusKnotPoint m)

/-- `K` is a smooth knot: the image of a smooth embedding of the circle `ℝ / ℤ`. -/
def IsSmoothKnot (K : Set E3) : Prop :=
  ∃ γ : ℝ → E3, ContDiff ℝ ∞ γ ∧ Function.Periodic γ 1 ∧ Set.InjOn γ (Set.Ico 0 1) ∧
    (∀ t, deriv γ t ≠ 0) ∧ Set.range γ = K

/-- `A` and `B` are ambient isotopic: a family of homeomorphisms of `ℝ³`, depending
continuously on the time `s ∈ [0,1]` (together with the inverses) and starting at the
identity, carries `A` onto `B` at time `1`. -/
def AmbientIsotopic (A B : Set E3) : Prop :=
  ∃ F : unitInterval → E3 ≃ₜ E3,
    Continuous (fun p : unitInterval × E3 => F p.1 p.2) ∧
    Continuous (fun p : unitInterval × E3 => (F p.1).symm p.2) ∧
    (∀ x, F 0 x = x) ∧ F 1 '' A = B

/-- The closed unit square, the model of a band. -/
def square : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1

/-- The two edges `[0,1] × {0, 1}` along which a band is attached to the knot. -/
def attachingEdges : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ {0, 1}

/-- The two other edges `{0, 1} × [0,1]` of the band. -/
def freeEdges : Set (ℝ × ℝ) := {0, 1} ×ˢ Set.Icc 0 1

/-- `b` is a band attached to `K`: a smooth embedding of the closed unit square (smooth,
injective, with injective derivative at every point of the square) meeting `K` exactly in
the image of the two attaching edges. -/
def IsBand (K : Set E3) (b : ℝ × ℝ → E3) : Prop :=
  ContDiff ℝ ∞ b ∧ Set.InjOn b square ∧
    (∀ p ∈ square, Function.Injective (fderiv ℝ b p)) ∧
    b '' square ∩ K = b '' attachingEdges

/-- The result of the band move along `b`: remove the attaching edges from `K` and add the
free edges of the band. -/
def bandMove (K : Set E3) (b : ℝ × ℝ → E3) : Set E3 :=
  (K \ b '' attachingEdges) ∪ b '' freeEdges

/-- A single smoothing (equivalently, a single band move) converts the knot `K` into the knot
`J`: some smooth representative `K'` of the knot type of `K` carries a band whose band move
is ambient isotopic to `J`. -/
def ConvertibleBySingleSmoothing (K J : Set E3) : Prop :=
  ∃ K' : Set E3, IsSmoothKnot K' ∧ AmbientIsotopic K K' ∧
    ∃ b : ℝ × ℝ → E3, IsBand K' b ∧ AmbientIsotopic (bandMove K' b) J
-- END DEFINITIONS

end ChiralBand
