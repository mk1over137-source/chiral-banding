-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import Mathlib

/-!
# No single band takes the torus knot `T(2,9)` to its mirror image

This file states the order-nine case of the paper *Chirally cosmetic bandings of two-strand torus
links*, https://hexagonmath.org/2612.06010v1. The proof is in `Solution.lean` and the modules it
imports.

A band attached to a knot `K` is an embedded square that meets `K` exactly in two opposite edges.
The band move deletes these two edges from `K` and adds the two others. Smoothing a crossing of a
diagram is a band move, and every band move comes from a smoothing of some diagram. Which knots
can be turned into their mirror image by one such move?

For the torus knots `T(2,m)` with odd `m > 1`, A. H. Moore and M. Vazquez
(https://arxiv.org/abs/1806.02440) showed that among square-free `m` only `m = 5` is possible.
C. Livingston (*Chiral smoothings of knots*, https://arxiv.org/abs/1809.07619, Theorem 12) showed
that only `m = 5` and `m = 9` are possible for any `m`, and wrote in Section 5: "The case of T(2,9)
is unknown." Z. Wu and J. Yang (https://arxiv.org/abs/2504.02325, Corollary 1.5) treated all links
`T(2,n)` and left `n = 9` and `n = 10` open. For `m = 5` a band exists, by A. Zeković
(https://doi.org/10.2298/YJOR131210044Z). Two earlier claims that `T(2,9)` has no such band do not
stand. J. Yang withdrew https://arxiv.org/abs/2108.06199 in April 2025, and the errata to T. Ito's
article (https://doi.org/10.1090/proc/16964, https://arxiv.org/abs/2311.08676v2) say that its
Theorem 2, on which the claim rests, is invalid. Neither is used here.

The theorem below excludes `m = 9`. Together with Livingston's theorem it follows that `T(2,5)` is
the only knot `T(2,m)`, `m > 1`, that one band move takes to its mirror image. This last conclusion
is not formalized.

## How the definitions model the question

* A knot is a subset of `ℝ³`, without orientation. Livingston works in `S³` and asks for the
  mirror image with the string orientation reversed. A knot, a band and an ambient isotopy in `S³`
  can be moved off a point, and torus knots are reversible, so the question is the same.
* `AmbientIsotopic` uses a continuous family of homeomorphisms of `ℝ³` that starts at the identity.
  The homeomorphisms need not be smooth, so the theorem is at least as strong as with smooth
  isotopies. They preserve orientation because they are joined to the identity, so the definition
  distinguishes a chiral knot from its mirror image.
* The band is attached to some smooth representative `K'` of the knot type and is itself smooth.
  This excludes wild bands. The result of the band move has corners and is compared with `T(2,-9)`
  up to ambient isotopy.
* For odd `m`, `torusKnot m` is the usual curve on a torus of revolution that winds twice around the
  axis and `m` times around the core. For even `m` it is one component of the link `T(2,m)`.
  Changing the sign of `m` reflects it in the plane `z = 0`. With this parametrisation
  `torusKnot 9` is the left-handed knot and `torusKnot (-9)` the right-handed one, which many
  authors call `T(2,9)`. The last two theorems cover both directions, so the choice of hand does
  not matter.
* The band may have any number of half twists. Since the result is to be a knot and not a link of
  two components, only bands that do not respect an orientation of the knot can satisfy the
  condition. The theorem does not assume this.

The definitions are those of the formal statement `arxiv-1809.07619` of Left to Solve
(https://lefttosolve.com/p/arxiv-1809.07619), written by @myonlinecode1988, with a new namespace
and the keyword `noncomputable` added to `torusKnot`. The four statements before the main theorem
are checks of the definitions. They say that `torusKnot` gives smooth knots with the expected
mirror images, that ambient isotopy is an equivalence relation, and that bands exist.
-/

@[expose] public section

namespace ChiralBand
open scoped ContDiff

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

/-- For odd `m` the set `torusKnot m` is a smooth knot. -/
theorem isSmoothKnot_torusKnot {m : ℤ} (hm : Odd m) : IsSmoothKnot (torusKnot m) := by
  sorry

/-- `torusKnot (-m)` is the image of `torusKnot m` under the reflection in the plane `z = 0`. -/
theorem torusKnot_neg (m : ℤ) :
    torusKnot (-m) = (fun p : E3 => !₂[p 0, p 1, -p 2]) '' torusKnot m := by
  sorry

/-- Ambient isotopy is an equivalence relation. -/
theorem ambientIsotopic_equivalence : Equivalence AmbientIsotopic := by
  sorry

/-- There is a smooth knot with a band attached to it. -/
theorem exists_band : ∃ K b, IsSmoothKnot K ∧ IsBand K b := by
  sorry

/-- **No single band move takes the torus knot `T(2,9)` to its mirror image `T(2,-9)`.** Since
smoothing a crossing is a band move, no diagram of `T(2,9)` has a crossing whose smoothing gives a
diagram of `T(2,-9)`. This consequence is not formalized. -/
theorem not_convertible_nine :
    ¬ ConvertibleBySingleSmoothing (torusKnot 9) (torusKnot (-9)) := by
  sorry

/-- The same statement with the two hands exchanged. -/
theorem not_convertible_neg_nine :
    ¬ ConvertibleBySingleSmoothing (torusKnot (-9)) (torusKnot 9) := by
  sorry

end ChiralBand
