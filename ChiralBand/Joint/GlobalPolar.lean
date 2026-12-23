-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.GlobalPair
public import ChiralBand.Joint.GlobalSylvester

@[expose] public section

/-! Use independent functionals on the shell and projective pieces.
No geometric symmetry hypothesis is needed to evaluate their squares. -/
noncomputable section
namespace Chiral.LocalForm
open Pinch Relative FreePlug LensTower Cap
open CapHomology hiding Deck
open LensTower.Cyclic Calibration

structure Directions where
  f : Dual ShellCone
  g : Dual ShellCone
  p : Dual PlaneCone

def tripleMap (d : Directions) : Calibration.V 3 →ₗ[ℚ] Dual (Cone rim) :=
  (pull toShell).comp ((LinearMap.proj 0).smulRight d.f + (LinearMap.proj 1).smulRight d.g) +
    (pull toPlane).comp ((LinearMap.proj 2).smulRight d.p)

theorem expand_two {X : Type} [TopologicalSpace X] (u : H4 X) (f g : Dual X) (x y : ℚ) :
    sqr u (x • f + y • g) =
    sqr u f * x^2 + (sqr u (f+g) - sqr u f - sqr u g) * x * y + sqr u g * y^2 := by
  simp only [sqr,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,smul_eq_mul]
  ring

def polynomial (v : H4 (Cone rim)) (d : Directions) :=
  block (sqr (push4 toShell v) d.f) (sqr (push4 toShell v) d.g)
    (sqr (push4 toShell v) (d.f + d.g)) (sqr (push4 toPlane v) d.p)

theorem evaluate_piece (v : H4 (Cone rim)) (d : Directions) (x : Calibration.V 3) :
    sqr v (tripleMap d x) = polynomial v d x := by
  change sqr v (pull toShell (x 0 • d.f + x 1 • d.g) + pull toPlane (x 2 • d.p)) = _
  rw [separate,expand_two,smul_sqr]
  unfold polynomial block
  ring

def tests (v : H4 (Cone rim)) (d : Directions) : Prop :=
  let u := push4 toShell v
  0 < sqr u d.f ∧
  (sqr u (d.f + d.g) - sqr u d.f - sqr u d.g)^2 < 4 * sqr u d.f * sqr u d.g ∧
  0 < sqr (push4 toPlane v) d.p

theorem tests_iff (v : H4 (Cone rim)) (d : Directions) :
    tests v d ↔ ∀ x, x ≠ 0 → 0 < polynomial v d x := by
  unfold tests polynomial
  dsimp only
  exact block_iff _ _ _ _

variable (R : SmoothData) {b : R.surgery.trace.W}
  (χ : FundamentalGroup R.surgery.trace.W b →* Deck) (hs : Function.Surjective χ)
  (u : H4 (Cap.Base R))

def embedAt (i : Fin 2) (d : Directions) :=
  (pinchedDual R i).comp (tripleMap d)

def embedBoth (d : Fin 2 → Directions) : Caps →ₗ[ℚ] Dual (Cap.Base R) :=
  (embedAt R 0 (d 0)).coprod (embedAt R 1 (d 1))

theorem evaluate_end (i : Fin 2) (d : Directions) (x : Calibration.V 3) :
    sqr u (embedAt R i d x) = polynomial (piece R χ hs u i) d x / 3 := by
  rw [← evaluate_piece]
  exact pinched_eval R χ hs u i _ _

theorem disjoint_ends {i j : Fin 2} (h : i ≠ j) (a e : Directions) (x y : Calibration.V 3) :
    embedAt R j e y (capH4 (Cap.Base R) u (embedAt R i a x)) = 0 :=
  separated (GlueCover.both (bottom R.surgery.trace)) lowRim h u
    (coneDescend (tripleMap a x)) (coneDescend (tripleMap e y))

theorem global_polynomial (d : Fin 2 → Directions) (x : Caps) :
    sqr u (embedBoth R d x) =
      (polynomial (piece R χ hs u 0) (d 0) x.1 + polynomial (piece R χ hs u 1) (d 1) x.2) / 3 := by
  rw [embedBoth,LinearMap.coprod_apply,add_sqr _ _ _
    (disjoint_ends R u (show (1:Fin 2) ≠ 0 by decide) _ _ _ _)
    (disjoint_ends R u (show (0:Fin 2) ≠ 1 by decide) _ _ _ _),
    evaluate_end R χ hs u 0,evaluate_end R χ hs u 1,add_div]

end Chiral.LocalForm
