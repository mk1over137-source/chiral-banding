-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.GlobalRotation
public import ChiralBand.Joint.PinchLine

@[expose] public section

/-! A reduction to two self-pairings on each upstairs cap.
No commutativity of cochains or identification of orientations is assumed. -/
noncomputable section
namespace Chiral.LocalForm
open Pinch Relative FreePlug LensTower
open CapHomology hiding Deck
open Calibration

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

abbrev Dual (X : Type) [TopologicalSpace X] := Module.Dual ℚ (H2 X)
abbrev pull (f : C(X,Y)) := (FundamentalPair.push f).dualMap
def sqr (c : H4 X) (a : Dual X) := a (capH4 X c a)

theorem pull_sqr (f : C(X,Y)) (c : H4 X) (a : Dual Y) :
    sqr c (pull f a) = sqr (push4 f c) a :=
  (capH4_push_eval f c a a).symm

theorem add_sqr (c : H4 X) (a b : Dual X)
    (h : a (capH4 X c b) = 0) (k : b (capH4 X c a) = 0) :
    sqr c (a+b) = sqr c a + sqr c b := by
  simp [sqr,map_add,h,k]

theorem smul_sqr (c : H4 X) (x : ℚ) (a : Dual X) :
    sqr c (x • a) = x^2 * sqr c a := by
  simp only [sqr,map_smul,LinearMap.smul_apply,smul_eq_mul]
  ring

variable (h : H) (a : Dual ShellCone)

variable (b : Dual CP2)

theorem separate (c : H4 (Cone rim)) (f : Dual ShellCone) (g : Dual PlaneCone) :
    sqr c (pull toShell f + pull toPlane g) =
      sqr (push4 toShell c) f + sqr (push4 toPlane c) g := by
  obtain ⟨U,V,p,q,hU,hV,cov,hp,hq⟩ := nested_cover
  rw [← pull_sqr,← pull_sqr]
  exact add_sqr _ _ _
    (orthogonal toPlane toShell q p V U hV hU (by rw [Set.union_comm,cov]) hq hp c g f)
    (orthogonal toShell toPlane p q U V hU hV cov hp hq c f g)

end Chiral.LocalForm
