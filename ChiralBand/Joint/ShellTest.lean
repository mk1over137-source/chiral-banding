-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.ShellAction
public import ChiralBand.Joint.ShellFundamental
public import ChiralBand.Joint.OrientActual

@[expose] public section

/-! For a rotation pair the mixed term is determined by the squares, so the test
reduces to two positive squares, one in the shell and one in the projective piece
(`square_test`). If both caps carry the same class downstairs, one such pair of
positive squares decides the test for both (`one_cap`). -/
noncomputable section
namespace Chiral.ShellRep
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CapHomology hiding Deck
open Pinch FreePlug LensTower Relative DoubleCyl LocalForm Calibration
open Cap LensTower.Cyclic

def pair (h : H) (a : Dual ShellCone) (p : Dual PlaneCone) : Directions :=
  ⟨a,spinDual h a,p⟩

theorem square_test {h : H} (ne : h ≠ 1) (a : Dual ShellCone) (p : Dual PlaneCone)
    (v : H4 (Cone rim)) :
    tests v (pair h a p) ↔ 0 < sqr (push4 toShell v) a ∧ 0 < sqr (push4 toPlane v) p := by
  let c := push4 toShell v
  have inv (b : Dual ShellCone) : sqr c (spinDual h b) = sqr c b :=
    (pull_sqr (spinCone h) c b).trans (by rw [fixed])
  have k : sqr c (a + spinDual h a) = sqr c a := by
    rw [eq_neg_of_add_eq_zero_left (orbit_zero ne a),← neg_one_smul ℚ,smul_sqr,inv,inv]
    ring
  constructor
  · exact fun s => ⟨s.1,s.2.2⟩
  rintro ⟨ha,hp⟩
  refine ⟨ha,?_,hp⟩
  change (sqr c (a + spinDual h a) - sqr c a - sqr c (spinDual h a))^2 <
    4 * sqr c a * sqr c (spinDual h a)
  rw [k,inv]
  change 0 < sqr c a at ha
  nlinarith [sq_pos_of_pos ha]

def localSquare (v : H4 (Cone lowRim)) (φ : Dual (Cone rim)) :=
  sqr v (coneDescend φ)

theorem local_neg (v : H4 (Cone lowRim)) (φ : Dual (Cone rim)) :
    localSquare (-v) φ = -localSquare v φ := by
  simp only [localSquare,sqr,map_neg,LinearMap.neg_apply]

variable (R : SmoothData) {b : R.surgery.trace.W}
  (χ : FundamentalGroup R.surgery.trace.W b →* Deck) (hs : Function.Surjective χ)
  (u : H4 (Cap.Base R)) (v : H4 (Cone lowRim))

theorem transfer_sign {i : Fin 2} (e : push4 (basePinch R i) u = v)
    {X : Type} [TopologicalSpace X] (f : C(Cone rim,X)) (φ : Dual X) :
    0 < sqr (push4 f (piece R χ hs u i)) φ ↔ 0 < localSquare v (pull f φ) := by
  have k := cone_descend_eval R χ hs u i (pull f φ) (pull f φ)
  rw [e] at k
  change localSquare v (pull f φ) = sqr (piece R χ hs u i) (pull f φ) / 3 at k
  rw [k,pull_sqr,div_pos_iff_of_pos_right (by norm_num : (0:ℚ) < 3)]

theorem one_cap (e : ∀ i, push4 (basePinch R i) u = v)
    {h : H} (ne : h ≠ 1) (a : Dual ShellCone) (p : Dual PlaneCone) :
    (∀ i, tests (piece R χ hs u i) (pair h a p)) ↔
      0 < localSquare v (pull toShell a) ∧ 0 < localSquare v (pull toPlane p) := by
  have k (i : Fin 2) := (square_test ne a p (piece R χ hs u i)).trans
    (and_congr (transfer_sign R χ hs u v (e i) toShell a)
      (transfer_sign R χ hs u v (e i) toPlane p))
  exact ⟨fun g => (k 0).mp (g 0),fun t i => (k i).mpr t⟩

end Chiral.ShellRep
