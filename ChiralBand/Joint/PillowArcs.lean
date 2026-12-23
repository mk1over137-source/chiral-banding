-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PillowDouble

@[expose] public section

/-!
# The two endpoint pairings

Label the four ends by two signs. The first tangle joins the two choices
of the first sign, and the second tangle joins the two choices of the
second sign. The arcs are parametrized by `line` and `crossing`. The map
`turn` exchanges the two signs of an end (`turn_corner`).
-/
noncomputable section
namespace Pillow
open CapHomology (S1)
open CapHomology.RealHandle Topology
open scoped unitInterval ComplexConjugate

open Set

def sign (b : Bool) : J :=
  if b then ⟨1,by norm_num,le_rfl⟩ else ⟨-1,le_rfl,by norm_num⟩

theorem sign_abs (b : Bool) : |(sign b).val| = 1 := by cases b <;> norm_num [sign]

def tip (b : Bool) : S1 :=
  PiHandle.roundCircle.symm (angle (sign b).val 0
    (by rw [(abs_one _).mp (sign_abs b)]; norm_num))

theorem tip_x (b : Bool) : x (PiHandle.roundCircle (tip b)) = (sign b).val := by
  rw [tip,PiHandle.roundCircle.apply_symm_apply]
  rfl

theorem tip_y (b : Bool) : y (PiHandle.roundCircle (tip b)) = 0 := by
  rw [tip,PiHandle.roundCircle.apply_symm_apply]
  rfl

def middle : J := ⟨0,by norm_num,by norm_num⟩

theorem tip_square (b : Bool) :
    square (Dual.standard.q (tip b,1)) = (sign b,middle) := by
  apply plain_inj
  rw [square_apply]
  change (1 : ℝ) • unit (PiHandle.roundCircle (tip b)) = ((sign b).val,0)
  have he : vec (PiHandle.roundCircle (tip b)) = ((sign b).val,0) :=
    Prod.ext (tip_x b) (tip_y b)
  rw [one_smul,unit,he,Prod.norm_def]
  simp [sign_abs,Real.norm_eq_abs]

theorem tip_fold (b : Bool) : fold (middle,PiHandle.roundCircle (tip b)) = foot b := by
  apply Subtype.ext
  apply Complex.ext
  · change scale 0 * x (PiHandle.roundCircle (tip b)) =
      if b then scale 0 else -scale 0
    rw [tip_x]
    cases b <;> simp [sign]
  · exact zero_mul _

def corner (a b : Bool) : Ball := (sign a,foot b)

theorem mark_tip (a b : Bool) : boundary (tip a,tip b) = corner a b := by
  change ((square (Dual.standard.q (tip a,1))).1,fold
    ((square (Dual.standard.q (tip a,1))).2, PiHandle.roundCircle (tip b))) = _
  rw [tip_square]
  exact Prod.ext rfl (tip_fold b)

theorem turn_corner (a b : Bool) : turn (corner a b) = corner b a := by
  rw [← mark_tip,turn_boundary]
  exact mark_tip b a

def line (b : Bool) : C(J,Ball) := ⟨fun u => (u,foot b),continuous_id.prodMk continuous_const⟩

def crossing (a : Bool) : C(J,Ball) :=
  ⟨fun v => turn (line a v),turn.continuous.comp (line a).continuous⟩

theorem crossing_end (a b : Bool) : crossing a (sign b) = corner a b := turn_corner b a

theorem line_union : branch = range (line false) ∪ range (line true) := by
  ext w
  rw [straight]
  constructor
  · rintro (h|h)
    · exact Or.inl ⟨w.1,Prod.ext rfl h.symm⟩
    · exact Or.inr ⟨w.1,Prod.ext rfl h.symm⟩
  · rintro (⟨u,rfl⟩|⟨u,rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem crossing_union : other = range (crossing false) ∪ range (crossing true) := by
  rw [other,line_union,image_union,← range_comp,← range_comp]
  rfl

theorem wall_line (b : Bool) (u : J) : line b u ∈ wall ↔ |u.val| = 1 := by
  have h : ‖(foot b).val‖ ≠ 1 := by
    rw [← tip_fold,ne_eq,edge]
    change |(0:ℝ)| ≠ 1
    norm_num
  exact or_iff_left h

end Pillow
