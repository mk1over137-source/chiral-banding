-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.RealHandleBase

@[expose] public section

/-!
# Radial coordinates of the dual trace

The two half-intervals meet at their radius-one ends. The square
involution exchanges the collapsed axes and reverses the upper half
of the right edge.
-/
noncomputable section
namespace Dual
open unitInterval

def lo (r : I) : I :=
  ⟨r.val / 2, ⟨by linarith [r.property.1], by linarith [r.property.2]⟩⟩

def hi (u : I) : I := σ (lo u)

theorem continuous_lo : Continuous lo := by unfold lo; fun_prop
theorem continuous_hi : Continuous hi := continuous_symm.comp continuous_lo

theorem lo_inj : Function.Injective lo := by
  intro r s h
  have e : r.val / 2 = s.val / 2 := congrArg Subtype.val h
  exact Subtype.ext (by linarith)

theorem hi_inj : Function.Injective hi := symm_bijective.1.comp lo_inj

theorem lo_hi (r u : I) : lo r = hi u ↔ r = 1 ∧ u = 1 := by
  constructor
  · intro h
    have e : r.val / 2 = 1 - u.val / 2 := congrArg Subtype.val h
    have hr : r.val = 1 := by linarith [r.property.2,u.property.2]
    have hu : u.val = 1 := by linarith
    exact ⟨Subtype.ext hr,Subtype.ext hu⟩
  · rintro ⟨rfl,rfl⟩
    exact Subtype.ext (show (1 : ℝ) / 2 = 1 - 1 / 2 by norm_num)

theorem lo_zero : lo 0 = 0 := Subtype.ext (show (0 : ℝ) / 2 = 0 by norm_num)

theorem hi_ne (u : I) : hi u ≠ 0 := by
  intro h
  have e : 1 - u.val / 2 = 0 := congrArg Subtype.val h
  linarith [u.property.2]

theorem splitRad (b : I) : (∃ r, b = lo r) ∨ (∃ u, b = hi u) := by
  rcases le_total (2*b.val) 1 with h | h
  · left
    refine ⟨⟨2*b.val, ⟨by linarith [b.property.1], h⟩⟩, Subtype.ext ?_⟩
    change b.val = 2 * b.val / 2
    ring
  · right
    refine ⟨⟨2*(1-b.val), ⟨by linarith [b.property.2], by linarith⟩⟩, Subtype.ext ?_⟩
    change b.val = 1 - 2 * (1 - b.val) / 2
    ring

/-- Minima and maxima give a continuous expression across the two seams. -/
def turn (a b : ℝ) : ℝ × ℝ :=
  (max b (min a (2*b)), min a (max (a/2) (3*a/2-b)))

private theorem upper {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) :
    turn a b = (b,a/2) := by
  unfold turn
  rw [max_eq_left ((min_le_left _ _).trans h), max_eq_left (by linarith : 3*a/2-b ≤ a/2),
    min_eq_right (by linarith : a/2 ≤ a)]

private theorem lower {a b : ℝ} (hb : 0 ≤ b) (h : b ≤ a/2) :
    turn a b = (2*b,a) := by
  unfold turn
  rw [min_eq_right (by linarith : 2*b ≤ a), max_eq_right (by linarith : b ≤ 2*b),
    min_eq_left (le_max_of_le_right (by linarith : a ≤ 3*a/2-b))]

private theorem middle {a b : ℝ} (h : a/2 ≤ b) (k : b ≤ a) :
    turn a b = (a,3*a/2-b) := by
  unfold turn
  rw [min_eq_left (by linarith : a ≤ 2*b), max_eq_right k,
    max_eq_right (by linarith : a/2 ≤ 3*a/2-b), min_eq_right (by linarith : 3*a/2-b ≤ a)]

private theorem twice (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    turn (turn a b).1 (turn a b).2 = (a,b) := by
  rcases le_total a b with h|h
  · rw [upper ha h]
    change turn b (a/2) = (a,b)
    rw [lower (by linarith) (by linarith), mul_div_cancel₀ _ (by norm_num)]
  rcases le_total b (a/2) with k|k
  · rw [lower hb k]
    change turn (2*b) a = (a,b)
    rw [upper (by linarith) (by linarith), mul_div_cancel_left₀ _ (by norm_num)]
  · rw [middle k h]
    change turn a (3*a/2-b) = (a,b)
    rw [middle (by linarith) (by linarith), sub_sub_cancel]

def switch (z : I × I) : I × I :=
  (⟨(turn z.1.val z.2.val).1,
      le_max_of_le_left z.2.property.1, max_le z.2.property.2
        ((min_le_left _ _).trans z.1.property.2)⟩,
   ⟨(turn z.1.val z.2.val).2,
      le_min z.1.property.1 (le_max_of_le_left (div_nonneg z.1.property.1 (by norm_num))),
      (min_le_left _ _).trans z.1.property.2⟩)

theorem continuous_switch : Continuous switch := by
  unfold switch turn
  fun_prop

theorem switch_twice (z : I × I) : switch (switch z) = z := by
  have h := twice z.1.val z.2.val z.1.property.1 z.2.property.1
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

/-- Exchange the two collapsed radii and reverse the collar parameter. -/
def rev : I × I ≃ₜ I × I where
  toFun := switch
  invFun := switch
  left_inv := switch_twice
  right_inv := switch_twice
  continuous_toFun := continuous_switch
  continuous_invFun := continuous_switch

theorem rev_rev (z : I × I) : rev (rev z) = z := switch_twice z

theorem rev_fst (a b : I) : (rev (a,b)).1 = 0 ↔ b = 0 := by
  rw [← Set.Icc.coe_eq_zero, ← Set.Icc.coe_eq_zero (x := b)]
  change max b.val (min a.val (2*b.val)) = 0 ↔ b.val = 0
  constructor
  · intro e
    exact le_antisymm ((le_max_left _ _).trans_eq e) b.property.1
  · intro e
    rw [e, mul_zero, max_eq_left (min_le_right _ _)]

theorem rev_snd (a b : I) : (rev (a,b)).2 = 0 ↔ a = 0 := by
  have h := (rev_fst (rev (a,b)).1 (rev (a,b)).2).symm
  change (rev (a,b)).2 = 0 ↔ (rev (rev (a,b))).1 = 0 at h
  rw [rev_rev] at h
  exact h

theorem rev_side (u : I) : rev (1,hi u) = (1,hi (σ u)) := by
  have h : turn 1 (hi u).val = (1,(hi (σ u)).val) := by
    change turn 1 (1-u.val/2) = (1,1-(1-u.val)/2)
    rw [middle (by linarith [u.property.2]) (by linarith [u.property.1])]
    congr 1
    ring
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

end Dual
