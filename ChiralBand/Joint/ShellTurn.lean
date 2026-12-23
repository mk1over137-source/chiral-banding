-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PinchIso

@[expose] public section

/-! Sheet rotation carries the first union of two affine charts to the second. -/
noncomputable section
namespace FreePlug.A2
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology
open Chiral Chiral.Calibration Chiral.Pinch DoubleCyl LensTower

def turn (h : H) : C(X,X) :=
  ⟨fun x => ⟨(x.val.1,root h * z x),x.prop.1,by
    change u x * v x = (root h * z x)^3 - 1
    rw [mul_pow,root_cube,one_mul]
    exact x.prop.2⟩,by unfold z; fun_prop⟩

theorem moves_panel (h r : H) (x : X) (hx : x ∈ panel r) :
    turn h x ∈ panel (h*r) := by
  rw [mem_panel] at hx ⊢
  exact hx.imp id (fun e => congrArg (root h * ·) e)

theorem cube (h : H) : h ^ 3 = 1 := by
  apply root_inj
  rw [pow_succ,sq,root_mul,root_mul,root_one,← sq,← pow_succ,root_cube]

theorem one_ne_sq {h : H} (ne : h ≠ 1) : 1 ≠ h^2 := by
  intro e
  apply ne
  have k := cube h
  rw [pow_succ,← e,one_mul] at k
  exact k

theorem all_roots {h : H} (ne : h ≠ 1) (r : H) : r = 1 ∨ r = h ∨ r = h^2 := by
  have van {k : H} (hk : k ≠ 1) : root k ^ 2 + root k + 1 = 0 := by
    have e := Q_factor 1 (root k)
    simp only [Q,root_one,one_mul,one_pow,root_cube,sub_self] at e
    exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr
      (by rw [← root_one]; exact root_inj.ne hk))
  by_cases e : r = 1
  · exact .inl e
  have k : (root r - root h) * (root r - root h ^ 2) = 0 := by
    linear_combination van e - root r * van ne + root_cube h
  right
  rcases mul_eq_zero.mp k with k|k
  · exact .inl (root_inj (sub_eq_zero.mp k))
  · apply Or.inr
    apply root_inj
    rw [sq,root_mul,← sq]
    exact sub_eq_zero.mp k

def firstPair (h : H) := panel 1 ∪ panel h
def nextPair (h : H) := panel h ∪ panel (h^2)

theorem meet {h : H} (ne : h ≠ 1) : firstPair h ∩ nextPair h = panel h := by
  ext x
  constructor
  · rintro ⟨a|a,b|b⟩
    · exact b
    · have e : x ∈ panel 1 ∩ panel (h^2) := ⟨a,b⟩
      rw [intersection (one_ne_sq ne)] at e
      exact (mem_panel h x).mpr (.inl e)
    · exact a
    · exact a
  · exact fun a => ⟨.inr a,.inl a⟩

theorem covers {h : H} (ne : h ≠ 1) : firstPair h ∪ nextPair h = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  have step (r : H) (e : x ∈ panel r) : x ∈ firstPair h ∪ nextPair h := by
    rcases all_roots ne r with rfl|rfl|rfl
    · exact .inl (.inl e)
    · exact .inl (.inr e)
    · exact .inr (.inr e)
  have e : x ∈ (panel (label 0) ∪ panel (label 1)) ∪ panel (label 2) := by
    rw [panels_cover]
    exact Set.mem_univ _
  rcases e with (e|e)|e <;> exact step _ e

def nextTurn (h : H) : C(↥(firstPair h),↥(nextPair h)) :=
  ⟨fun x => ⟨turn h x.val, x.prop.imp
    (fun e => by simpa only [mul_one] using moves_panel h 1 x.val e)
    (fun e => by simpa only [sq] using moves_panel h h x.val e)⟩,
      ((turn h).continuous.comp continuous_subtypeVal).subtype_mk _⟩

end FreePlug.A2
