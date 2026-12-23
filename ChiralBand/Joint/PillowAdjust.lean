-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PillowChart

@[expose] public section

/-!
# Varying breakpoints in the product ball

The outer slope may be unbounded as the breakpoint tends to the end
of the interval. The whole outer displacement has norm at most 1 − g,
so the fibrewise change of coordinates is still jointly continuous.
-/
noncomputable section
namespace Pillow
open Topology Filter

namespace Adjust
open Stretch

def slope (a b : ℝ) : ℝ := 1 + (a-b)/(1-a)

def tailPart (a b t : ℝ) := (t - clamp a t) * slope a b

def shift (a b t : ℝ) := clamp a t * (b/a) + tailPart a b t

variable {a b : ℝ}

theorem slope_eq (he : a = 1 ↔ b = 1) :
    (1-a) * slope a b = 1-b := by
  by_cases h : a = 1
  · simp [h,he.mp h]
  · unfold slope
    field_simp [sub_ne_zero.mpr (Ne.symm h)]
    ring

theorem slope_pos (ha : a ≤ 1) (hb : b ≤ 1) (he : a = 1 ↔ b = 1) :
    0 < slope a b := by
  rcases ha.eq_or_lt with h | h
  · simp [slope,h]
  · have hh : b < 1 := lt_of_le_of_ne hb (he.not.mp h.ne)
    have h' := slope_eq he
    exact pos_of_mul_pos_right (h'.symm ▸ sub_pos.mpr hh) (sub_nonneg.mpr h.le)

theorem strict (ha : 0 < a ∧ a ≤ 1) (hb : 0 < b ∧ b ≤ 1) (he : a = 1 ↔ b = 1) :
    StrictMono (shift a b) := by
  intro x y h
  have h₁ := clamp_mono a h.le
  have h₂ : x - clamp a x ≤ y - clamp a y := rest_mono a h.le
  have h₃ := slope_pos ha.2 hb.2 he
  have h₄ := div_pos hb.1 ha.1
  unfold shift tailPart
  rcases h₁.eq_or_lt with e | e
  · rw [e]
    exact add_lt_add_right (mul_lt_mul_of_pos_right (by linarith) h₃) _
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_right e h₄)
      (mul_le_mul_of_nonneg_right h₂ h₃.le)

theorem one (ha : 0 < a ∧ a ≤ 1) (he : a = 1 ↔ b = 1) :
    shift a b 1 = 1 := by
  rw [shift,tailPart,clamp,min_eq_right ha.2,max_eq_right (by linarith [ha.1]),slope_eq he]
  rw [mul_comm a,div_mul_cancel₀ _ ha.1.ne']
  ring

theorem neg_one (ha : 0 < a ∧ a ≤ 1) (he : a = 1 ↔ b = 1) :
    shift a b (-1) = -1 := by
  rw [shift,tailPart,clamp,min_eq_left (by linarith [ha.1]),
      max_eq_left (by linarith [ha.2]),show -1 - -a = -(1-a) by ring,neg_mul (1-a),slope_eq he,neg_mul]
  rw [mul_comm a,div_mul_cancel₀ _ ha.1.ne']
  ring

theorem at_mark (ha : 0 < a) (b : ℝ) (s : Bool) :
    shift a b ((sign s).val * a) = (sign s).val * b := by
  cases s
  · simp [sign,shift,tailPart,clamp,min_eq_left (by linarith : -a ≤ a)]
    field_simp
  · simp [sign,shift,tailPart,clamp,max_eq_right (by linarith : -a ≤ a)]
    field_simp

theorem tail_bound (ha : 0 < a ∧ a ≤ 1) (hb : 0 < b ∧ b ≤ 1) (he : a = 1 ↔ b = 1)
    (t : J) : ‖tailPart a b t.val‖ ≤ 1-b := by
  have hu : |t.val - clamp a t.val| ≤ 1-a := by
    have h0 := t.property.1
    have h1 := t.property.2
    have h2 := ha.1
    have h3 := ha.2
    rw [abs_le]
    simp only [clamp,max_def,min_def]
    split_ifs <;> constructor <;> linarith
  rw [Real.norm_eq_abs,tailPart,abs_mul,abs_of_pos (slope_pos ha.2 hb.2 he),← slope_eq he]
  exact mul_le_mul_of_nonneg_right hu (slope_pos ha.2 hb.2 he).le

variable (f g : C(↥PlaneDisk,ℝ)) (hf : ∀ z, 0 < f z ∧ f z ≤ 1)
    (hg : ∀ z, 0 < g z ∧ g z ≤ 1) (he : ∀ z, f z = 1 ↔ g z = 1)

include hf hg he

theorem tail_cont : Continuous (fun p : Ball => tailPart (f p.2) (g p.2) p.1.val) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases h : f p.2 = 1
  · have hh := (he _).mp h
    have hz : tailPart (f p.2) (g p.2) p.1.val = 0 := by
      have ht := tail_bound (hf p.2) (hg p.2) (he p.2) p.1
      rw [hh,sub_self] at ht
      rw [hh]
      exact norm_eq_zero.mp (le_antisymm ht (norm_nonneg _))
    unfold ContinuousAt
    simp only [hz]
    apply squeeze_zero_norm (fun q : Ball => tail_bound (hf q.2) (hg q.2) (he q.2) q.1)
    have hc : Continuous (fun q : Ball => 1 - g q.2) := by fun_prop
    simpa [hh,ContinuousAt] using hc.continuousAt (x := p)
  · have h' : 1 - f p.2 ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    unfold tailPart clamp slope
    fun_prop (disch := exact h')

theorem shift_cont : Continuous (fun p : Ball => shift (f p.2) (g p.2) p.1.val) := by
  unfold shift
  apply Continuous.add _ (tail_cont f g hf hg he)
  unfold clamp
  fun_prop (disch := exact fun p => (hf p.2).1.ne')

def mapBall : C(Ball,Ball) where
  toFun p := (⟨shift (f p.2) (g p.2) p.1.val,
    Stretch.within (strict (hf _) (hg _) (he _)) (neg_one (hf _) (he _))
    (one (hf _) (he _)) p.1⟩,p.2)
  continuous_toFun := ((shift_cont f g hf hg he).subtype_mk _).prodMk continuous_snd

theorem bijective : Function.Bijective (mapBall f g hf hg he) := by
  constructor
  · rintro ⟨x,z⟩ ⟨y,w⟩ h
    have hw : z = w := congrArg Prod.snd h
    subst w
    have hxy : shift (f z) (g z) x.val = shift (f z) (g z) y.val :=
      congrArg (fun p : Ball => p.1.val) h
    exact Prod.ext (Subtype.ext ((strict (hf z) (hg z) (he z)).injective hxy)) rfl
  · rintro ⟨x,z⟩
    have hc : Continuous (shift (f z) (g z)) := by
      unfold shift tailPart clamp
      fun_prop
    obtain ⟨y,hy⟩ := Stretch.onto hc (neg_one (hf z) (he z))
      (one (hf z) (he z)) x.val x.property
    exact ⟨(y,z),Prod.ext (Subtype.ext hy) rfl⟩

end Adjust

open Adjust in
theorem adjust (f g : C(↥PlaneDisk,ℝ)) (hf : ∀ z, 0 < f z ∧ f z ≤ 1)
    (hg : ∀ z, 0 < g z ∧ g z ≤ 1) (he : ∀ z, f z = 1 ↔ g z = 1)
    (hb : ∀ z : PlaneDisk, ‖z.val‖ = 1 → f z = 1) :
    ∃ e : Ball ≃ₜ Ball, (∀ p : Ball, p ∈ wall → e p = p) ∧
        (∀ p : Ball, (e p).2 = p.2) ∧
        ∀ (p : Ball) (b : Bool), p.1.val = (sign b).val * f p.2 →
          (e p).1.val = (sign b).val * g p.2 := by
  let m := mapBall f g hf hg he
  let e := (Equiv.ofBijective m (bijective f g hf hg he)).toHomeomorphOfContinuousClosed
    m.continuous m.continuous.isClosedMap
  refine ⟨e,?_,fun _ => rfl,?_⟩
  · intro p h
    refine Prod.ext (Subtype.ext ?_) rfl
    change shift (f p.2) (g p.2) p.1.val = p.1.val
    rcases h with h | h
    · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h with h | h
      · rw [h,one (hf _) (he _)]
      · rw [h,neg_one (hf _) (he _)]
    · have eq := hb p.2 h
      rw [eq,(he _).mp eq]
      simp [shift,tailPart,Adjust.slope]
  · intro p b h
    change shift (f p.2) (g p.2) p.1.val = _
    rw [h,at_mark (hf _).1]

end Pillow
