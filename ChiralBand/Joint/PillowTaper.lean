-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PillowAdjust
public import ChiralBand.Joint.PillowGraph

@[expose] public section

/-!
# Adjusting the exchanged tangles

Use the radius as a common lower bound for the two widths, interpolated
from zero at radius c to one on the boundary. This leaves both formulas
unchanged on the real segment containing the arcs.
-/
noncomputable section
namespace Pillow
open BandCharts

namespace Taper
open Stretch

def v (z : PlaneDisk) := clamp c z.val.re
def t (z : PlaneDisk) := (‖z.val‖-c)/(1-c)
def target (R : Chiral.SmoothData) (u : ℝ) :=
  1/(1+2*R.a*bulge (trans R.a c u))

theorem t_le (z : PlaneDisk) : t z ≤ 1 := by
  rw [t,div_le_one (sub_pos.mpr c_lt)]
  have h : dist z.val 0 ≤ 1 := z.property
  rw [dist_zero_right] at h
  linarith

theorem v_le (z : PlaneDisk) : |v z| ≤ c := by
  rw [abs_le]
  exact ⟨le_max_left _ _,max_le (by linarith [c_pos]) (min_le_right _ _)⟩

theorem on_segment (z : PlaneDisk) (h : |z.val.re| ≤ c) (hi : z.val.im = 0) :
    t z ≤ 0 ∧ v z = z.val.re := by
  have hh : (↑z.val.re : ℂ) = z.val := Complex.ext rfl hi.symm
  have he : ‖z.val‖ = |z.val.re| := by
    exact (congrArg norm hh.symm).trans ((Complex.norm_real _).trans (Real.norm_eq_abs _))
  rw [t,he,v,clamp,min_eq_left (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]
  exact ⟨div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr c_lt.le),rfl⟩

theorem width_bounds {u : ℝ} (hu : |u| ≤ c) : 0 < Graph.width u ∧ Graph.width u ≤ 1 :=
  ⟨lt_of_lt_of_le c_pos (le_max_left _ _),max_le c_lt.le
    ((Real.sqrt_le_iff).mpr ⟨by norm_num,by simpa using (div_le_one c_pos).mpr hu⟩)⟩

theorem width_one {u : ℝ} (_hu : |u| ≤ c) : Graph.width u = 1 ↔ |u| = c := by
  constructor
  · intro h
    have hs : Real.sqrt (|u|/c) = 1 := by
      have ht : Real.sqrt (|u|/c) ≤ 1 := (le_max_right _ _).trans h.le
      exact le_antisymm ht ((le_max_iff.mp h.ge).resolve_left (not_le.mpr c_lt))
    have hh := Real.sq_sqrt (div_nonneg (abs_nonneg u) c_pos.le)
    rw [hs,one_pow] at hh
    exact (div_eq_one_iff_eq c_pos.ne').mp hh.symm
  · intro h
    unfold Graph.width
    rw [h,div_self c_pos.ne',Real.sqrt_one,max_eq_right c_lt.le]

variable (R : Chiral.SmoothData)

theorem denominator (u : ℝ) : 1 ≤ 1+2*R.a*bulge (trans R.a c u) := by
  have := R.ha
  have := bulge_nn (trans R.a c u)
  exact le_add_of_nonneg_right (by positivity)

theorem target_bounds (u : ℝ) : 0 < target R u ∧ target R u ≤ 1 := by
  have h := denominator R u
  have hp : 0 < 1+2*R.a*bulge (trans R.a c u) := by linarith
  exact ⟨div_pos one_pos hp,(div_le_one hp).mpr h⟩

theorem target_one (u : ℝ) : target R u = 1 ↔ |u| = c := by
  have hh : 1+2*R.a*bulge (trans R.a c u) ≠ 0 := by linarith [denominator R u]
  rw [target,div_eq_one_iff_eq hh,eq_comm,add_eq_left,mul_eq_zero_iff_left
    (mul_ne_zero (by norm_num) R.ha.ne'),bulge_zero,abs_eq c_pos.le]
  have h := (trans_mono R.ha c_pos c_lt).injective
  change (trans R.a c u = 0 ∨ trans R.a c u = 1) ↔ _
  rw [← trans_lo (a := R.a) c_pos,← trans_hi (a := R.a) c_pos,h.eq_iff,h.eq_iff,or_comm]

def f : C(↥PlaneDisk,ℝ) := ⟨fun z => max (t z) (Graph.width (v z)),by
  unfold t Graph.width v clamp
  fun_prop⟩

def g : C(↥PlaneDisk,ℝ) := ⟨fun z => max (t z) (target R (v z)),by
  have hc := bulge_smooth.continuous
  have ht := trans_cont R.a c
  have hd : ∀ z : PlaneDisk, 1+2*R.a*bulge (trans R.a c (v z)) ≠ 0 :=
    fun z => by linarith [denominator R (v z)]
  unfold t target v clamp
  fun_prop (disch := exact hd)⟩

theorem f_bounds (z : PlaneDisk) : 0 < f z ∧ f z ≤ 1 :=
  ⟨lt_of_lt_of_le (width_bounds (v_le z)).1 (le_max_right _ _),
   max_le (t_le z) (width_bounds (v_le z)).2⟩

theorem g_bounds (z : PlaneDisk) : 0 < g R z ∧ g R z ≤ 1 :=
  ⟨lt_of_lt_of_le (target_bounds R _).1 (le_max_right _ _),
   max_le (t_le z) (target_bounds R _).2⟩

theorem coincide (z : PlaneDisk) : f z = 1 ↔ g R z = 1 := by
  have h : ∀ a b : ℝ, a ≤ 1 → b ≤ 1 → (max a b = 1 ↔ a = 1 ∨ b = 1) := by
    intro a b ha hb
    rcases le_total a b with hab|hab
    · rw [max_eq_right hab]
      constructor
      · exact Or.inr
      · rintro (h|h) <;> linarith
    · rw [max_eq_left hab]
      constructor
      · exact Or.inl
      · rintro (h|h) <;> linarith
  change max (t z) (Graph.width (v z)) = 1 ↔ max (t z) (target R (v z)) = 1
  rw [h _ _ (t_le z) (width_bounds (v_le z)).2,h _ _ (t_le z) (target_bounds R _).2,
      width_one (v_le z),target_one R]

theorem edge (z : PlaneDisk) (hz : ‖z.val‖ = 1) : f z = 1 := by
  change max (t z) (Graph.width (v z)) = 1
  rw [t,hz,div_self (sub_pos.mpr c_lt).ne',max_eq_left (width_bounds (v_le z)).2]

end Taper

open Taper in
theorem realign (R : Chiral.SmoothData) :
    ∃ e : Ball ≃ₜ Ball, (∀ p : Ball, p ∈ wall → e p = p) ∧
      (∀ p : Ball, (e p).2 = p.2) ∧
      ∀ (p : Ball) (b : Bool), |p.2.val.re| ≤ c → p.2.val.im = 0 →
        (p.1.val = (sign b).val * Graph.width p.2.val.re ↔
        (e p).1.val = (sign b).val * (1/(1+2*R.a*bulge (Stretch.trans R.a c p.2.val.re)))) := by
  obtain ⟨e,hw,hz,hm⟩ := adjust f (g R) f_bounds (g_bounds R) (coincide R) Taper.edge
  refine ⟨e,hw,hz,?_⟩
  intro p b hv hi
  obtain ⟨ht,he⟩ := on_segment p.2 hv hi
  have hf : f p.2 = Graph.width p.2.val.re := by
    change max (t p.2) (Graph.width (v p.2)) = _
    rw [he,max_eq_right (ht.trans (width_bounds hv).1.le)]
  have hg : g R p.2 = target R p.2.val.re := by
    change max (t p.2) (target R (v p.2)) = _
    rw [he,max_eq_right (ht.trans (target_bounds R _).1.le)]
  change _ ↔ (e p).1.val = (sign b).val * target R p.2.val.re
  rw [← hf,← hg]
  refine ⟨hm p b,?_⟩
  intro h
  have hmem : (sign b).val * f p.2 ∈ J := by
    apply abs_le.mp
    rw [abs_mul,sign_abs,one_mul,abs_of_pos (f_bounds _).1]
    exact (f_bounds _).2
  let q : Ball := (⟨_,hmem⟩,p.2)
  have eq : p = q := e.injective (Prod.ext (Subtype.ext (h.trans (hm q b rfl).symm))
    ((hz p).trans (hz q).symm))
  exact congrArg (fun t : Ball => t.1.val) eq

end Pillow
