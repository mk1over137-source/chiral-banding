-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PillowChart

@[expose] public section

/-!
# The exchanged arcs as graphs in the real plane

Coning the angular swap preserves the midplane of the two tangles.
At transverse real coordinate v each second arc has first coordinate
±max(c, sqrt(|v|/c)) for |v| ≤ c. This calculation uses the actual
ellipses, the sup-norm square chart and the chosen cone extension.
-/
noncomputable section
namespace Pillow
open CapHomology (S1)
open CapHomology.RealHandle Topology
open scoped unitInterval ComplexConjugate

namespace Graph

theorem c_sq : c^2 = 1/2 := by unfold c; rw [scale_sq]; norm_num

theorem foot_re (b : Bool) : (foot b).val.re = c*(sign b).val := by
  cases b <;> simp [foot,sign,c]

theorem foot_im (b : Bool) : (foot b).val.im = 0 := rfl

theorem rim_second (s : S1) :
    (square (Dual.standard.q (s,1))).2.val = (unit (PiHandle.roundCircle s)).2 := by
  have h := square_apply (s,1)
  change plain (square (Dual.standard.q (s,1))) = (1 : ℝ) • unit (PiHandle.roundCircle s) at h
  rw [one_smul] at h
  exact congrArg Prod.snd h

theorem normalized (z : Circle) : (unit z).2 * ‖vec z‖ = y z := by
  change (‖vec z‖⁻¹ * y z) * ‖vec z‖ = y z
  rw [mul_right_comm,inv_mul_cancel₀ (vec_norm z),one_mul]

theorem norm_vec (z : Circle) : ‖vec z‖ = max |x z| |y z| := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  rfl

theorem radius (r : I) (z : Circle) (he : r.val * scale (unit z).2 = c) :
    (r.val = |x z| ∧ c ≤ r.val) ∨ (r.val = c ∧ |x z| ≤ c) := by
  have h := congrArg (fun u : ℝ => u^2) he
  change (r.val * scale (unit z).2)^2 = c^2 at h
  rw [mul_pow,scale_sq,c_sq] at h
  have h' : r.val^2 * (‖vec z‖^2 + y z^2) = ‖vec z‖^2 := by
    rw [← normalized z,mul_pow]
    linear_combination 2 * ‖vec z‖^2 * h
  rw [norm_vec] at h'
  rcases le_total |y z| |x z| with hx|hy
  · rw [max_eq_left hx,sq_abs,circle,mul_one] at h'
    have e : r.val = |x z| := (sq_eq_sq₀ r.property.1 (abs_nonneg _)).mp
      (by rw [sq_abs,h'])
    have hi := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs,sq_abs] at hi
    exact Or.inl ⟨e,by nlinarith [c_sq,circle z,r.property.1,c_pos]⟩
  · rw [max_eq_right hy,sq_abs] at h'
    have hi := pow_le_pow_left₀ (abs_nonneg _) hy 2
    rw [sq_abs,sq_abs] at hi
    have hn : y z ^ 2 ≠ 0 := by nlinarith [circle z]
    have h2 : r.val^2 = 1/2 := mul_right_cancel₀ hn (by linarith)
    exact Or.inr ⟨(sq_eq_sq₀ r.property.1 c_pos.le).mp (h2.trans c_sq.symm),
      by nlinarith [c_pos,c_sq,circle z,sq_abs (x z),abs_nonneg (x z)]⟩

theorem outer (r : I) (d : ℝ) (z : Circle) (b : Bool)
    (he : r.val * (scale d * x z) = c * (sign b).val)
    (hi : r.val * (d * y z) = 0) :
    x z = (sign b).val ∧ y z = 0 ∧ r.val * scale d = c := by
  have hc := c_pos
  have hb := (abs_one _).mp (sign_abs b)
  have hn : c * (sign b).val ≠ 0 :=
    mul_ne_zero hc.ne' (by intro h; rw [h] at hb; norm_num at hb)
  have hr : r.val ≠ 0 := by intro h; rw [h,zero_mul] at he; exact hn he.symm
  have hy : y z = 0 := by
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left hr) with h|h
    · rw [h,show scale 0 = c from rfl,mul_left_comm] at he
      have ha := mul_left_cancel₀ hc.ne' he
      have he' : r.val ^ 2 * x z ^ 2 = 1 := by rw [← mul_pow,ha,hb]
      have hu : r.val ^ 2 ≤ 1 := by nlinarith [r.property.1,r.property.2]
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (x z)),circle z]
    · exact h
  have hx : x z ^ 2 = (sign b).val ^ 2 := by nlinarith [circle z]
  rw [← mul_assoc] at he
  have hq : r.val * scale d = c := by
    have hsq := congrArg (fun t : ℝ => t^2) he
    simp only [mul_pow,hx,hb,mul_one] at hsq
    rw [← mul_pow] at hsq
    exact (sq_eq_sq₀ (mul_nonneg r.property.1 (scale_pos _).le) hc.le).mp hsq
  rw [hq] at he
  exact ⟨mul_left_cancel₀ hc.ne' he,hy,hq⟩

theorem cone_re (p : wall) (r : I) :
    (cone (p,r)).2.val.re = r.val * p.val.2.val.re := by
  change (r.val • p.val.2.val).re = _
  rw [Complex.smul_re,smul_eq_mul]

theorem cone_im (p : wall) (r : I) :
    (cone (p,r)).2.val.im = r.val * p.val.2.val.im := by
  change (r.val • p.val.2.val).im = _
  rw [Complex.smul_im,smul_eq_mul]

theorem mark_re (s t : S1) :
    (mark (s,t)).val.2.val.re = scale (unit (PiHandle.roundCircle s)).2 *
      x (PiHandle.roundCircle t) := by
  rw [← rim_second]
  rfl

theorem mark_im (s t : S1) :
    (mark (s,t)).val.2.val.im = (unit (PiHandle.roundCircle s)).2 *
      y (PiHandle.roundCircle t) := by
  rw [← rim_second]
  rfl

theorem coordinates (b : Bool) (u : J) :
    ∃ (r : I) (z : Circle), r.val * scale (unit z).2 = c ∧
      (crossing b u).1.val = (sign b).val * r.val ∧
      (crossing b u).2.val.re = r.val * (c * x z) ∧ (crossing b u).2.val.im = 0 := by
  obtain ⟨⟨w,r⟩,h⟩ := cone_onto (line b u)
  obtain ⟨⟨s,t⟩,rfl⟩ := mark_onto w
  have he := congrArg (fun p : Ball => p.2.val.re) h
  have hi := congrArg (fun p : Ball => p.2.val.im) h
  change (cone (mark (s,t),r)).2.val.re = (foot b).val.re at he
  change (cone (mark (s,t),r)).2.val.im = (foot b).val.im at hi
  rw [cone_re,mark_re,foot_re] at he
  rw [cone_im,mark_im,foot_im] at hi
  obtain ⟨hx,hy,hs⟩ := outer r _ _ b he hi
  have ht : t = tip b := PiHandle.roundCircle.injective (eq_angle
    (hx.trans (tip_x b).symm) (hy.trans (tip_y b).symm))
  subst t
  have eq : crossing b u = cone (mark (tip b,s),r) := by
    change extend (line b u) = _
    rw [← h,extend_cone,rotate_mark]
    rfl
  refine ⟨r,PiHandle.roundCircle s,hs,?_⟩
  rw [eq,cone_re,cone_im,mark_re,mark_im,tip_unit]
  constructor
  · change r.val * (square (Dual.standard.q (tip b,1))).1.val = _
    rw [tip_square,mul_comm]
  · exact ⟨rfl,by simp⟩

def width (v : ℝ) := max c (Real.sqrt (|v| / c))

theorem width_graph (b : Bool) (u : J) :
    |(crossing b u).2.val.re| ≤ c ∧ (crossing b u).2.val.im = 0 ∧
      (crossing b u).1.val = (sign b).val * width (crossing b u).2.val.re := by
  obtain ⟨r,z,h,hx,he,hi⟩ := coordinates b u
  have habs : |(crossing b u).2.val.re| = r.val * (c * |x z|) := by
    rw [he,abs_mul,abs_mul,abs_of_nonneg r.property.1,abs_of_nonneg c_pos.le]
  have hx1 : |x z| ≤ 1 := (Complex.abs_re_le_norm _).trans (Circle.norm_coe z).le
  have hc := c_pos
  refine ⟨?_,hi,?_⟩
  · rw [habs]
    exact (mul_le_of_le_one_left (mul_nonneg hc.le (abs_nonneg _)) r.property.2).trans
      (mul_le_of_le_one_right hc.le hx1)
  · have heq : width (crossing b u).2.val.re = r.val := by
      rw [width,habs,mul_left_comm,mul_div_cancel_left₀ _ hc.ne']
      rcases radius r z h with ⟨hr,ht⟩|⟨hr,ht⟩
      · rw [← hr,Real.sqrt_mul_self r.property.1,max_eq_right ht]
      · rw [hr,max_eq_left]
        exact (Real.sqrt_le_iff).mpr ⟨hc.le,by nlinarith⟩
    rw [heq,hx]

theorem covers_axis (b : Bool) (v : ℝ) (hv : |v| ≤ c) :
    ∃ u : J, (crossing b u).2.val.re = v := by
  let f (u : J) := (crossing b u).2.val.re
  have hf : Continuous f := by unfold f; fun_prop
  have hi : IsPreconnected (Set.range f) := by
    have : PreconnectedSpace ↥J := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
    exact isPreconnected_range hf
  have h₁ : -c ∈ Set.range f := by
    refine ⟨sign false,?_⟩
    change (crossing b (sign false)).2.val.re = _
    rw [crossing_end]
    change (foot false).val.re = _
    rw [foot_re]
    exact mul_neg_one _
  have h₂ : c ∈ Set.range f := by
    refine ⟨sign true,?_⟩
    change (crossing b (sign true)).2.val.re = _
    rw [crossing_end]
    change (foot true).val.re = _
    rw [foot_re]
    exact mul_one _
  exact hi.ordConnected.out h₁ h₂ (abs_le.mp hv)

theorem graph (b : Bool) (p : Ball) :
    p ∈ Set.range (crossing b) ↔ |p.2.val.re| ≤ c ∧ p.2.val.im = 0 ∧
      p.1.val = (sign b).val * width p.2.val.re := by
  constructor
  · rintro ⟨u,rfl⟩
    exact width_graph b u
  · rintro ⟨hv,hi,he⟩
    obtain ⟨u,hu⟩ := covers_axis b _ hv
    obtain ⟨_,hi',he'⟩ := width_graph b u
    rw [hu] at he'
    exact ⟨u,Prod.ext (Subtype.ext (he'.trans he.symm))
      (Subtype.ext (Complex.ext hu (hi'.trans hi.symm)))⟩

end Graph
end Pillow
