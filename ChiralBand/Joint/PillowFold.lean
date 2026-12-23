-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.DualTrace

@[expose] public section

/-!
# The annulus over the two-point disk

A transverse annulus has coordinates (r,z), with -1 ≤ r ≤ 1 and |z| = 1.
Its image at level r is the ellipse with semiaxes sqrt((1+r²)/2), |r|.
The middle circle folds to a segment. Simultaneous reversal of the signed
coordinate and conjugation of z are the only identifications.
-/
noncomputable section
namespace Pillow
open CapHomology (S1)
open CapHomology.RealHandle Topology
open scoped unitInterval ComplexConjugate

abbrev J := Set.Icc (-1 : ℝ) 1
abbrev PlaneDisk := Metric.closedBall (0 : ℂ) 1
abbrev Ball := J × PlaneDisk

def x (z : Circle) := (z : ℂ).re
def y (z : Circle) := (z : ℂ).im

@[simp] theorem x_inv (z : Circle) : x z⁻¹ = x z := by simp [x]
@[simp] theorem y_inv (z : Circle) : y z⁻¹ = -y z := by simp [y]
theorem eq_angle {z w : Circle} (hx : x z = x w) (hy : y z = y w) : z = w :=
  Circle.ext (Complex.ext hx hy)

theorem sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  ring

theorem circle (z : Circle) : x z ^ 2 + y z ^ 2 = 1 := by
  rw [x,y,← sq,Circle.norm_coe]
  norm_num

def angle (a b : ℝ) (h : a^2 + b^2 = 1) : Circle := by
  refine ⟨⟨a,b⟩,mem_sphere_zero_iff_norm.mpr ?_⟩
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [sq,one_pow]
  exact h

def scale (r : ℝ) := Real.sqrt ((1+r^2)/2)

theorem scale_sq (r : ℝ) : scale r ^ 2 = (1+r^2)/2 := Real.sq_sqrt (by positivity)
theorem scale_pos (r : ℝ) : 0 < scale r := Real.sqrt_pos.mpr (by positivity)
theorem scale_neg (r : ℝ) : scale (-r) = scale r := by simp [scale]

def raw (r : ℝ) (z : Circle) : ℂ := ⟨scale r * x z,r * y z⟩

theorem norm_raw (r : ℝ) (z : Circle) :
    ‖raw r z‖^2 = (1+r^2)/2 * x z^2 + r^2 * y z^2 := by
  rw [sq]
  change (scale r * x z)^2 + (r * y z)^2 = _
  rw [mul_pow,mul_pow,scale_sq]

theorem bound (r : J) : r.val ^ 2 ≤ 1 := by
  nlinarith [r.property.1,r.property.2]

theorem raw_mem (r : J) (z : Circle) : raw r.val z ∈ PlaneDisk := by
  apply mem_closedBall_zero_iff.mpr
  have hr := bound r
  have e := norm_raw r.val z
  nlinarith [circle z,mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg (x z)),
    mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg (y z))]

def fold : C(J × Circle,PlaneDisk) := by
  refine ⟨fun p => ⟨raw p.1.val p.2, raw_mem p.1 p.2⟩,?_⟩
  apply Continuous.subtype_mk
  change Continuous (fun p : J × Circle =>
    Complex.equivRealProdCLM.symm (scale p.1.val * x p.2,p.1.val * y p.2))
  unfold scale x y
  fun_prop

theorem raw_flip (r : ℝ) (z : Circle) : raw (-r) z⁻¹ = raw r z := by
  simp [raw,scale_neg]

theorem invariant (r : ℝ) (z : Circle) :
    2 * (raw r z).re^2 + (raw r z).im^2 = x z^2 + r^2 := by
  change 2 * (scale r * x z)^2 + (r * y z)^2 = _
  rw [mul_pow,mul_pow,scale_sq]
  linear_combination r^2 * circle z

theorem signed_radius {r t : ℝ} {z w : Circle} (h : raw r z = raw t w) : r^2 = t^2 := by
  have a := invariant r z
  rw [h,invariant] at a
  have b : r * y z = t * y w := congrArg Complex.im h
  have c : r^2 * y z^2 = t^2 * y w^2 := by rw [← mul_pow,← mul_pow,b]
  have d : r^2 - t^2 = y z^2 - y w^2 := by linarith [circle z,circle w]
  have e : (r^2-t^2) * (r^2 + y w^2) = 0 := by
    linear_combination r^2 * d + c
  rcases mul_eq_zero.mp e with e|e
  · exact sub_eq_zero.mp e
  · nlinarith [sq_nonneg r,sq_nonneg t,sq_nonneg (y z),sq_nonneg (y w)]

theorem raw_eq (r t : ℝ) (z w : Circle) :
    raw r z = raw t w ↔ (r = t ∧ z = w) ∨ (r = -t ∧ z = w⁻¹) := by
  constructor
  · intro h
    have ht := signed_radius h
    have hs : scale r = scale t := by simp only [scale,ht]
    have he : scale r * x z = scale t * x w := congrArg Complex.re h
    rw [hs] at he
    have hx := mul_left_cancel₀ (scale_pos t).ne' he
    have hi : r * y z = t * y w := congrArg Complex.im h
    by_cases h0 : t = 0
    · subst t
      have hr : r = 0 := by nlinarith
      have heq : y z ^ 2 = y w ^ 2 := by linarith [circle z,circle w,congrArg (· ^ 2) hx]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with h'|h'
      · exact Or.inl ⟨hr,eq_angle hx h'⟩
      · exact Or.inr ⟨by rw [hr,neg_zero],eq_angle (by rw [x_inv,hx]) (by rw [y_inv,h'])⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with h'|h'
    · subst r
      exact Or.inl ⟨rfl,eq_angle hx (mul_left_cancel₀ h0 hi)⟩
    · subst r
      have hy : y z = -y w := mul_left_cancel₀ h0 (by linarith)
      exact Or.inr ⟨rfl,eq_angle (by rw [x_inv,hx]) (by rw [y_inv,hy])⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · rfl
    · exact raw_flip _ _

/-- The least admissible squared radius gives the left endpoint for the
intermediate value argument, including the exceptional central segment. -/
theorem root (u v : ℝ) (h : u^2 + v^2 ≤ 1) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ 2*u^2 ≤ 1+t ∧
      t*(1+t) - 2*u^2*t - v^2*(1+t) = 0 := by
  let p (t : ℝ) := t*(1+t) - 2*u^2*t - v^2*(1+t)
  let a := max 0 (2*u^2-1)
  have ha : a ≤ 1 := max_le zero_le_one (by nlinarith [sq_nonneg v])
  have h0 : p a ≤ 0 := by
    unfold p a
    rcases le_total 0 (2*u^2-1) with h'|h'
    · rw [max_eq_right h']
      nlinarith [mul_nonneg (sq_nonneg u) (sq_nonneg v)]
    · rw [max_eq_left h']
      nlinarith
  have h1 : 0 ≤ p 1 := by unfold p; nlinarith
  have hc : Continuous p := by unfold p; fun_prop
  obtain ⟨t,⟨hat,ht⟩,hpt⟩ := intermediate_value_Icc ha hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc (p a) (p 1) from ⟨h0,h1⟩)
  exact ⟨t,(le_max_left _ _).trans hat,ht,by linarith [(le_max_right _ _).trans hat],hpt⟩

theorem fold_onto : Function.Surjective fold := by
  intro p
  obtain ⟨w,hw⟩ := p
  have hb := mem_closedBall_zero_iff.mp hw
  have hw' : w.re^2 + w.im^2 ≤ 1 := by rw [← sq]; nlinarith [norm_nonneg w]
  obtain ⟨t,ht,ht',hu,hp⟩ := root _ _ hw'
  let r := Real.sqrt t
  have hr : r^2 = t := Real.sq_sqrt ht
  have hr' : 0 ≤ r := Real.sqrt_nonneg _
  let R : J := ⟨r,by linarith,by nlinarith⟩
  have hq := (scale_pos r).ne'
  let a := w.re / scale r
  have ha : scale r * a = w.re := mul_div_cancel₀ _ hq
  have ea : (1+t)*a^2 = 2*w.re^2 := by
    rw [← ha,mul_pow,scale_sq,hr]
    ring
  by_cases h0 : r = 0
  · have ht0 : t = 0 := by nlinarith
    have hi : w.im = 0 := by rw [ht0] at hp; nlinarith
    have hsq : 0 ≤ 1 - a^2 := by rw [ht0] at hu ea; nlinarith
    let z := angle a (Real.sqrt (1-a^2)) (by rw [Real.sq_sqrt hsq]; ring)
    exact ⟨(R,z),Subtype.ext (Complex.ext ha
      (show r * Real.sqrt (1-a^2) = w.im by rw [h0,zero_mul,hi]))⟩
  · let b := w.im / r
    have hb' : r * b = w.im := mul_div_cancel₀ _ h0
    have eb : t*b^2 = w.im^2 := by rw [← hb',mul_pow,hr]
    have ht0 : t ≠ 0 := by nlinarith [sq_pos_of_ne_zero h0]
    have hc : a^2 + b^2 = 1 := by
      apply mul_left_cancel₀ (show t*(1+t) ≠ 0 from
        mul_ne_zero ht0 (by linarith))
      linear_combination t*ea + (1+t)*eb - hp
    exact ⟨(R,angle a b hc),Subtype.ext (Complex.ext ha hb')⟩

end Pillow
