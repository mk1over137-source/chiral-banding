-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.CapCore

@[expose] public section

/-! Transitivity of complex unitary changes of coordinates on the lens space.
The coordinate formulas commute with the given simultaneous root action. -/

noncomputable section
namespace Puncture
open LensTower Metric DiskCaps
open scoped ComplexConjugate

theorem sphere_iff (u : V) : u ∈ sphere (0 : V) 1 ↔
    ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, one_pow]

theorem normEq (z w : ℂ) (h : ‖z‖ ^ 2 + ‖w‖ ^ 2 = 1) :
    z * conj z + w * conj w = 1 := by
  rw [Complex.mul_conj,Complex.mul_conj,← Complex.ofReal_add,
    Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,h,Complex.ofReal_one]

theorem sumSq (z w a b : ℂ) (h : ‖z‖ ^ 2 + ‖w‖ ^ 2 = 1)
    (k : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    ‖w*a - z*b‖ ^ 2 + ‖conj z*a + conj w*b‖ ^ 2 = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj, ← Complex.mul_conj, Complex.ofReal_one]
  simp only [map_sub, map_add, map_mul, starRingEnd_self_apply]
  calc
    _ = (z * conj z + w * conj w) * (a * conj a + b * conj b) := by ring
    _ = 1 := by rw [normEq _ _ h,normEq _ _ k,one_mul]

variable (z w : ℂ) (h : ‖z‖ ^ 2 + ‖w‖ ^ 2 = 1)

def rot (x : S3) : S3 :=
  ⟨!₂[w*x.val 0 - z*x.val 1,conj z*x.val 0 + conj w*x.val 1],
    (sphere_iff _).mpr (sumSq z w _ _ h ((sphere_iff x.val).mp x.prop))⟩

theorem rot_cont : Continuous (rot z w h) := by
  apply Continuous.subtype_mk
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
  apply continuous_pi
  intro i
  have c (j : Fin 2) : Continuous (fun x : S3 => x.val j) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℂ) j).comp continuous_subtypeVal
  fin_cases i
  · exact (continuous_const.mul (c 0)).sub (continuous_const.mul (c 1))
  · exact (continuous_const.mul (c 0)).add (continuous_const.mul (c 1))

lemma rot_smul (g : G) (x : S3) : rot z w h (g • x) = g • rot z w h x := by
  apply Subtype.ext
  ext i
  fin_cases i
  · change w*((g.val : ℂ)*x.val 0) - z*((g.val : ℂ)*x.val 1) =
      (g.val : ℂ)*(w*x.val 0-z*x.val 1)
    ring
  · change conj z*((g.val : ℂ)*x.val 0) + conj w*((g.val : ℂ)*x.val 1) =
      (g.val : ℂ)*(conj z*x.val 0+conj w*x.val 1)
    ring

include h in
theorem rev_norm : ‖-z‖ ^ 2 + ‖conj w‖ ^ 2 = 1 := by
  rw [norm_neg,Complex.norm_conj,h]

lemma rot_inv (x : S3) : rot (-z) (conj w) (rev_norm z w h) (rot z w h x) = x := by
  apply Subtype.ext
  ext i
  fin_cases i
  · change conj w * (w*x.val 0 - z*x.val 1) - (-z)*(conj z*x.val 0 + conj w*x.val 1) =
      x.val 0
    linear_combination x.val 0 * normEq z w h
  · change conj (-z) * (w*x.val 0 - z*x.val 1) + conj (conj w) * (conj z*x.val 0 +
      conj w*x.val 1) = x.val 1
    rw [map_neg,starRingEnd_self_apply]
    linear_combination x.val 1 * normEq z w h

def onLens : L9 → L9 :=
  Quotient.lift (fun x => q9 (rot z w h x)) (by
    intro x y he
    obtain ⟨g,rfl⟩ := (show ∃ g : G, g • y = x from he)
    rw [rot_smul]
    exact covering9.map_smul g)

theorem onLens_cont : Continuous (onLens z w h) :=
  covering9.toIsQuotientMap.continuous_iff.mpr
    (covering9.toIsQuotientMap.continuous.comp (rot_cont _ _ _))

theorem onLens_inv (p : L9) : onLens (-z) (conj w) (rev_norm z w h) (onLens z w h p) = p := by
  obtain ⟨x,rfl⟩ := covering9.toIsQuotientMap.surjective p
  exact congrArg q9 (rot_inv z w h x)

def move : L9 ≃ₜ L9 where
  toFun := onLens z w h
  invFun := onLens (-z) (conj w) (rev_norm z w h)
  left_inv := onLens_inv _ _ _
  right_inv := by
    intro p
    simpa only [neg_neg,starRingEnd_self_apply] using
      (onLens_inv (-z) (conj w) (rev_norm z w h) p)
  continuous_toFun := onLens_cont _ _ _
  continuous_invFun := onLens_cont _ _ _

theorem rot_self (x : S3) :
    rot (x.val 0) (x.val 1) ((sphere_iff _).mp x.prop) x = north 0 := by
  have hn : ‖northV 0‖ = 1 := by
    rw [← mem_sphere_zero_iff_norm,sphere_iff]
    change ‖(0 : ℂ)‖ ^ 2 + ‖(1 : ℂ)‖ ^ 2 = 1
    norm_num
  apply Subtype.ext
  ext i
  rw [north,unit_apply,hn,Complex.ofReal_one,inv_one,one_mul]
  fin_cases i
  · change x.val 1 * x.val 0 - x.val 0 * x.val 1 = 0
    ring
  · change conj (x.val 0) * x.val 0 + conj (x.val 1) * x.val 1 = 1
    rw [mul_comm,mul_comm (conj (x.val 1))]
    exact normEq _ _ ((sphere_iff _).mp x.prop)

theorem moves (p : L9) : ∃ e : L9 ≃ₜ L9, e p = q9 (north 0) := by
  obtain ⟨x,rfl⟩ := covering9.toIsQuotientMap.surjective p
  exact ⟨move (x.val 0) (x.val 1) ((sphere_iff _).mp x.prop),congrArg q9 (rot_self x)⟩

theorem transitive (p q : L9) : ∃ e : L9 ≃ₜ L9, e p = q := by
  obtain ⟨i,hi⟩ := moves p
  obtain ⟨j,hj⟩ := moves q
  exact ⟨i.trans j.symm,by rw [Homeomorph.trans_apply,hi,← hj,j.symm_apply_apply]⟩

end Puncture
