-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PowerDegree
public import ChiralBand.Joint.VanDouble

@[expose] public section

/-! Use the same conjugated sextic coordinates for both powers. -/
noncomputable section
namespace FreePlug.Power
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology
open LensTower Chiral.Relative Chiral.Orient Detect
open scoped ComplexConjugate unitInterval

def a : C(S3,ℂ) := ⟨fun w => co w 0,by fun_prop⟩
def b : C(S3,ℂ) := ⟨fun w => conj (co w 1),by fun_prop⟩

theorem relation (w : S3) : ‖a w‖ ^ 6 + ‖b w‖ ^ 6 = 1 := by
  unfold a b
  simp only [ContinuousMap.coe_mk,Complex.norm_conj]
  exact sextic_co w

theorem a_norm (w : S3) (e : b w = 0) : ‖a w‖ = 1 := by
  have k := relation w
  rw [e,norm_zero,zero_pow (by decide),add_zero] at k
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 6 ≠ 0)).mp
    (k.trans (one_pow _).symm)

theorem b_norm (w : S3) (e : (a^3) w = 0) : ‖b w‖ = 1 := by
  have k := relation w
  have h : a w = 0 := by simpa using e
  rw [h,norm_zero,zero_pow (by decide),zero_add] at k
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 6 ≠ 0)).mp
    (k.trans (one_pow _).symm)

theorem nz (n : ℕ) (w : S3) (e : b w = 0) : (a^n) w ≠ 0 :=
  pow_ne_zero _ (norm_ne_zero_iff.mp ((a_norm w e).trans_ne one_ne_zero))

theorem nz' (n : ℕ) (w : S3) (e : (a^3) w = 0) : (b^n) w ≠ 0 :=
  pow_ne_zero _ (norm_ne_zero_iff.mp ((b_norm w e).trans_ne one_ne_zero))

def mirror := wrap false a b (fun w e => norm_ne_zero_iff.mp ((a_norm w e).trans_ne one_ne_zero))

theorem mirror_coord (w : S3) : (mirror w).val 0 = w.val 0 ∧ (mirror w).val 1 = conj (w.val 1) := by
  let v : LensTower.V := !₂[a w,b w]
  have hv : ‖v‖ = ‖co w‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [v,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,a,b]
  change (‖v‖⁻¹ • v) 0 = w.val 0 ∧ (‖v‖⁻¹ • v) 1 = _
  rw [hv,norm_co]
  have h : (factor w : ℂ) ≠ 0 := by exact_mod_cast (factor_pos w).ne'
  change (factor w)⁻¹ • a w = w.val 0 ∧ (factor w)⁻¹ • b w = conj (w.val 1)
  simp only [a,b,ContinuousMap.coe_mk,co_coord,Complex.real_smul,Complex.ofReal_inv,map_mul,
    Complex.conj_ofReal,inv_mul_cancel_left₀ h,and_self]

theorem mirror_twice (x : H3 S3) : pushThree mirror (pushThree mirror x) = x := by
  have k : mirror.comp mirror = ContinuousMap.id S3 := by
    apply ContinuousMap.ext
    intro w
    exact Subtype.ext (A2.veq ((mirror_coord _).1.trans (mirror_coord w).1)
      ((mirror_coord _).2.trans (by rw [(mirror_coord w).2,starRingEnd_self_apply]; rfl)))
  rw [push_comp,k]
  have e : TopCat.ofHom (ContinuousMap.id S3) = 𝟙 _ := rfl
  unfold pushThree inc
  rw [e,singular.map_id,homologyMap_id]
  rfl

end FreePlug.Power
