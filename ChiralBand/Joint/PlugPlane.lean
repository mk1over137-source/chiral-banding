-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.FreePlugFrame

@[expose] public section

noncomputable section
namespace FreePlug
open Topology LensTower

def diag (h : H) (v : Frame) : Frame :=
  ⟨fun i => root h ^ i.val * v.val i,(frame_iff _).mpr (by
    simp only [norm_mul,norm_pow,root_unit,one_pow,one_mul]
    exact (frame_iff _).mp v.prop)⟩

def planeAction (h : H) : Plane → Plane := Quotient.lift (fun v => q (diag h v)) (by
  intro v w e
  obtain ⟨g,rfl⟩ := (qeq v w).mp (Quotient.sound e)
  apply (qeq _ _).mpr
  refine ⟨g,Subtype.ext ?_⟩
  funext i
  simp [phase,diag,mul_left_comm])

instance : MulAction H Plane where
  smul := planeAction
  one_smul x := by
    obtain ⟨v,rfl⟩ := quotient.surjective x
    apply congrArg q (show diag 1 v = v from ?_)
    apply Subtype.ext
    funext i
    simp [diag,root_one]
  mul_smul a b x := by
    obtain ⟨v,rfl⟩ := quotient.surjective x
    apply congrArg q (show diag (a*b) v = diag a (diag b v) from ?_)
    apply Subtype.ext
    funext i
    simp [diag,root_mul,mul_pow,mul_assoc]

instance : ContinuousConstSMul H Plane where
  continuous_const_smul h := by
    apply quotient.continuous_iff.mpr
    change Continuous (q ∘ diag h)
    refine quotient.continuous.comp (Continuous.subtype_mk (continuous_pi fun i => ?_) _)
    exact continuous_const.mul ((continuous_apply i).comp continuous_subtypeVal)

theorem support_pair (v : Frame) : ∃ i j, i ≠ j ∧ v.val i ≠ 0 ∧ v.val j ≠ 0 := by
  obtain ⟨b,s⟩ := (frame_iff _).mp v.prop
  rw [Fin.sum_univ_three] at s
  by_contra! bad
  by_cases a : v.val 0 = 0
  · by_cases c : v.val 1 = 0
    · simp [a,c] at s
      nlinarith [b 2,norm_nonneg (v.val 2)]
    have d := bad 1 2 (by decide) c
    simp [a,d] at s
    nlinarith [b 1,norm_nonneg (v.val 1)]
  have c := bad 0 1 (by decide) a
  have d := bad 0 2 (by decide) a
  simp [c,d] at s
  nlinarith [b 0,norm_nonneg (v.val 0)]

theorem power_distinct (a : H) (i j : Fin 3) (ne : i ≠ j)
    (e : root a ^ i.val = root a ^ j.val) : a = 1 := by
  have z : root a ≠ 0 := Units.ne_zero a.val.val
  have sq : root a ^ 2 = 1 → root a = 1 := fun t => by
    have p := root_cube a
    rwa [show (3:ℕ) = 2+1 from rfl,pow_succ,t,one_mul] at p
  apply root_inj
  rw [root_one]
  fin_cases i <;> fin_cases j <;> simp at ne e
  · exact e.symm
  · exact sq e.symm
  · exact e
  · exact (mul_left_cancel₀ z (by rw [mul_one,← pow_two]; exact e.symm))
  · exact sq (by simpa using e)
  · exact (mul_left_cancel₀ z (by rw [mul_one,← pow_two]; exact e))

theorem plane_free (a : H) (x : Plane) (e : a • x = x) : a = 1 := by
  obtain ⟨v,rfl⟩ := quotient.surjective x
  obtain ⟨g,h⟩ := (qeq (diag a v) v).mp e
  obtain ⟨i,j,n,u,w⟩ := support_pair v
  have aux (k : Fin 3) (hk : v.val k ≠ 0) : (g : ℂ) = root a ^ k.val :=
    mul_right_cancel₀ hk (congrFun (congrArg Subtype.val h) k)
  exact power_distinct a i j n ((aux i u).symm.trans (aux j w))

instance : IsCancelSMul H Plane where
  right_cancel' a b x e := by
    have h := plane_free (b⁻¹ * a) x (by rw [mul_smul,e,inv_smul_smul])
    exact (inv_mul_eq_one.mp h).symm

end FreePlug
