-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PlaneChart

@[expose] public section

noncomputable section
namespace PlanePatch
open FreePlug Topology Metric LensTower
open scoped ComplexConjugate unitInterval

variable (i b : Bool)

theorem normalRep (x : ↥(region i b)) :
    ∃ v : Frame, q v = x.val ∧ v.val (lead i) = ↑‖v.val (lead i)‖ := by
  obtain ⟨u,hu⟩ := FreePlug.quotient.surjective x.val
  have hp := positive i b x
  rw [← hu] at hp
  let z := u.val (lead i)
  change 0 < ‖z‖ at hp
  have nz : ‖conj z / (‖z‖ : ℂ)‖ = 1 := by
    rw [norm_div,RCLike.norm_conj,Complex.norm_real,Real.norm_of_nonneg hp.le,div_self hp.ne']
  let a : Circle := ⟨conj z / (‖z‖ : ℂ),mem_sphere_zero_iff_norm.mpr nz⟩
  refine ⟨phase a u,((qeq _ _).mpr ⟨a,rfl⟩).trans hu,?_⟩
  change (a : ℂ) * z = ↑‖(a : ℂ) * z‖
  rw [norm_mul,a.norm_coe,one_mul]
  change conj z / ↑‖z‖ * z = _
  rw [div_mul_eq_mul_div,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow,pow_two,mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')]

theorem onto (x : ↥(region i b)) : ∃ w, forward i b w = x := by
  obtain ⟨v,hv,h⟩ := normalRep i b x
  have h1 := x.prop.1
  rw [← hv,mag_sq] at h1
  have hs := length v i
  have hb := ((frame_iff _).mp v.prop).1 (lead i)
  let w : ↥(Bag b) := ⟨(v.val 0,v.val (lead (!i))),by
    refine ⟨?_,((frame_iff _).mp v.prop).1 0,?_,?_⟩
    · dsimp; nlinarith [norm_nonneg (v.val (lead i))]
    · dsimp; linarith
    · intro he
      have h2 := x.prop.2 he
      rw [← hv,mag_sq,Bool.not_not] at h2
      dsimp; linarith⟩
  have e : lift i w.val (lead i) = v.val (lead i) := by
    rw [lift_lead]
    have he : 5 - ‖w.val.1‖ ^ 2 - ‖w.val.2‖ ^ 2 = ‖v.val (lead i)‖ ^ 2 := by
      dsimp [w]; linarith
    rw [he,Real.sqrt_sq (norm_nonneg _)]
    exact h.symm
  have he : point i b w = v := by
    apply Subtype.ext
    have a : lift i w.val 0 = v.val 0 := lift_zero _ _
    have c : lift i w.val (lead (!i)) = v.val (lead (!i)) := lift_rest _ _
    funext j
    change lift i w.val j = _
    have hj : j = 0 ∨ j = lead i ∨ j = lead (!i) := by cases i <;> fin_cases j <;> decide
    rcases hj with rfl | rfl | rfl
    · exact a
    · exact e
    · exact c
  exact ⟨w,Subtype.ext ((congrArg q he).trans hv)⟩

theorem read_mem (x : ↥(region i b)) : readOff i b x ∈ Bag b := by
  obtain ⟨w,rfl⟩ := onto i b x
  rw [read_forward]
  exact w.prop

def chart : ↥(Bag b) ≃ₜ ↥(region i b) where
  toFun := forward i b
  invFun x := ⟨readOff i b x,read_mem i b x⟩
  left_inv w := Subtype.ext (read_forward i b w)
  right_inv x := by
    obtain ⟨w,rfl⟩ := onto i b x
    exact congrArg (forward i b) (Subtype.ext (read_forward i b w))
  continuous_toFun := (forward i b).continuous
  continuous_invFun := (read_cont i b).subtype_mk _

end PlanePatch
