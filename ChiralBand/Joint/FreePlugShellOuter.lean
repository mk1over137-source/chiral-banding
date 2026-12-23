-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.FreePlugShellCoords

@[expose] public section

/-! The outer face z³ = uv is precisely L(3,1). In sextic coordinates
(a,b) the invariants are a³, conj(b)³, a·conj(b). A ninth root on the
source becomes its cube on the shell. -/
noncomputable section
namespace FreePlug
open Topology Metric LensTower
open scoped ComplexConjugate
open scoped unitInterval

theorem cube_ratio (a c : ℂ) (e : a^3 = c^3) : ∃ h : H, a = root h * c := by
  by_cases h : c = 0
  · subst c
    simp at e
    exact ⟨1, by simp [e]⟩
  obtain ⟨k,hk⟩ := cube_lift (a/c) (by rw [div_pow,e,div_self (by positivity)])
  exact ⟨k,by rw [hk,div_mul_cancel₀ _ h]⟩

theorem cube_orbit (a b c d : ℂ)
    (e : a^3 = c^3) (f : (conj b)^3 = (conj d)^3) (g : a * conj b = c * conj d) :
    ∃ h : H, a = root h * c ∧ b = root h * d := by
  obtain ⟨h,rfl⟩ := cube_ratio a c e
  by_cases u : c = 0
  · rw [← map_pow,← map_pow] at f
    obtain ⟨k,hk⟩ := cube_ratio b d ((starRingEnd ℂ).injective f)
    exact ⟨k, by simp [u],hk⟩
  refine ⟨h,rfl,?_⟩
  rw [mul_comm (root h),mul_assoc] at g
  have hc := mul_left_cancel₀ u g
  apply (starRingEnd ℂ).injective
  rw [map_mul, ← hc, ← mul_assoc,root_conj,← pow_succ,root_cube,one_mul]

theorem cube_lift_pair (u v z : ℂ) (hz : z^3 = u*v) :
    ∃ a b : ℂ, a^3 = u ∧ (conj b)^3 = v ∧ a*conj b = z := by
  obtain ⟨a,rfl⟩ := IsAlgClosed.exists_pow_nat_eq u (by decide : 0 < 3)
  by_cases e : a = 0
  · subst a
    simp at hz
    obtain ⟨b,rfl⟩ := IsAlgClosed.exists_pow_nat_eq v (by decide : 0 < 3)
    exact ⟨0,conj b, rfl,by simp,by simp [hz]⟩
  refine ⟨a,conj (z / a), rfl, ?_,?_⟩
  · rw [starRingEnd_self_apply,div_pow,hz,mul_div_cancel_left₀ _ (by positivity)]
  · rw [starRingEnd_self_apply,mul_div_cancel₀ _ e]

def cubicPair (x : S3) : S3 :=
  ⟨!₂[(co x 0)^3,(conj (co x 1))^3], (Puncture.sphere_iff _).mpr (by
    change ‖(co x 0)^3‖^2 + ‖(conj (co x 1))^3‖^2 = 1
    rw [norm_pow,norm_pow,Complex.norm_conj,← pow_mul,← pow_mul]
    exact sextic_co x)⟩

theorem cubicPair_cont : Continuous cubicPair := by
  apply Continuous.subtype_mk
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun x : S3 => co x 0 ^ 3)
    fun_prop
  · change Continuous (fun x : S3 => (conj (co x 1)) ^ 3)
    fun_prop

def rawOuter (x : S3) : Shell :=
  ⟨(cubicPair x,1,co x 0 * conj (co x 1)),by simp [rhs,mul_pow]; rfl⟩

theorem rawOuter_cont : Continuous rawOuter :=
  Continuous.subtype_mk (cubicPair_cont.prodMk (continuous_const.prodMk (by
    change Continuous (fun x : S3 => co x 0 * conj (co x 1))
    fun_prop))) _

theorem rawOuter_equiv (g : G) (h : H) (e : root h = (g.val : ℂ)^3) (x : S3) :
    h • rawOuter x = rawOuter (g • x) := by
  apply Subtype.ext
  refine Prod.ext (s3_eq ?_ ?_) (Prod.ext rfl ?_)
  · change root h * (co x 0)^3 = (co (g • x) 0)^3
    rw [e,co_smul_coord,mul_pow]
  · change root h ^ 2 * (conj (co x 1))^3 = (conj (co (g • x) 1))^3
    rw [← root_conj,e,map_pow,co_smul_coord,map_mul,mul_pow]
  · change co x 0 * conj (co x 1) = co (g • x) 0 * conj (co (g • x) 1)
    rw [co_smul_coord,co_smul_coord,map_mul,mul_mul_mul_comm,
      Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.norm_eq_one_of_mem_rootsOfUnity g.prop,
      one_pow,Complex.ofReal_one,one_mul]

def outer : C(L3,Shell) := by
  refine ⟨Quotient.lift rawOuter ?_,?_⟩
  · intro x y e
    obtain ⟨h,rfl⟩ := (show ∃ h : H, h • y = x from e)
    exact (rawOuter_equiv h.val 1 (root_cube h).symm y).symm.trans (one_smul H _)
  · exact covering3.toIsQuotientMap.continuous_iff.mpr rawOuter_cont

theorem outer_q3 (x : S3) : outer (q3 x) = rawOuter x := rfl

theorem outer_equiv (g : G) (h : H) (e : root h = (g.val : ℂ)^3) (x : L3) :
    h • outer x = outer (rotate g x) := by
  obtain ⟨x,rfl⟩ := covering3.toIsQuotientMap.surjective x
  exact rawOuter_equiv g h e x

theorem outer_injective : Function.Injective outer := by
  intro p q e
  obtain ⟨x,rfl⟩ := covering3.toIsQuotientMap.surjective p
  obtain ⟨y,rfl⟩ := covering3.toIsQuotientMap.surjective q
  obtain ⟨h,u,v⟩ := cube_orbit (co x 0) (co x 1) (co y 0) (co y 1)
    (congrArg (fun p : Shell => p.val.1.val 0) e)
    (congrArg (fun p : Shell => p.val.1.val 1) e)
    (congrArg (fun p : Shell => p.val.2.2) e)
  apply covering3.apply_eq_iff_mem_orbit.mpr
  refine ⟨h,co_injective ?_⟩
  change co (h.val • y) = co x
  ext i
  rw [co_smul_coord]
  fin_cases i
  · exact u.symm
  · exact v.symm

theorem outerEmbedding : IsClosedEmbedding outer := outer.continuous.isClosedEmbedding outer_injective

theorem mem_outer_iff (p : Shell) : p ∈ Set.range outer ↔ p.val.2.1 = 1 := by
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨x,rfl⟩ := covering3.toIsQuotientMap.surjective y
    rfl
  · intro e
    obtain ⟨a,b,u,v,z⟩ := cube_lift_pair (p.val.1.val 0) (p.val.1.val 1) p.val.2.2
      (by simpa [rhs,e] using p.prop)
    have h := (Puncture.sphere_iff _).mp p.val.1.prop
    rw [← u,← v,norm_pow,norm_pow,Complex.norm_conj,← pow_mul,← pow_mul] at h
    obtain ⟨x,hx⟩ := co_surj !₂[a,b] h
    refine ⟨q3 x,Subtype.ext (Prod.ext (s3_eq ?_ ?_) (Prod.ext e.symm ?_))⟩
    · change co x 0 ^ 3 = _
      rw [hx]
      exact u
    · change (conj (co x 1)) ^ 3 = _
      rw [hx]
      exact v
    · change co x 0 * conj (co x 1) = _
      rw [hx]
      exact z

end FreePlug
