-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.FreePlugShellBare

@[expose] public section

/-! Push off the inner face t=0. The right-hand side has positive real
part for t≤1/4, so the cube root used on this collar is continuous. -/
noncomputable section
namespace FreePlug
open Topology Metric LensTower
open scoped ComplexConjugate
open scoped unitInterval
namespace A2
open Filter

def frac (x : S3) (t : I) := F x (min t.val (1/4))

theorem frac_slit (x : S3) (t : I) : frac x t ∈ Complex.slitPlane := by
  have a (i : Fin 2) : ‖x.val i‖ ≤ 1 := (PiLp.norm_apply_le x.val i).trans_eq
    (mem_sphere_zero_iff_norm.mp x.prop)
  have l : -1 ≤ (x.val 0 * x.val 1).re := by
    have b : ‖x.val 0 * x.val 1‖ ≤ 1 := by
      rw [norm_mul]; exact mul_le_one₀ (a 0) (norm_nonneg _) (a 1)
    exact (abs_le.mp ((Complex.abs_re_le_norm _).trans b)).1
  apply Complex.mem_slitPlane_iff.mpr
  left
  simp only [frac,F,Complex.add_re,Complex.sub_re,Complex.one_re,Complex.ofReal_re,
    Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero]
  have n : 0 ≤ min t.val (1/4) := le_min t.prop.1 (by norm_num)
  rw [Complex.mul_re] at l
  nlinarith [mul_le_mul_of_nonneg_left l n, min_le_right t.val (1/4)]

def branch (x : S3) (t : I) := frac x t ^ ((3 : ℂ)⁻¹)

theorem branch_cont : Continuous (fun p : S3 × I => branch p.1 p.2) := by
  unfold branch
  exact Continuous.cpow (by unfold frac F; fun_prop) continuous_const (fun _ => frac_slit _ _)

theorem branch_ne (x : S3) (t : I) : branch x t ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero (frac_slit _ _)))

theorem branch_pow (x : S3) (t : I) : (branch x t)^3 = frac x t := by
  rw [branch,← Complex.cpow_mul_nat]
  norm_num

def raised (s t : I) : I :=
  ⟨max t.val (s.val/4), le_max_of_le_left t.prop.1, max_le t.prop.2 (by linarith [s.prop.2])⟩

def raiseZ (s : I) (p : Bare) :=
  p.val.2.2 * (branch p.val.1 (raised s p.val.2.1) / branch p.val.1 p.val.2.1)

theorem raiseEq (s : I) (p : Bare) :
    (raiseZ s p) ^ 3 = F p.val.1 (raised s p.val.2.1).val := by
  unfold raiseZ
  by_cases e : s.val/4 ≤ p.val.2.1.val
  · rw [show raised s p.val.2.1 = p.val.2.1 from Subtype.ext (max_eq_left e),
      div_self (branch_ne _ _),mul_one,p.prop]
  have b : (raised s p.val.2.1).val ≤ 1/4 := max_le (by linarith [s.prop.2]) (by linarith [s.prop.2])
  have a : p.val.2.1.val ≤ 1/4 := by linarith [s.prop.2]
  rw [mul_pow,div_pow,branch_pow,branch_pow,frac,frac,min_eq_left b,min_eq_left a,p.prop]
  have h := Complex.slitPlane_ne_zero (frac_slit p.val.1 p.val.2.1)
  rw [frac,min_eq_left a] at h
  exact mul_div_cancel₀ _ h

def raiseP (s : I) (p : Bare) : Bare :=
  ⟨(p.val.1,raised s p.val.2.1,raiseZ s p),raiseEq _ _⟩

theorem raise_cont : Continuous (fun x : I × Bare => raiseP x.1 x.2) := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk (by fun_prop)
  apply Continuous.prodMk (by unfold raised; fun_prop)
  apply Continuous.mul (by fun_prop)
  apply Continuous.div _ _ (fun _ => branch_ne _ _)
  · exact branch_cont.comp (continuous_snd.subtypeVal.fst.prodMk
      (show Continuous (fun p : I × Bare => raised p.1 p.2.val.2.1) by unfold raised; fun_prop))
  · exact branch_cont.comp (continuous_snd.subtypeVal.fst.prodMk continuous_snd.subtypeVal.snd.fst)

theorem raise_zero (p : Bare) : raiseP 0 p = p := by
  have h : raised 0 p.val.2.1 = p.val.2.1 := Subtype.ext (max_eq_left
    (show (0:ℝ)/4 ≤ p.val.2.1.val by linarith [p.val.2.1.prop.1]))
  refine Subtype.ext (Prod.ext rfl (Prod.ext h ?_))
  change raiseZ 0 p = p.val.2.2
  rw [raiseZ,h,div_self (branch_ne _ _),mul_one]

theorem bareBoundOfLower (a : rankAt Lower 2 2) : rankAt Bare 2 2 := by
  have h (p : Bare) : 0 < (raiseP 1 p).val.2.1.val :=
    lt_of_lt_of_le (show 0 < (1:ℝ)/4 by norm_num) (le_max_right _ _)
  let f : C(Bare,Lower) := ⟨fun p => ⟨raiseP 1 p,h p⟩,
    Continuous.subtype_mk (raise_cont.comp (continuous_const.prodMk continuous_id)) _⟩
  let g : C(Lower,Bare) := ⟨Subtype.val,continuous_subtypeVal⟩
  refine dominated f g (ContinuousMap.Homotopic.symm ⟨?_⟩) a
  exact { toFun := fun x => raiseP x.1 x.2
          continuous_toFun := raise_cont
          map_zero_left := raise_zero
          map_one_left := fun _ => rfl }

end A2
end FreePlug
