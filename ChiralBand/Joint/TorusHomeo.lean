module

public import ChiralBand.Joint.TorusChartBase

@[expose] public section

-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045

noncomputable section
open ChiralBand
open Topology Filter Set

open LensTower DiskCaps Metric

namespace TorusChart

open SphereBand
variable (d : Adjust)

lemma normV (v : V) : ‖v‖ ^ 2 = ‖v 0‖^2 + ‖v 1‖^2 := by
  simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]

def realize (z u : ℂ) (h : ‖z‖^2 + ‖u‖^2 = 1) : S3 :=
  ⟨!₂[z,u], by
    rw [mem_sphere_zero_iff_norm, ← pow_left_inj₀ (norm_nonneg _) zero_le_one
      (by decide : (2:ℕ) ≠ 0),normV,one_pow]
    exact h⟩

def display (x : E3) : S3 := realize (first d x) (second d x) (by
  have he := pow_le_pow_left₀ (norm_nonneg _) (bound d x) 2
  rw [one_pow] at he
  rw [sn,Real.sq_sqrt (sub_nonneg.mpr he),add_sub_cancel])

def infinity : S3 := realize 1 0 (by simp)
def entire : Space → S3 := OnePoint.rec infinity (display d)

theorem entire_cont : Continuous (entire d) := by
  rw [OnePoint.continuous_iff,coclosedCompact_eq_cocompact]
  have hv : Continuous (fun p : ℂ × ℂ => (!₂[p.1,p.2] : V)) := by fun_prop
  constructor
  · rw [tendsto_subtype_rng]
    exact (hv.tendsto (1,0)).comp ((fl d).prodMk_nhds (sl d))
  · exact Continuous.subtype_mk (hv.comp ((fc d).prodMk (sc d))) _

lemma w_eq (x y : E3) (h : first d x = first d y) : w x = w y := by
  have he : raw x = raw y := d.f.injective (Subtype.ext h)
  have hr : cay (w x) = cay (w y) := congrArg Subtype.val he
  exact (cay_cancel (w x) (by rw [wre];positivity)).2.symm.trans
    ((congrArg uncay hr).trans (cay_cancel (w y) (by rw [wre];positivity)).2)

lemma snpos (x : E3) (hx : xy x ≠ 0) : 0 < Real.sqrt (1 - ‖first d x‖^2) := by
  have h := lt_of_le_of_ne (bound d x) (mt (fe d x).mp hx)
  apply Real.sqrt_pos.2
  nlinarith [norm_nonneg (first d x)]

theorem entire_inj : Function.Injective (entire d) := by
  intro x y
  induction x using OnePoint.rec <;> induction y using OnePoint.rec
  · intro _; rfl
  · rename_i y
    intro h
    exact False.elim (fne d y (congrArg (fun v : S3 => v.val 0) h.symm))
  · rename_i x
    intro h
    exact False.elim (fne d x (congrArg (fun v : S3 => v.val 0) h))
  · rename_i x y
    intro he
    have h : first d x = first d y := congrArg (fun v : S3 => v.val 0) he
    have h' : second d x = second d y := congrArg (fun v : S3 => v.val 1) he
    have hw := w_eq d x y h
    have hn := congrArg Complex.re hw
    have hi := congrArg Complex.im hw
    simp only [wre,wim] at hn hi
    have hv : xy x = xy y := by
      by_cases hy : xy y = 0
      · simpa [hy] using hn
      · have hs : (Real.sqrt (1 - ‖first d y‖^2) : ℂ) ≠ 0 := by
          exact_mod_cast (snpos d y hy).ne'
        have hu : (‖xy y‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hy
        rw [second,second,h,hn] at h'
        exact (div_left_inj₀ hu).mp (mul_left_cancel₀ hs h')
    have hr := congrArg Complex.re hv
    have hj := congrArg Complex.im hv
    simp [xy] at hr hj
    apply congrArg
    ext i
    fin_cases i
    · exact hr
    · exact hj
    · exact hi

lemma sphere_eq (x : S3) : ‖x.val 0‖^2 + ‖x.val 1‖^2 = 1 := by
  rw [← normV,mem_sphere_zero_iff_norm.mp x.prop,one_pow]

lemma point (s : ℂ) (hs : 0 ≤ s.re) (v : ℂ) (hv : ‖v‖ = 1) :
    ∃ x : E3, w x = s ∧ xy x = s.re * v := by
  let z : ℂ := s.re * v
  let x : E3 := !₂[z.re,z.im,s.im]
  have hx : xy x = s.re * v := by exact Complex.re_add_im z
  refine ⟨x,?_,hx⟩
  apply Complex.ext
  · rw [wre,hx,norm_mul,Complex.norm_real,Real.norm_of_nonneg hs,hv,mul_one]
  · exact wim x

lemma phase (u : ℂ) : ∃ v : ℂ, ‖v‖ = 1 ∧ (‖u‖ : ℂ) * v = u := by
  by_cases h : u = 0
  · exact ⟨1,norm_one,by simp [h]⟩
  have he : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
  exact ⟨u / ‖u‖,by rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr h)],mul_div_cancel₀ _ he⟩

theorem entire_surj : Function.Surjective (entire d) := by
  intro y
  have h := sphere_eq y
  by_cases hy : y.val 0 = 1
  · have hz : y.val 1 = 0 := by
      rw [hy,norm_one,one_pow] at h
      apply norm_eq_zero.mp
      nlinarith
    refine ⟨OnePoint.infty,Subtype.ext ?_⟩
    ext i
    fin_cases i
    · exact hy.symm
    · exact hz.symm
  have hbound : ‖y.val 0‖ ≤ 1 := by nlinarith [sq_nonneg ‖y.val 1‖]
  let b : D := ⟨y.val 0,mem_closedBall_zero_iff.mpr hbound⟩
  let c := d.f.symm b
  have hn : c.val ≠ 1 := by
    intro hc
    apply hy
    have he : c = oneD := Subtype.ext hc
    have hd : d.f c = b := d.f.apply_symm_apply b
    rw [he,d.fixed] at hd
    exact congrArg Subtype.val hd.symm
  obtain ⟨hs,hc⟩ := uncay_spec c.val (mem_closedBall_zero_iff.mp c.prop) hn
  obtain ⟨v,hv,hv'⟩ := phase (y.val 1)
  obtain ⟨x,hx,hx'⟩ := point _ hs _ hv
  have hraw : raw x = c := by
    apply Subtype.ext
    change cay (w x) = c.val
    rw [hx,hc]
  have hfst : first d x = y.val 0 := by
    rw [first,hraw]
    exact congrArg Subtype.val (d.f.apply_symm_apply b)
  have hsqrt : Real.sqrt (1 - ‖first d x‖^2) = ‖y.val 1‖ := by
    rw [hfst,show 1 - ‖y.val 0‖^2 = ‖y.val 1‖^2 by linarith,Real.sqrt_sq (norm_nonneg _)]
  have hsnd : second d x = y.val 1 := by
    by_cases h0 : xy x = 0
    · have he := (fe d x).mpr h0
      rw [he,one_pow,sub_self,Real.sqrt_zero] at hsqrt
      have hz := norm_eq_zero.mp hsqrt.symm
      simp [second,h0,hz]
    · have he : (‖xy x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h0
      have hxv : xy x = (‖xy x‖ : ℂ) * v := by
        rw [← wre, hx]
        exact hx'
      rw [second,hsqrt,show xy x / (‖xy x‖ : ℂ) = v by
        exact (div_eq_iff he).mpr (by rw [mul_comm];exact hxv),hv']
  refine ⟨↑x,Subtype.ext ?_⟩
  ext i
  fin_cases i
  · exact hfst
  · exact hsnd

def chart : Space ≃ₜ S3 :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (entire d) ⟨entire_inj d,entire_surj d⟩) (entire_cont d)

end TorusChart
