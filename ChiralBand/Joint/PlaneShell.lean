-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PlaneRadial

@[expose] public section

noncomputable section
namespace PlanePatch
open FreePlug Topology Metric LensTower
open scoped ComplexConjugate unitInterval

def a (t : I) (w : Shell) : ℝ := t.val + (1 - t.val) / rho w

theorem bounds (t : I) (w : Shell) : 0 ≤ a t w ∧ a t w ≤ 1 ∧ 1 ≤ a t w * rho w := by
  have h := rho_pos w
  have ht := t.prop
  unfold a
  have lt : 0 ≤ 1 - t.val := sub_nonneg.mpr ht.2
  refine ⟨add_nonneg ht.1 (div_nonneg lt h.le),?_,?_⟩
  · linarith [div_le_self lt (rho_ge w)]
  · rw [add_mul,div_mul_cancel₀ _ h.ne']
    nlinarith [rho_ge w,ht.1]

theorem scale_mem (t : I) (w : Shell) : scale w.val (a t w) ∈ Bag false := by
  obtain ⟨ha,hb,hc⟩ := bounds t w
  have l : ‖(scale w.val (a t w)).1‖ ≤ ‖w.val.1‖ := by
    rw [scale, norm_smul, Real.norm_of_nonneg ha]
    exact mul_le_of_le_one_left (norm_nonneg _) hb
  have r : ‖(scale w.val (a t w)).2‖ ≤ ‖w.val.2‖ := by
    rw [scale, norm_smul, Real.norm_of_nonneg ha]
    exact mul_le_of_le_one_left (norm_nonneg _) hb
  refine ⟨?_,l.trans w.prop.2.1,?_,fun e => nomatch e⟩
  · rw [norm_scale,← rho_sq,← mul_pow]
    nlinarith
  · linarith [w.prop.2.2.1,pow_le_pow_left₀ (norm_nonneg _) l 2,
      pow_le_pow_left₀ (norm_nonneg _) r 2]

def shellEquiv : ContinuousMap.HomotopyEquiv Shell S3 where
  toFun := toSphere
  invFun := fromSphere
  left_inv := ⟨{
    toFun := fun p => ⟨scale p.2.val (a p.1 p.2),scale_mem p.1 p.2⟩
    continuous_toFun := by
      have c : Continuous (fun p : I × Shell => a p.1 p.2) :=
        (continuous_subtypeVal.comp continuous_fst).add
          ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).div
            (rho_cont.comp continuous_snd) (fun p => (rho_pos p.2).ne'))
      apply Continuous.subtype_mk
      exact (c.smul (continuous_fst.comp (continuous_subtypeVal.comp continuous_snd))).prodMk
        (c.smul (continuous_snd.comp (continuous_subtypeVal.comp continuous_snd)))
    map_zero_left := by
      intro w
      apply Subtype.ext
      change scale w.val (a 0 w) = scale w.val (rho w)⁻¹
      simp [a,one_div]
    map_one_left := by
      intro w
      apply Subtype.ext
      change scale w.val (a 1 w) = w.val
      simp [a,scale] }⟩
  right_inv := by
    rw [show toSphere.comp fromSphere = ContinuousMap.id S3 from ContinuousMap.ext right_id]

end PlanePatch
