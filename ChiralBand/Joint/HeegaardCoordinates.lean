-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.HeegaardChart

@[expose] public section

/-! Affine chart inverse by descent along the ninth power map on the circle. -/
noncomputable section
namespace Heegaard
open LensTower DiskCaps Topology Metric Set NormedSpace
open scoped unitInterval

def vector (i : Fin 2) : ℂ → V := if i = 0 then southV else northV

theorem vector_head (i : Fin 2) (z : ℂ) : vector i z i = 1 := by
  fin_cases i <;> rfl

theorem vector_tail {i j : Fin 2} (h : i ≠ j) (z : ℂ) : vector i z j = z := by
  fin_cases i <;> fin_cases j <;> first | contradiction | rfl

theorem vector_ne (i : Fin 2) (z : ℂ) : vector i z ≠ 0 := by
  intro e
  have := vector_head i z
  rw [e] at this
  exact zero_ne_one (α := ℂ) this

def base (i : Fin 2) (z : ℂ) : S3 := unit _ (vector_ne i z)

theorem base_cont (i : Fin 2) : Continuous (base i) := by
  fin_cases i
  · exact south_cont
  · exact north_cont

def rotated (i : Fin 2) (g : Circle) (z : ℂ) : S3 :=
  ⟨(g : ℂ) • (base i z).val, by
    rw [mem_sphere_zero_iff_norm, norm_smul, g.norm_coe, one_mul]
    exact mem_sphere_zero_iff_norm.mp (base i z).prop⟩

theorem rotated_cont (i : Fin 2) : Continuous (fun p : Circle × ℂ => rotated i p.1 p.2) :=
  Continuous.subtype_mk ((continuous_subtypeVal.comp continuous_fst).smul
    ((base_cont i).comp continuous_snd).subtypeVal) _

theorem rotated_apply (i k : Fin 2) (g : Circle) (z : ℂ) :
    (rotated i g z).val k = (g : ℂ) * ((‖vector i z‖ : ℂ)⁻¹ * vector i z k) := by
  change (g : ℂ) * (unit _ (vector_ne i z)).val k = _
  rw [unit_apply]

theorem rotated_mem (i : Fin 2) (g : Circle) (z : ℂ) : q9 (rotated i g z) ∈ solid i := by
  rw [mem_solid,rotated_apply,vector_head,mul_one]
  exact mul_ne_zero (g.coe_ne_zero) (inv_ne_zero (Complex.ofReal_ne_zero.mpr
    (norm_ne_zero_iff.mpr (vector_ne i z))))

theorem phase_real (r : ℝ) (h : 0 < r) :
    phase (r : ℂ) (Complex.ofReal_ne_zero.mpr h.ne') = 1 := by
  apply Circle.ext
  change NormedSpace.normalize (r : ℂ) = 1
  simp only [NormedSpace.normalize, Complex.real_smul, Complex.norm_real, Real.norm_of_nonneg h.le,
    Complex.ofReal_inv]
  exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr h.ne')

theorem chart_phase (i : Fin 2) (g : Circle) (z : ℂ) :
    phase (ninth i (q9 (rotated i g z))) (rotated_mem i g z) = g^9 := by
  let r := (‖vector i z‖⁻¹)^9
  have hr : 0 < r := pow_pos (inv_pos.mpr (norm_pos_iff.mpr (vector_ne i z))) _
  have en : ninth i (q9 (rotated i g z)) = ((g^9 : Circle) : ℂ) * (r : ℂ) := by
    change (rotated i g z).val i ^ 9 = _
    simp only [rotated_apply, vector_head, mul_one, mul_pow, Circle.coe_pow, r,
      Complex.ofReal_pow, Complex.ofReal_inv]
  have ez : ∀ (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0), a = b → phase a ha = phase b hb := by
    rintro a b ha hb rfl; rfl
  refine (ez _ _ (rotated_mem i g z)
    (mul_ne_zero (g^9).coe_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne')) en).trans ?_
  rw [phase_mul _ (Complex.ofReal_ne_zero.mpr hr.ne'), phase_real r hr, mul_one]

def sheet (i : Fin 2) (p : Circle × ℂ) : ↥(solid i) :=
  ⟨q9 (rotated i p.1 p.2),rotated_mem _ _ _⟩

theorem sheet_cont (i : Fin 2) : Continuous (sheet i) :=
  (covering9.toIsQuotientMap.continuous.comp (rotated_cont i)).subtype_mk _

theorem chart_sheet {i j : Fin 2} (h : i ≠ j) (g : Circle) (z : ℂ) :
    chart i j (sheet i (g,z)) = (g^9,z) := by
  apply Prod.ext (chart_phase i g z)
  change (chart i j ⟨q9 (rotated i g z),rotated_mem i g z⟩).2 = z
  rw [chart_ratio,rotated_apply,rotated_apply,vector_head,vector_tail h,mul_one]
  have hn := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (vector_ne i z))
  have hg := g.coe_ne_zero
  field_simp

theorem ninth_pow_quotient : IsQuotientMap (fun g : Circle => g^9) := by
  refine .of_surjective_continuous ?_ (continuous_id.pow 9)
  intro z
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (z : ℂ) (by decide : 0 < 9)
  have hm : ‖w‖ = 1 := by
    rw [← pow_left_inj₀ (norm_nonneg w) zero_le_one (by decide : (9 : ℕ) ≠ 0),
      one_pow, ← norm_pow, hw, z.norm_coe]
  let u : Circle := ⟨w,mem_sphere_zero_iff_norm.mpr hm⟩
  refine ⟨u,Circle.ext ?_⟩
  change ((u^9 : Circle) : ℂ) = (z : ℂ)
  rw [Circle.coe_pow]
  exact hw

theorem chart_bijective {i j : Fin 2} (h : i ≠ j) : Function.Bijective (chart i j) := by
  refine ⟨chart_inj h, ?_⟩
  rintro ⟨g,z⟩
  obtain ⟨a,rfl⟩ := ninth_pow_quotient.surjective g
  exact ⟨_, chart_sheet h a z⟩

def coordinates {i j : Fin 2} (h : i ≠ j) : ↥(solid i) ≃ₜ Circle × ℂ := by
  let e := Equiv.ofBijective _ (chart_bijective h)
  refine ⟨e,chart_cont _ _,ninth_pow_quotient.continuous_lift_prod_left ?_⟩
  refine (sheet_cont i).congr ?_
  rintro ⟨g,z⟩
  exact e.eq_symm_apply.mpr (chart_sheet h g z)

end Heegaard
