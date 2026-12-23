-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.CapCore
public import ChiralBand.Joint.LensBranch
public import ChiralBand.Joint.PiHandleCircle

@[expose] public section

/-! The two affine charts on the lens space. Use the ninth power
of a nonvanishing coordinate for the angular variable, with a mixed
monomial of the same weight for the affine ratio. -/
noncomputable section
namespace Heegaard
open LensTower DiskCaps Topology Metric Set NormedSpace
open scoped unitInterval

def ninth (i : Fin 2) : L9 → ℂ := Quotient.lift (fun x : S3 => (x.val i)^9) (by
  intro x y h
  obtain ⟨g,rfl⟩ := (show ∃ g : G, g • y = x from h)
  simp only [smul_coord,mul_pow,LensBranch.root_pow,one_mul])

theorem ninth_cont (i : Fin 2) : Continuous (ninth i) := by
  apply covering9.toIsQuotientMap.continuous_iff.mpr
  change Continuous (fun x : S3 => (x.val i)^9)
  fun_prop

def mixed (i j : Fin 2) : L9 → ℂ := Quotient.lift
    (fun x : S3 => x.val j * (x.val i)^8) (by
  intro x y h
  obtain ⟨g,rfl⟩ := (show ∃ g : G, g • y = x from h)
  simp only [smul_coord]
  calc
    _ = (g.val : ℂ)^9 * (y.val j * (y.val i)^8) := by ring
    _ = _ := by rw [LensBranch.root_pow,one_mul])

theorem mixed_cont (i j : Fin 2) : Continuous (mixed i j) := by
  apply covering9.toIsQuotientMap.continuous_iff.mpr
  change Continuous (fun x : S3 => x.val j * (x.val i)^8)
  fun_prop

def solid (i : Fin 2) := {x : L9 | ninth i x ≠ 0}

theorem solid_open (i : Fin 2) : IsOpen (solid i) :=
  isOpen_ne_fun (ninth_cont i) continuous_const

theorem mem_solid (i : Fin 2) (x : S3) : q9 x ∈ solid i ↔ x.val i ≠ 0 := by
  change x.val i ^ 9 ≠ 0 ↔ _
  simp

def phase (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨NormedSpace.normalize z,mem_sphere_zero_iff_norm.mpr (norm_normalize hz)⟩

def chart (i j : Fin 2) (x : ↥(solid i)) : Circle × ℂ :=
  (phase (ninth i x) x.prop, mixed i j x / ninth i x)

theorem chart_cont (i j : Fin 2) : Continuous (chart i j) := by
  have h := (ninth_cont i).comp (continuous_subtypeVal (p := (· ∈ solid i)))
  have hn : ∀ x : ↥(solid i), ninth i x ≠ 0 := fun x => x.prop
  exact (((h.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (hn x))).smul h).subtype_mk _).prodMk
    (((mixed_cont i j).comp continuous_subtypeVal).div h hn)

theorem chart_ratio (i j : Fin 2) (x : S3) (h : q9 x ∈ solid i) :
    (chart i j ⟨q9 x,h⟩).2 = x.val j / x.val i := by
  have hi := (mem_solid _ _).mp h
  change x.val j * x.val i ^ 8 / x.val i ^ 9 = _
  field_simp

theorem phase_mul (z : ℂ) (hz : z ≠ 0) (u : Circle) :
    phase ((u : ℂ) * z) (mul_ne_zero u.coe_ne_zero hz) = u * phase z hz := by
  apply Circle.ext
  rw [Circle.coe_mul]
  change ((NormedSpace.normalize ((u : ℂ) * z)) : ℂ) = (u : ℂ) * NormedSpace.normalize z
  simp only [NormedSpace.normalize,Complex.real_smul,norm_mul,u.norm_coe,one_mul]
  ring

theorem chart_inj {i j : Fin 2} (hij : i ≠ j) : Function.Injective (chart i j) := by
  rintro ⟨u,hu⟩ ⟨v,hv⟩ e
  obtain ⟨x,rfl⟩ := covering9.toIsQuotientMap.surjective u
  obtain ⟨y,rfl⟩ := covering9.toIsQuotientMap.surjective v
  have er := congrArg Prod.snd e
  rw [chart_ratio,chart_ratio,div_eq_div_iff ((mem_solid _ _).mp hu)
    ((mem_solid _ _).mp hv)] at er
  have det : x.val 0 * y.val 1 = y.val 0 * x.val 1 := by
    fin_cases i <;> fin_cases j <;> try contradiction
    · simpa [mul_comm] using er.symm
    · simpa using er
  obtain ⟨g,hg⟩ := scalar_of_det x y det
  have en : ninth i (q9 x) = ((g^9 : Circle) : ℂ) * ninth i (q9 y) := by
    change x.val i ^ 9 = _ * y.val i ^ 9
    rw [← hg,PiLp.smul_apply,smul_eq_mul,mul_pow,Circle.coe_pow]
  have ep : phase (ninth i (q9 x)) hu = phase (ninth i (q9 y)) hv := congrArg Prod.fst e
  have hg9 : g^9 = 1 := by
    have et : phase (ninth i (q9 x)) hu = g^9 * phase (ninth i (q9 y)) hv := by
      have ez : ∀ (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0), a = b → phase a ha = phase b hb := by
        rintro a b ha hb rfl; rfl
      exact (ez _ _ hu (mul_ne_zero (g^9).coe_ne_zero hv) en).trans (phase_mul _ hv _)
    exact mul_right_cancel (et.symm.trans (ep.trans (one_mul _).symm))
  let w : ℂˣ := Units.mk0 _ g.coe_ne_zero
  have hw : w ∈ rootsOfUnity 9 ℂ := by
    apply (mem_rootsOfUnity _ _).mpr
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,Units.val_one]
    change (g : ℂ)^9 = 1
    simpa only [Circle.coe_pow,Circle.coe_one] using congrArg (fun z : Circle => (z : ℂ)) hg9
  apply Subtype.ext
  exact covering9.apply_eq_iff_mem_orbit.mpr ⟨⟨w,hw⟩,Subtype.ext hg⟩

end Heegaard
