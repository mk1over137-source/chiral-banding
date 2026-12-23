module

public import Mathlib

@[expose] public section

-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045

/-!
Lens spaces in the convention L(n,1) = S³ / μₙ, where μₙ acts by simultaneous
complex scalar multiplication on both coordinates of ℂ².
-/
noncomputable section
namespace LensTower
open Topology Metric

abbrev V := EuclideanSpace ℂ (Fin 2)
abbrev S3 := ↥(sphere (0 : V) 1)
abbrev G := ↥(rootsOfUnity 9 ℂ)
def H : Subgroup G := (rootsOfUnity 3 ℂ).subgroupOf (rootsOfUnity 9 ℂ)
abbrev C := G ⧸ H

theorem cardG : Nat.card G = 9 := Complex.card_rootsOfUnity 9

def cubeSubgroup : H ≃* rootsOfUnity 3 ℂ :=
  Subgroup.subgroupOfEquivOfLe (rootsOfUnity_le_of_dvd (by decide : 3 ∣ 9))

theorem cardH : Nat.card H = 3 :=
  (Nat.card_congr cubeSubgroup.toEquiv).trans (Complex.card_rootsOfUnity 3)

theorem cardC : Nat.card C = 3 := by
  have h := H.card_eq_card_quotient_mul_card_subgroup
  rw [cardH, cardG] at h
  change Nat.card (G ⧸ H) = 3
  omega

theorem dimV : Module.finrank ℝ V = 4 := by
  rw [← Module.finrank_mul_finrank ℝ ℂ V, Complex.finrank_real_complex,
    finrank_euclideanSpace_fin]

scoped instance : PathConnectedSpace S3 :=
  isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by rw [dimV]; decide))
      (0 : V) (show (0 : ℝ) ≤ 1 from zero_le_one))

scoped instance : MulAction G S3 where
  smul g x := ⟨(g.val : ℂ) • x.val, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_eq_one_of_mem_rootsOfUnity g.prop,
      mem_sphere_zero_iff_norm.mp x.prop, one_mul]⟩
  one_smul x := Subtype.ext (one_smul ℂ x.val)
  mul_smul g h x := Subtype.ext (mul_smul (g.val : ℂ) (h.val : ℂ) x.val)

theorem smul_coord (g : G) (x : S3) (i : Fin 2) :
    (g • x).val i = (g.val : ℂ) * x.val i := rfl

scoped instance : ContinuousConstSMul G S3 where
  continuous_const_smul g :=
    Continuous.subtype_mk (continuous_subtypeVal.const_smul (g.val : ℂ)) _

scoped instance : IsCancelSMul G S3 where
  right_cancel' g h x e := by
    have hx : x.val ≠ 0 := norm_ne_zero_iff.mp
      ((mem_sphere_zero_iff_norm.mp x.prop).symm ▸ one_ne_zero)
    exact Subtype.ext (Units.ext (smul_left_injective ℂ hx (congrArg Subtype.val e)))

scoped instance : ContinuousConstSMul H S3 where
  continuous_const_smul h := continuous_const_smul h.val

scoped instance : IsCancelSMul H S3 where
  right_cancel' g h x e := Subtype.ext (IsCancelSMul.right_cancel g.val h.val x e)

abbrev L3 := Quotient (MulAction.orbitRel H S3)
abbrev L9 := Quotient (MulAction.orbitRel G S3)

def q3 : S3 → L3 := Quotient.mk _
def q9 : S3 → L9 := Quotient.mk _

theorem covering3 : IsQuotientCoveringMap q3 H :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

theorem covering9 : IsQuotientCoveringMap q9 G :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

/-- The map from third-root orbits to ninth-root orbits. -/
def project : L3 → L9 := Quotient.lift q9 (by
  intro x y h
  obtain ⟨g, rfl⟩ := (show ∃ g : H, g • y = x from h)
  exact covering9.map_smul g.val)

@[simp] theorem project_q3 (x : S3) : project (q3 x) = q9 x := rfl

theorem quotientProject : IsQuotientMap project :=
  covering3.toIsQuotientMap.of_comp_isQuotientMap covering9.toIsQuotientMap

def rotate (g : G) : L3 → L3 := Quotient.lift (fun x => q3 (g • x)) (by
  intro x y h
  obtain ⟨k, rfl⟩ := (show ∃ k : H, k • y = x from h)
  exact covering3.apply_eq_iff_mem_orbit.mpr
    ⟨k, show k.val • g • y = g • k.val • y by rw [← mul_smul, mul_comm, mul_smul]⟩)

@[simp] theorem rotate_q3 (g : G) (x : S3) : rotate g (q3 x) = q3 (g • x) := rfl

theorem rotate_eq_iff (g h : G) (z : L3) : rotate g z = rotate h z ↔ (g : C) = h := by
  obtain ⟨x, rfl⟩ := covering3.toIsQuotientMap.surjective z
  rw [rotate_q3, rotate_q3, covering3.apply_eq_iff_mem_orbit, QuotientGroup.eq_iff_div_mem]
  constructor
  · rintro ⟨k, hk⟩
    change k.val • h • x = g • x at hk
    rw [← mul_smul] at hk
    rw [← IsCancelSMul.right_cancel _ _ _ hk, mul_div_cancel_right]
    exact k.prop
  · intro m
    refine ⟨⟨g / h, m⟩, ?_⟩
    change (g / h) • h • x = g • x
    rw [← mul_smul, div_mul_cancel]

def act : C → L3 → L3 :=
  Quotient.lift rotate (by
    intro g h e
    exact funext fun z => (rotate_eq_iff g h z).mpr (Quotient.sound e))

scoped instance : MulAction C L3 where
  smul := act
  one_smul z := by
    obtain ⟨x, rfl⟩ := covering3.toIsQuotientMap.surjective z
    exact congrArg q3 (one_smul G x)
  mul_smul c d z := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective d
    obtain ⟨x, rfl⟩ := covering3.toIsQuotientMap.surjective z
    exact congrArg q3 (mul_smul g h x)

theorem smul_q3 (g : G) (x : S3) : (g : C) • q3 x = q3 (g • x) := rfl

scoped instance : IsCancelSMul C L3 where
  right_cancel' c d z e := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective d
    exact (rotate_eq_iff g h z).mp e

scoped instance : ContinuousConstSMul C L3 where
  continuous_const_smul c := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
    exact covering3.toIsQuotientMap.continuous_iff.mpr
      (covering3.toIsQuotientMap.continuous.comp (continuous_const_smul g))

theorem lensCover : IsQuotientCoveringMap project C := by
  apply quotientProject.isQuotientCoveringMap_of_properlyDiscontinuousSMul
  intro z w
  obtain ⟨x, rfl⟩ := covering3.toIsQuotientMap.surjective z
  obtain ⟨y, rfl⟩ := covering3.toIsQuotientMap.surjective w
  rw [project_q3, project_q3, covering9.apply_eq_iff_mem_orbit]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨(g : C), rfl⟩
  · rintro ⟨c, hc⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
    change q3 (g • y) = q3 x at hc
    rw [covering3.apply_eq_iff_mem_orbit] at hc
    obtain ⟨k, hk⟩ := hc
    refine ⟨k.val⁻¹ * g, ?_⟩
    change (k.val⁻¹ * g) • y = x
    rw [mul_smul, inv_smul_eq_iff]
    exact hk.symm

theorem degree3 (x : L9) : Nat.card (project ⁻¹' {x}) = 3 := by
  obtain ⟨z, hz⟩ := quotientProject.surjective x
  exact (Nat.card_congr (lensCover.fiberEquivGroup (x := x) ⟨z, hz⟩)).trans cardC

theorem lensMonodromy (x : L9) :
    ∃ f : FundamentalGroup L9 x →* Cᵐᵒᵖ, Function.Surjective f := by
  obtain ⟨z, hz⟩ := quotientProject.surjective x
  let e : project ⁻¹' {x} := ⟨z, hz⟩
  exact ⟨_, lensCover.fundamentalGroupToMulOpposite_surjective e⟩

end LensTower
