module

public import ChiralBand.Chains

@[expose] public section

section
open CategoryTheory hiding Core IsPreconnected Injective
open CategoryTheory.Limits HomologicalComplex Topology
open scoped unitInterval ComplexConjugate ContinuousMap
open Function (Injective Surjective Bijective LeftInverse FactorsThrough)
open Category (assoc)
open ContinuousMap (Homotopic)
open Real (sqrt sq_sqrt sqrt_nonneg sqrt_pos sqrt_sq norm_of_nonneg norm_eq_abs)
open Complex (norm_real ofReal_ne_zero ofReal_one mul_conj normSq_eq_norm_sq continuous_ofReal ofReal_pow ofReal_add ofReal_sub ofReal_mul ofReal_inv conj_ofReal)
open TopCat (ofHom)
open Preadditive (add_comp sub_comp comp_add comp_sub neg_comp sum_comp comp_neg)
open Linear (smul_comp comp_smul)
open Module (finrank finrank_prod)
open ConcreteCategory (congr_hom)
open ContinuousMap (coe_mk)
open PathConnectedSpace (somePath)
open ChainComplex (next_nat_succ)
open ContractibleSpace (hequiv_unit)
open DFunLike (congr_fun)
open IsCancelSMul (right_cancel)
open EuclideanSpace (norm_sq_eq)
open Nat (card card_congr)
open QuotientGroup (mk_surjective)
open Classical (arbitrary)
open Continuous (subtype_mk)
open ContinuousMap renaming id → idMap, const → constMap, ext → map_ext
noncomputable section
namespace LensTower
open Metric
abbrev V := EuclideanSpace ℂ (Fin 2)
abbrev S3 := ↥(sphere (0 : V) 1)
abbrev G := ↥(rootsOfUnity 9 ℂ)
def H : Subgroup G := (rootsOfUnity 3 ℂ).subgroupOf (rootsOfUnity 9 ℂ)
abbrev C := G ⧸ H
lemma cardG : card G = 9 := Complex.card_rootsOfUnity 9
def cubeSubgroup : H ≃* rootsOfUnity 3 ℂ :=
  Subgroup.subgroupOfEquivOfLe (rootsOfUnity_le_of_dvd (by decide : 3 ∣ 9))
lemma cardH : card H = 3 :=
  (card_congr cubeSubgroup.toEquiv).trans (Complex.card_rootsOfUnity 3)
lemma cardC : card C = 3 := by
  have h := H.card_eq_card_quotient_mul_card_subgroup
  rw [cardH, cardG] at h
  change card (G ⧸ H) = 3
  omega
lemma dimV : finrank ℝ V = 4 := by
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
lemma smul_coord (g : G) (x : S3) (i : Fin 2) :
    (g • x).val i = (g.val : ℂ) * x.val i := rfl
scoped instance : ContinuousConstSMul G S3 where
  continuous_const_smul g :=
    subtype_mk (continuous_subtypeVal.const_smul (g.val : ℂ)) _
scoped instance : IsCancelSMul G S3 where
  right_cancel' g h x e := by
    have hx : x.val ≠ 0 := norm_ne_zero_iff.mp
      ((mem_sphere_zero_iff_norm.mp x.prop).symm ▸ one_ne_zero)
    exact Subtype.ext (Units.ext (smul_left_injective ℂ hx (congrArg Subtype.val e)))
scoped instance : ContinuousConstSMul H S3 where
  continuous_const_smul h := continuous_const_smul h.val
scoped instance : IsCancelSMul H S3 where
  right_cancel' g h x e := Subtype.ext (right_cancel g.val h.val x e)
abbrev L3 := Quotient (MulAction.orbitRel H S3)
abbrev L9 := Quotient (MulAction.orbitRel G S3)
def q3 : S3 → L3 := Quotient.mk _
def q9 : S3 → L9 := Quotient.mk _
lemma covering3 : IsQuotientCoveringMap q3 H :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
lemma covering9 : IsQuotientCoveringMap q9 G :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
def project : L3 → L9 := Quotient.lift q9 (by
  intro x y h
  obtain ⟨g, rfl⟩ := (show ∃ g : H, g • y = x from h)
  exact covering9.map_smul g.val)
@[simp] lemma project_q3 (x : S3) : project (q3 x) = q9 x := rfl
lemma quotProject : IsQuotientMap project :=
  covering3.toIsQuotientMap.of_comp_isQuotientMap covering9.toIsQuotientMap
def rotate (g : G) : L3 → L3 := Quotient.lift (fun x => q3 (g • x)) (by
  intro x y h
  obtain ⟨k, rfl⟩ := (show ∃ k : H, k • y = x from h)
  exact covering3.apply_eq_iff_mem_orbit.mpr
    ⟨k, show k.val • g • y = g • k.val • y by rw [← mul_smul, mul_comm, mul_smul]⟩)
@[simp] lemma rotate_q3 (g : G) (x : S3) : rotate g (q3 x) = q3 (g • x) := rfl
lemma rotate_eq_iff (g h : G) (z : L3) : rotate g z = rotate h z ↔ (g : C) = h := by
  obtain ⟨x, rfl⟩ := covering3.toIsQuotientMap.surjective z
  rw [rotate_q3, rotate_q3, covering3.apply_eq_iff_mem_orbit, QuotientGroup.eq_iff_div_mem]
  constructor
  · rintro ⟨k, hk⟩
    change k.val • h • x = g • x at hk
    rw [← mul_smul] at hk
    rw [← right_cancel _ _ _ hk, mul_div_cancel_right]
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
    obtain ⟨g, rfl⟩ := mk_surjective c
    obtain ⟨h, rfl⟩ := mk_surjective d
    obtain ⟨x, rfl⟩ := covering3.toIsQuotientMap.surjective z
    exact congrArg q3 (mul_smul g h x)
lemma smul_q3 (g : G) (x : S3) : (g : C) • q3 x = q3 (g • x) := rfl
scoped instance : IsCancelSMul C L3 where
  right_cancel' c d z e := by
    obtain ⟨g, rfl⟩ := mk_surjective c
    obtain ⟨h, rfl⟩ := mk_surjective d
    exact (rotate_eq_iff g h z).mp e
scoped instance : ContinuousConstSMul C L3 where
  continuous_const_smul c := by
    obtain ⟨g, rfl⟩ := mk_surjective c
    exact covering3.toIsQuotientMap.continuous_iff.mpr
      (covering3.toIsQuotientMap.continuous.comp (continuous_const_smul g))
lemma lensCover : IsQuotientCoveringMap project C := by
  apply quotProject.isQuotientCoveringMap_of_properlyDiscontinuousSMul
  intro z w
  obtain ⟨x, rfl⟩ := covering3.toIsQuotientMap.surjective z
  obtain ⟨y, rfl⟩ := covering3.toIsQuotientMap.surjective w
  rw [project_q3, project_q3, covering9.apply_eq_iff_mem_orbit]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨(g : C), rfl⟩
  · rintro ⟨c, hc⟩
    obtain ⟨g, rfl⟩ := mk_surjective c
    change q3 (g • y) = q3 x at hc
    rw [covering3.apply_eq_iff_mem_orbit] at hc
    obtain ⟨k, hk⟩ := hc
    refine ⟨k.val⁻¹ * g, ?_⟩
    change (k.val⁻¹ * g) • y = x
    rw [mul_smul, inv_smul_eq_iff]
    exact hk.symm
lemma degree3 (x : L9) : card (project ⁻¹' {x}) = 3 := by
  obtain ⟨z, hz⟩ := quotProject.surjective x
  exact (card_congr (lensCover.fiberEquivGroup (x := x) ⟨z, hz⟩)).trans cardC
lemma lensMonodromy (x : L9) :
    ∃ f : FundamentalGroup L9 x →* Cᵐᵒᵖ, Surjective f := by
  obtain ⟨z, hz⟩ := quotProject.surjective x
  let e : project ⁻¹' {x} := ⟨z, hz⟩
  exact ⟨_, lensCover.fundamentalGroupToMulOpposite_surjective e⟩
end LensTower
end
noncomputable section
open LensTower Metric
open Filter Set
namespace DiskCaps
abbrev D := ↥(closedBall (0 : ℂ) 1)
def oneD : D := ⟨1, by simp⟩
open NormedSpace
def unit (v : V) (h : v ≠ 0) : S3 :=
  ⟨normalize v, mem_sphere_zero_iff_norm.mpr (norm_normalize h)⟩
lemma vne (x : S3) : x.val ≠ 0 := norm_ne_zero_iff.mp
  ((mem_sphere_zero_iff_norm.mp x.prop).symm ▸ one_ne_zero)
lemma unit_apply (v : V) (h : v ≠ 0) (i : Fin 2) :
    (unit v h).val i = (‖v‖ : ℂ)⁻¹ * v i := by
  simp [unit, NormedSpace.normalize, Complex.real_smul]
def northV (z : ℂ) : V := !₂[z,1]
def southV (z : ℂ) : V := !₂[1,z]
lemma north_ne (z : ℂ) : northV z ≠ 0 := by
  intro h
  have he := congrArg (fun x : V => x 1) h
  exact one_ne_zero (α := ℂ) he
lemma south_ne (z : ℂ) : southV z ≠ 0 := by
  intro h
  have he := congrArg (fun x : V => x 0) h
  exact one_ne_zero (α := ℂ) he
def north (z : ℂ) : S3 := unit _ (north_ne z)
def south (z : ℂ) : S3 := unit _ (south_ne z)
lemma north_cont : Continuous north := by
  have h : Continuous northV := by unfold northV; fun_prop
  exact subtype_mk ((h.norm.inv₀ fun x => norm_ne_zero_iff.mpr
    (north_ne x)).smul h) _
lemma south_cont : Continuous south := by
  have h : Continuous southV := by unfold southV; fun_prop
  exact subtype_mk ((h.norm.inv₀ fun x => norm_ne_zero_iff.mpr
    (south_ne x)).smul h) _
end DiskCaps
end
noncomputable section
namespace Puncture
open LensTower Metric DiskCaps
lemma sphere_iff (u : V) : u ∈ sphere (0 : V) 1 ↔
    ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    norm_sq_eq, Fin.sum_univ_two, one_pow]
lemma normEq (z w : ℂ) (h : ‖z‖ ^ 2 + ‖w‖ ^ 2 = 1) :
    z * conj z + w * conj w = 1 := by
  rw [mul_conj,mul_conj,← ofReal_add,
    normSq_eq_norm_sq,normSq_eq_norm_sq,h,ofReal_one]
lemma sumSq (z w a b : ℂ) (h : ‖z‖ ^ 2 + ‖w‖ ^ 2 = 1)
    (k : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    ‖w*a - z*b‖ ^ 2 + ‖conj z*a + conj w*b‖ ^ 2 = 1 := by
  apply Complex.ofReal_injective
  rw [ofReal_add, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
    ← mul_conj, ← mul_conj, ofReal_one]
  simp only [map_sub, map_add, map_mul, starRingEnd_self_apply]
  calc
    _ = (z * conj z + w * conj w) * (a * conj a + b * conj b) := by ring
    _ = 1 := by rw [normEq _ _ h,normEq _ _ k,one_mul]
variable (z w : ℂ) (h : ‖z‖ ^ 2 + ‖w‖ ^ 2 = 1)
def rot (x : S3) : S3 :=
  ⟨!₂[w*x.val 0 - z*x.val 1,conj z*x.val 0 + conj w*x.val 1],
    (sphere_iff _).mpr (sumSq z w _ _ h ((sphere_iff x.val).mp x.prop))⟩
lemma rot_cont : Continuous (rot z w h) := by unfold rot; fun_prop
lemma rot_smul (g : G) (x : S3) : rot z w h (g • x) = g • rot z w h x := by
  apply Subtype.ext
  ext i
  fin_cases i
  · change w*((g.val : ℂ)*x.val 0) - z*((g.val : ℂ)*x.val 1) =
      (g.val : ℂ)*(w*x.val 0-z*x.val 1)
    ring
  · change conj z*((g.val : ℂ)*x.val 0) + conj w*((g.val : ℂ)*x.val 1) =
      (g.val : ℂ)*(conj z*x.val 0+conj w*x.val 1)
    ring
include h in
lemma rev_norm : ‖-z‖ ^ 2 + ‖conj w‖ ^ 2 = 1 := by
  rw [norm_neg,Complex.norm_conj,h]
lemma rot_inv (x : S3) : rot (-z) (conj w) (rev_norm z w h) (rot z w h x) = x := by
  apply Subtype.ext
  ext i
  fin_cases i
  · change conj w * (w*x.val 0 - z*x.val 1) - (-z)*(conj z*x.val 0 + conj w*x.val 1) =
      x.val 0
    linear_combination x.val 0 * normEq z w h
  · change conj (-z) * (w*x.val 0 - z*x.val 1) + conj (conj w) * (conj z*x.val 0 +
      conj w*x.val 1) = x.val 1
    rw [map_neg,starRingEnd_self_apply]
    linear_combination x.val 1 * normEq z w h
def onLens : L9 → L9 :=
  Quotient.lift (fun x => q9 (rot z w h x)) (by
    intro x y he
    obtain ⟨g,rfl⟩ := (show ∃ g : G, g • y = x from he)
    rw [rot_smul]
    exact covering9.map_smul g)
lemma onLens_cont : Continuous (onLens z w h) :=
  covering9.toIsQuotientMap.continuous_iff.mpr
    (covering9.toIsQuotientMap.continuous.comp (rot_cont _ _ _))
lemma onLens_inv (p : L9) : onLens (-z) (conj w) (rev_norm z w h) (onLens z w h p) = p := by
  obtain ⟨x,rfl⟩ := covering9.toIsQuotientMap.surjective p
  exact congrArg q9 (rot_inv z w h x)
def move : L9 ≃ₜ L9 where
  toFun := onLens z w h
  invFun := onLens (-z) (conj w) (rev_norm z w h)
  left_inv := onLens_inv _ _ _
  right_inv := by
    intro p
    simpa only [neg_neg,starRingEnd_self_apply] using
      (onLens_inv (-z) (conj w) (rev_norm z w h) p)
  continuous_toFun := onLens_cont _ _ _
  continuous_invFun := onLens_cont _ _ _
lemma rot_self (x : S3) :
    rot (x.val 0) (x.val 1) ((sphere_iff _).mp x.prop) x = north 0 := by
  have hn : ‖northV 0‖ = 1 := by
    rw [← mem_sphere_zero_iff_norm,sphere_iff]
    change ‖(0 : ℂ)‖ ^ 2 + ‖(1 : ℂ)‖ ^ 2 = 1
    norm_num
  apply Subtype.ext
  ext i
  rw [north,unit_apply,hn,ofReal_one,inv_one,one_mul]
  fin_cases i
  · change x.val 1 * x.val 0 - x.val 0 * x.val 1 = 0
    ring
  · change conj (x.val 0) * x.val 0 + conj (x.val 1) * x.val 1 = 1
    rw [mul_comm,mul_comm (conj (x.val 1))]
    exact normEq _ _ ((sphere_iff _).mp x.prop)
lemma moves (p : L9) : ∃ e : L9 ≃ₜ L9, e p = q9 (north 0) := by
  obtain ⟨x,rfl⟩ := covering9.toIsQuotientMap.surjective p
  exact ⟨move (x.val 0) (x.val 1) ((sphere_iff _).mp x.prop),congrArg q9 (rot_self x)⟩
lemma transitive (p q : L9) : ∃ e : L9 ≃ₜ L9, e p = q := by
  obtain ⟨i,hi⟩ := moves p
  obtain ⟨j,hj⟩ := moves q
  exact ⟨i.trans j.symm,by rw [Homeomorph.trans_apply,hi,← hj,j.symm_apply_apply]⟩
end Puncture
namespace FreePlug
open Metric LensTower
def root (h : H) : ℂ := h.val.val
lemma root_cube (h : H) : root h ^ 3 = 1 := by
  have e := (mem_rootsOfUnity' _ _).mp h.prop
  exact e
lemma root_unit (h : H) : ‖root h‖ = 1 :=
  Complex.norm_eq_one_of_mem_rootsOfUnity h.val.prop
def rootCircle (h : H) : Circle := ⟨root h,mem_sphere_zero_iff_norm.mpr (root_unit _)⟩
lemma root_conj (h : H) : conj (root h) = root h ^ 2 := by
  apply mul_left_cancel₀ (show root h ≠ 0 from Units.ne_zero h.val.val)
  rw [mul_conj,normSq_eq_norm_sq,root_unit,one_pow,ofReal_one,
    ← pow_succ',root_cube]
lemma root_inj : Injective root :=
  fun _ _ e => Subtype.ext (Subtype.ext (Units.ext e))
lemma root_mul (h k : H) : root (h*k) = root h*root k := rfl
lemma root_one : root 1 = 1 := rfl
def twist (h : H) (x : S3) : S3 :=
  ⟨!₂[root h * x.val 0,root h ^ 2 * x.val 1],(Puncture.sphere_iff _).mpr (by
    change ‖root h * x.val 0‖ ^ 2 + ‖root h ^ 2 * x.val 1‖ ^ 2 = 1
    simp only [norm_mul,norm_pow,root_unit,one_pow,one_mul]
    exact (Puncture.sphere_iff x.val).mp x.prop)⟩
lemma twist_left (h : H) (x : S3) : (twist h x).val 0 = root h * x.val 0 := rfl
lemma twist_right (h : H) (x : S3) : (twist h x).val 1 = root h ^ 2 * x.val 1 := rfl
def cutoff (t : I) : ℝ := min 1 (max 0 (3*t.val-1))
lemma cutoff_bounds (t : I) : 0 ≤ cutoff t ∧ cutoff t ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
lemma cutoff_cont : Continuous cutoff := by unfold cutoff; fun_prop
@[simp] lemma cutoff_zero : cutoff 0 = 0 := by norm_num [cutoff]
@[simp] lemma cutoff_one : cutoff 1 = 1 := by norm_num [cutoff]
def rhs (x : S3) (t : I) : ℂ :=
  1 - (cutoff t : ℂ) + (cutoff t : ℂ) * (x.val 0 * x.val 1)
lemma rhs_norm (x : S3) (t : I) : ‖rhs x t‖ ≤ 1 := by
  have a (i : Fin 2) : ‖x.val i‖ ≤ 1 := (PiLp.norm_apply_le x.val i).trans_eq
    (mem_sphere_zero_iff_norm.mp x.prop)
  obtain ⟨h,k⟩ := cutoff_bounds t
  unfold rhs
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,← ofReal_one,← ofReal_sub,
    norm_real,norm_real,norm_eq_abs,norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr k), abs_of_nonneg h]
  calc
    _ ≤ 1 - cutoff t + cutoff t * (1 * 1) := by gcongr <;> apply a
    _ = 1 := by ring
lemma rhs_twist (h : H) (x : S3) (t : I) : rhs (twist h x) t = rhs x t := by
  simp only [rhs,twist_left,twist_right]
  rw [show root h * x.val 0 * (root h ^ 2 * x.val 1) =
    root h ^ 3 * (x.val 0 * x.val 1) by ring,root_cube,one_mul]
abbrev Shell := { p : S3 × I × ℂ // p.2.2 ^ 3 = rhs p.1 p.2.1 }
instance compactShell : CompactSpace Shell := by
  apply (isCompact_iff_compactSpace (s := {p : S3 × I × ℂ | p.2.2 ^ 3 = rhs p.1 p.2.1})).mp
  refine (isCompact_univ.prod (isCompact_univ.prod
    (isCompact_closedBall (0 : ℂ) 1))).of_isClosed_subset ?_ ?_
  · apply isClosed_eq
    · fun_prop
    · unfold rhs; (have := FreePlug.cutoff_cont; fun_prop)
  · rintro ⟨x,t,z⟩ hz
    change z ^ 3 = rhs x t at hz
    refine ⟨Set.mem_univ _,Set.mem_univ _,mem_closedBall_zero_iff.mpr ?_⟩
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one (by decide : 3 ≠ 0)).mp
    rw [← norm_pow, hz, one_pow]
    exact rhs_norm x t
lemma s3_eq {x y : S3} (e : x.val 0 = y.val 0) (f : x.val 1 = y.val 1) : x = y := by
  apply Subtype.ext
  ext i
  fin_cases i
  · exact e
  · exact f
lemma twist_cont (h : H) : Continuous (twist h) := by unfold twist; fun_prop
lemma twist_one (x : S3) : twist 1 x = x := by
  apply s3_eq <;> simp [twist_left, twist_right, root_one]
lemma twist_mul (h k : H) (x : S3) : twist (h*k) x = twist h (twist k x) := by
  apply s3_eq <;> simp [twist_left, twist_right, root_mul, mul_pow, mul_assoc]
lemma twist_free (h k : H) (x : S3) (e : twist h x = twist k x) : h = k := by
  apply root_inj
  by_cases a : x.val 0 = 0
  · have b : x.val 1 ≠ 0 := by
      intro c
      have u := (Puncture.sphere_iff _).mp x.prop
      simp [a,c] at u
    apply (starRingEnd ℂ).injective
    rw [root_conj, root_conj]
    exact mul_right_cancel₀ b (congrArg (fun y : S3 => y.val 1) e)
  · exact mul_right_cancel₀ a (congrArg (fun y : S3 => y.val 0) e)
instance shellAction : MulAction H Shell where
  smul h p := ⟨(twist h p.val.1,p.val.2),p.prop.trans (rhs_twist _ _ _).symm⟩
  one_smul _ := Subtype.ext (Prod.ext (twist_one _) rfl)
  mul_smul _ _ _ := Subtype.ext (Prod.ext (twist_mul _ _ _) rfl)
instance shellContinuous : ContinuousConstSMul H Shell where
  continuous_const_smul h :=
    subtype_mk (((twist_cont h).comp continuous_subtypeVal.fst).prodMk
      continuous_subtypeVal.snd) _
instance shellFree : IsCancelSMul H Shell where
  right_cancel' h k p e := twist_free h k p.val.1 (congrArg (fun x : Shell => x.val.1) e)
lemma cube_lift (z : ℂ) (e : z ^ 3 = 1) : ∃ h : H, root h = z := by
  let u : ℂˣ := Units.mk0 z (by intro h; simp [h] at e)
  let w : ↥(rootsOfUnity 3 ℂ) := ⟨u,(mem_rootsOfUnity' _ _).mpr e⟩
  refine ⟨cubeSubgroup.symm w,?_⟩
  exact congrArg (fun v : ↥(rootsOfUnity 3 ℂ) => (v.val : ℂ))
    (cubeSubgroup.apply_symm_apply w)
def label : Fin 3 ≃ ↥H := (Finite.equivFinOfCardEq cardH).symm
def inner (i : Fin 3) : C(S3,Shell) :=
  ⟨fun x => ⟨(x,0,root (label i)),by simp [rhs,root_cube]⟩,by fun_prop⟩
lemma inner_equiv (i : Fin 3) (h : H) (x : S3) : h • inner i x = inner i (twist h x) :=
  rfl
lemma inner_eq_iff (i j : Fin 3) (x y : S3) :
    inner i x = inner j y ↔ i = j ∧ x = y := by
  constructor
  · intro e
    exact ⟨label.injective (root_inj (congrArg (fun p : Shell => p.val.2.2) e)),
      congrArg (fun p : Shell => p.val.1) e⟩
  · rintro ⟨rfl,rfl⟩; rfl
lemma mem_inner_iff (p : Shell) : (∃ i x, inner i x = p) ↔ p.val.2.1 = 0 := by
  constructor
  · rintro ⟨i,x,rfl⟩; rfl
  · intro e
    obtain ⟨h,hh⟩ := cube_lift p.val.2.2 (by simpa [rhs,e] using p.prop)
    refine ⟨label.symm h,p.val.1,Subtype.ext (Prod.ext rfl (Prod.ext e.symm ?_))⟩
    change root (label (label.symm h)) = _
    rw [label.apply_symm_apply,hh]
def sextic (v : V) := ‖v 0‖ ^ 6 + ‖v 1‖ ^ 6
lemma sextic_smul (a : ℂ) (v : V) : sextic (a • v) = ‖a‖ ^ 6 * sextic v := by
  simp [sextic,PiLp.smul_apply,mul_pow,mul_add]
lemma sextic_pos (x : S3) : 0 < sextic x.val := by
  unfold sextic
  by_cases h : x.val 0 = 0
  · have k : x.val 1 ≠ 0 := by
      intro j
      have u := (Puncture.sphere_iff _).mp x.prop
      simp [h,j] at u
    positivity
  · positivity
def factor (x : S3) : ℝ := ((sextic x.val) ^ ((6:ℝ)⁻¹))⁻¹
lemma factor_pos (x : S3) : 0 < factor x := by
  have := sextic_pos x
  unfold factor
  positivity
lemma factor_cont : Continuous factor := by
  unfold factor
  apply Continuous.inv₀
  · apply Continuous.rpow_const
    · unfold sextic; fun_prop
    · intro; right; positivity
  · intro x
    have := sextic_pos x
    exact (Real.rpow_pos_of_pos this _).ne'
lemma factor_pow (x : S3) : factor x ^ 6 * sextic x.val = 1 := by
  have := sextic_pos x
  unfold factor
  rw [inv_pow,← Real.rpow_mul_natCast this.le]
  norm_num [this.ne']
def co (x : S3) : V := (factor x : ℂ) • x.val
lemma coord_cont (j : Fin 2) : Continuous (fun x : S3 => co x j) := by
  have h : Continuous co := (continuous_ofReal.comp factor_cont).smul continuous_subtypeVal
  exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℂ) j).comp h
lemma co_coord (x : S3) (i : Fin 2) : co x i = (factor x : ℂ)*x.val i := rfl
lemma sextic_co (x : S3) : sextic (co x) = 1 := by
  rw [co,sextic_smul,norm_real,norm_eq_abs,abs_of_pos (factor_pos x)]
  exact factor_pow x
lemma norm_co (x : S3) : ‖co x‖ = factor x := by
  rw [co,norm_smul,mem_sphere_zero_iff_norm.mp x.prop,mul_one,norm_real,
    norm_eq_abs,abs_of_pos (factor_pos x)]
lemma co_inj : Injective co := by
  intro x y e
  have h : factor x = factor y := by rw [← norm_co,← norm_co,e]
  unfold co at e
  rw [h] at e
  exact Subtype.ext (smul_right_injective _ (show (factor y : ℂ) ≠ 0 by
    exact_mod_cast (factor_pos y).ne') e)
lemma co_smul (g : G) (x : S3) : co (g • x) = (g.val : ℂ) • co x := by
  have e : factor (g • x) = factor x := by
    change (((sextic ((g.val : ℂ) • x.val)) ^ ((6:ℝ)⁻¹))⁻¹) = _
    rw [sextic_smul,Complex.norm_eq_one_of_mem_rootsOfUnity g.prop,one_pow,one_mul]
    rfl
  unfold co
  rw [e]
  exact smul_comm _ _ _
lemma co_smul_coord (g : G) (x : S3) (i : Fin 2) :
    co (g • x) i = (g.val : ℂ) * co x i := by
  rw [co_smul]; rfl
lemma co_surj (w : V) (e : sextic w = 1) : ∃ x : S3, co x = w := by
  have n : 0 < ‖w‖ := norm_pos_iff.mpr (by intro h; simp [h,sextic] at e)
  let x : S3 := ⟨((‖w‖ : ℂ)⁻¹) • w,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,norm_inv,norm_real,norm_eq_abs,abs_of_pos n,inv_mul_cancel₀ n.ne'])⟩
  have h : ‖w‖ ^ 6 * sextic x.val = 1 := by
    change ‖w‖ ^ 6 * sextic (((‖w‖ : ℂ)⁻¹) • w) = 1
    rw [sextic_smul,e,mul_one,norm_inv,norm_real,norm_eq_abs,abs_of_pos n,
      inv_pow,mul_inv_cancel₀ (by positivity)]
  have g : factor x = ‖w‖ := by
    apply (pow_left_inj₀ (factor_pos x).le n.le (by decide : 6 ≠ 0)).mp
    exact mul_right_cancel₀ (sextic_pos x).ne' ((factor_pow x).trans h.symm)
  refine ⟨x,?_⟩
  rw [co,g]
  exact smul_inv_smul₀ (by exact_mod_cast n.ne') _
lemma cube_ratio (a c : ℂ) (e : a^3 = c^3) : ∃ h : H, a = root h * c := by
  by_cases h : c = 0
  · subst c
    simp at e
    exact ⟨1, by simp [e]⟩
  obtain ⟨k,hk⟩ := cube_lift (a/c) (by rw [div_pow,e,div_self (by positivity)])
  exact ⟨k,by rw [hk,div_mul_cancel₀ _ h]⟩
lemma cube_orbit (a b c d : ℂ)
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
lemma cube_lift_pair (u v z : ℂ) (hz : z^3 = u*v) :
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
lemma cubicPair_cont : Continuous cubicPair := by
  apply subtype_mk
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun x : S3 => co x 0 ^ 3)
    exact (coord_cont 0).pow 3
  · change Continuous (fun x : S3 => (conj (co x 1)) ^ 3)
    exact (coord_cont 1).star.pow 3
def rawOuter (x : S3) : Shell :=
  ⟨(cubicPair x,1,co x 0 * conj (co x 1)),by simp [rhs,mul_pow]; rfl⟩
lemma rawOuter_cont : Continuous rawOuter :=
  subtype_mk (cubicPair_cont.prodMk (continuous_const.prodMk (by
    change Continuous (fun x : S3 => co x 0 * conj (co x 1))
    exact (coord_cont 0).mul (coord_cont 1).star))) _
lemma rawOuter_equiv (g : G) (h : H) (e : root h = (g.val : ℂ)^3) (x : S3) :
    h • rawOuter x = rawOuter (g • x) := by
  apply Subtype.ext
  refine Prod.ext (s3_eq ?_ ?_) (Prod.ext rfl ?_)
  · change root h * (co x 0)^3 = (co (g • x) 0)^3
    rw [e,co_smul_coord,mul_pow]
  · change root h ^ 2 * (conj (co x 1))^3 = (conj (co (g • x) 1))^3
    rw [← root_conj,e,map_pow,co_smul_coord,map_mul,mul_pow]
  · change co x 0 * conj (co x 1) = co (g • x) 0 * conj (co (g • x) 1)
    rw [co_smul_coord,co_smul_coord,map_mul,mul_mul_mul_comm,
      mul_conj,normSq_eq_norm_sq,Complex.norm_eq_one_of_mem_rootsOfUnity g.prop,
      one_pow,ofReal_one,one_mul]
def outer : C(L3,Shell) := by
  refine ⟨Quotient.lift rawOuter ?_,?_⟩
  · intro x y e
    obtain ⟨h,rfl⟩ := (show ∃ h : H, h • y = x from e)
    exact (rawOuter_equiv h.val 1 (root_cube h).symm y).symm.trans (one_smul H _)
  · exact covering3.toIsQuotientMap.continuous_iff.mpr rawOuter_cont
lemma outer_q3 (x : S3) : outer (q3 x) = rawOuter x := rfl
lemma outer_equiv (g : G) (h : H) (e : root h = (g.val : ℂ)^3) (x : L3) :
    h • outer x = outer (rotate g x) := by
  obtain ⟨x,rfl⟩ := covering3.toIsQuotientMap.surjective x
  exact rawOuter_equiv g h e x
lemma outer_inj : Injective outer := by
  intro p q e
  obtain ⟨x,rfl⟩ := covering3.toIsQuotientMap.surjective p
  obtain ⟨y,rfl⟩ := covering3.toIsQuotientMap.surjective q
  obtain ⟨h,u,v⟩ := cube_orbit (co x 0) (co x 1) (co y 0) (co y 1)
    (congrArg (fun p : Shell => p.val.1.val 0) e)
    (congrArg (fun p : Shell => p.val.1.val 1) e)
    (congrArg (fun p : Shell => p.val.2.2) e)
  apply covering3.apply_eq_iff_mem_orbit.mpr
  refine ⟨h,co_inj ?_⟩
  change co (h.val • y) = co x
  ext i
  rw [co_smul_coord]
  fin_cases i
  · exact u.symm
  · exact v.symm
lemma outerEmbedding : IsClosedEmbedding outer := outer.continuous.isClosedEmbedding outer_inj
lemma mem_outer_iff (p : Shell) : p ∈ Set.range outer ↔ p.val.2.1 = 1 := by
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
namespace CapHomology
section
open AlgebraicTopology Simplicial
abbrev V := ModuleCat.{0} ℚ
abbrev Chain := ChainComplex V ℕ
abbrev Q := ModuleCat.of ℚ ℚ
abbrev singular : TopCat.{0} ⥤ Chain := (singularChainComplexFunctor V).obj Q
abbrev chains (X : TopCat.{0}) : Chain := singular.obj X
abbrev chainOf (X : Type) [TopologicalSpace X] := chains (TopCat.of X)
abbrev homologyOf (X : Type) [TopologicalSpace X] := (chainOf X).homology
structure EndVanishing (L : Chain) : Prop where
  h₁ : IsZero (L.homology 1)
  h₂ : IsZero (L.homology 2)
structure Deck {E X : SSet.{0}} (p : E ⟶ X) (G : Type) [Group G] where
  deck : G → (E ⟶ E)
  covers (n : ℕ) : Surjective (p.app (Opposite.op ⦋n⦌))
  fiber {n : ℕ} (a b : E _⦋n⦌) (h : p.app _ a = p.app _ b) :
    ∃ g, (deck g).app _ a = b
  act (g h : G) {n : ℕ} (a : E _⦋n⦌) :
    (deck g).app _ ((deck h).app _ a) = (deck (g*h)).app _ a
  proj (g : G) {n : ℕ} (a : E _⦋n⦌) :
    p.app _ ((deck g).app _ a) = p.app _ a
namespace Deck
variable {E X : SSet.{0}} {p : E ⟶ X} {G : Type} [Group G] [Fintype G]
  (D : Deck p G)
def lift {n : ℕ} (x : X _⦋n⦌) : E _⦋n⦌ := (D.covers n x).choose
omit [Fintype G] in
lemma lift_spec {n : ℕ} (x : X _⦋n⦌) : p.app _ (D.lift x) = x :=
  (D.covers n x).choose_spec
def average (n : ℕ) : (E.chainComplex Q).X n ⟶ (E.chainComplex Q).X n :=
  (Fintype.card G : ℚ)⁻¹ • ∑ g : G, (SSet.chainComplexMap (D.deck g) Q).f n
lemma average_comm (i j : ℕ) :
    D.average i ≫ (E.chainComplex Q).d i j = (E.chainComplex Q).d i j ≫ D.average j := by
  simp only [average, smul_comp, comp_smul, sum_comp,
    Preadditive.comp_sum, HomologicalComplex.Hom.comm]
lemma ι_average {n : ℕ} (x : E _⦋n⦌) :
    E.ιChainComplex x ≫ D.average n =
      (Fintype.card G : ℚ)⁻¹ • ∑ g : G, (E.ιChainComplex (R := Q) ((D.deck g).app _ x)) := by
  simp only [average, comp_smul, Preadditive.comp_sum, SSet.ι_chainComplexMap_f]
lemma same_average {n : ℕ} (x y : E _⦋n⦌) (h : p.app _ x = p.app _ y) :
    E.ιChainComplex x ≫ D.average n = E.ιChainComplex y ≫ D.average n := by
  obtain ⟨g, rfl⟩ := D.fiber x y h
  rw [D.ι_average, D.ι_average]
  simp only [D.act]
  congr 1
  exact (Equiv.sum_comp (Equiv.mulRight g)
    (fun k => E.ιChainComplex (R := Q) ((D.deck k).app _ x))).symm
def transferF (n : ℕ) : (X.chainComplex Q).X n ⟶ (E.chainComplex Q).X n :=
  Sigma.desc (fun x : X _⦋n⦌ => E.ιChainComplex (D.lift x) ≫ D.average n)
lemma ι_transferF {n : ℕ} (x : X _⦋n⦌) :
    X.ιChainComplex x ≫ D.transferF n = E.ιChainComplex (D.lift x) ≫ D.average n :=
  Sigma.ι_comp_desc (f := fun _ : X _⦋n⦌ => Q) _ x
lemma projection_transferF (n : ℕ) :
    (SSet.chainComplexMap p Q).f n ≫ D.transferF n = D.average n := by
  apply SSet.chainComplex_hom_ext
  intro x
  rw [← assoc, SSet.ι_chainComplexMap_f, D.ι_transferF]
  exact D.same_average _ _ (D.lift_spec _)
lemma transferF_projection (n : ℕ) :
    D.transferF n ≫ (SSet.chainComplexMap p Q).f n = 𝟙 _ := by
  apply SSet.chainComplex_hom_ext
  intro x
  rw [← assoc, D.ι_transferF, D.ι_average, smul_comp,
    sum_comp, Category.comp_id]
  simp only [SSet.ι_chainComplexMap_f, D.proj, D.lift_spec, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀]
  exact_mod_cast (Fintype.card_ne_zero (α := G))
def transfer : X.chainComplex Q ⟶ E.chainComplex Q where
  f := D.transferF
  comm' i j _ := by
    have : Epi ((SSet.chainComplexMap p Q).f i) := by
      have e : Epi (D.transferF i ≫ (SSet.chainComplexMap p Q).f i) := by
        rw [D.transferF_projection]
        infer_instance
      exact epi_of_epi (D.transferF i) _
    rw [← cancel_epi ((SSet.chainComplexMap p Q).f i), ← assoc, ← assoc,
      D.projection_transferF, HomologicalComplex.Hom.comm, assoc,
      D.projection_transferF, D.average_comm]
lemma transfer_projection : D.transfer ≫ SSet.chainComplexMap p Q = 𝟙 _ :=
  HomologicalComplex.Hom.ext (funext D.transferF_projection)
include D in
lemma vanishes (n : ℕ) (h : IsZero ((E.chainComplex Q).homology n)) :
    IsZero ((X.chainComplex Q).homology n) := by
  rw [IsZero.iff_id_eq_zero, ← homologyMap_id, ← D.transfer_projection, homologyMap_comp,
    h.eq_zero_of_tgt (homologyMap D.transfer n), zero_comp]
end Deck
section Quotient
lemma simplex_post {E X : TopCat.{0}} (p : E ⟶ X) {n : ℕ}
    (s : TopCat.toSSet.obj E _⦋n⦌) (a : Convexity.StdSimplex ℝ (Fin (n+1))) :
    X.toSSetObjEquiv _ ((TopCat.toSSet.map p).app _ s) a = p (E.toSSetObjEquiv _ s a) :=
  rfl
variable {E X G : Type} [TopologicalSpace E] [TopologicalSpace X] [Group G]
  [MulAction G E] {p : E → X} (c : IsQuotientCoveringMap p G)
def quotientMap : TopCat.of E ⟶ TopCat.of X :=
  ofHom ⟨p, c.toIsQuotientMap.continuous⟩
def quotDeck : Deck (TopCat.toSSet.map (quotientMap c)) G where
  deck g := TopCat.toSSet.map (ofHom ⟨fun a : E => g • a,
    c.toContinuousConstSMul.continuous_const_smul g⟩)
  covers n x := by
    let A := Convexity.StdSimplex ℝ (Fin (n + 1))
    let a : A := arbitrary A
    let e := Convexity.StdSimplex.toOld (Fin (n+1))
    have h := Convexity.StdSimplex.coordinateSet_convex (Fin (n+1))
    have : ContractibleSpace ↥(Convexity.StdSimplex.coordinateSet (Fin (n+1))) := h.contractibleSpace ⟨_,(e a).property⟩
    have : LocallyPathConnectedSpace ↥(Convexity.StdSimplex.coordinateSet (Fin (n+1))) := h.locallyPathConnectedSpace _
    have : ContractibleSpace A := e.contractibleSpace
    have : LocallyPathConnectedSpace A := e.symm.locallyPathConnectedSpace

    let f : C(A, X) := (TopCat.of X).toSSetObjEquiv _ x
    obtain ⟨e, he⟩ := c.toIsQuotientMap.surjective (f a)
    obtain ⟨F, ⟨_, hF⟩, _⟩ := c.isCoveringMap.existsUnique_continuousMap_lifts f a e he
    refine ⟨((TopCat.of E).toSSetObjEquiv _).symm F, ?_⟩
    apply ((TopCat.of X).toSSetObjEquiv _).injective
    apply map_ext
    intro z
    rw [simplex_post, Equiv.apply_symm_apply]
    exact congrFun hF z
  fiber {n} x y h := by
    let a : Convexity.StdSimplex ℝ (Fin (n + 1)) := arbitrary _
    let u := (TopCat.of E).toSSetObjEquiv _ x
    let v := (TopCat.of E).toSSetObjEquiv _ y
    have same : p ∘ u = p ∘ v := by
      funext z
      exact congrArg (fun s => (TopCat.of X).toSSetObjEquiv _ s z) h
    obtain ⟨g, hg⟩ := c.apply_eq_iff_mem_orbit.mp (congrFun same.symm a)
    have eq : (fun z => g • u z) = v := by
      apply c.isCoveringMap.eq_of_comp_eq
        ((c.toContinuousConstSMul.continuous_const_smul g).comp u.continuous)
        v.continuous _ a hg
      exact funext (fun z => (c.map_smul g).trans (congrFun same z))
    refine ⟨g, ((TopCat.of E).toSSetObjEquiv _).injective ?_⟩
    exact map_ext (congrFun eq)
  act g k {n} x := by
    apply ((TopCat.of E).toSSetObjEquiv _).injective
    exact map_ext (fun z => (mul_smul g k ((TopCat.of E).toSSetObjEquiv _ x z)).symm)
  proj g {n} x := by
    apply ((TopCat.of X).toSSetObjEquiv _).injective
    exact map_ext (fun _ => c.map_smul g)
include c in
lemma quot_vanishing [Finite G] (n : ℕ)
    (h : IsZero (homologyOf E n)) :
    IsZero (homologyOf X n) := by
  let := Fintype.ofFinite G
  exact (quotDeck c).vanishes n h
include c in
lemma quot_end [Finite G] (h : EndVanishing (chainOf E)) :
    EndVanishing (chainOf X) :=
  ⟨quot_vanishing c 1 h.h₁, quot_vanishing c 2 h.h₂⟩
end Quotient
end
section
open AlgebraicTopology
open DiskCaps Metric
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
namespace Coefficients
variable {R : Type} [Ring R] (M : ModuleCat.{0} R)
abbrev complex := (singularChainComplexFunctor (ModuleCat R)).obj M
abbrev groups (B : Type) [TopologicalSpace B] := ((complex M).obj (TopCat.of B)).homology
lemma homol_comp (f : C(X,Y)) (g : C(Y,X))
    (h : (g.comp f).Homotopic (idMap X)) (n : ℕ) :
    homologyMap ((complex M).map (ofHom f)) n ≫
      homologyMap ((complex M).map (ofHom g)) n = 𝟙 _ := by
  rw [← homologyMap_comp, ← Functor.map_comp]
  obtain ⟨H⟩ := h
  have HH : TopCat.Homotopy (ofHom f ≫ ofHom g) (𝟙 (TopCat.of X)) := H
  exact (TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor HH M n).trans
    (by change homologyMap ((complex M).map (𝟙 (TopCat.of X))) n = _
        rw [(complex M).map_id, homologyMap_id])
def homologyIso (e : X ≃ₕ Y) (n : ℕ) :
    groups M X n ≅ groups M Y n where
  hom := homologyMap ((complex M).map (ofHom e.toFun)) n
  inv := homologyMap ((complex M).map (ofHom e.invFun)) n
  hom_inv_id := homol_comp M _ _ e.left_inv n
  inv_hom_id := homol_comp M _ _ e.right_inv n
lemma contractibleHomol (A : Type) [TopologicalSpace A] [ContractibleSpace A]
    (n : ℕ) (hn : n ≠ 0) : IsZero (groups M A n) :=
  (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat R) n M (TopCat.of Unit) hn).of_iso
    (homologyIso M (hequiv_unit A).some n)
end Coefficients
export CapHomology.Coefficients (homol_comp contractibleHomol)
abbrev homologyIso (e : X ≃ₕ Y) :=
  CapHomology.Coefficients.homologyIso Q e
end
section
open AlgebraicTopology Simplicial
section HZero
variable {A B : SSet.{0}} (f : A ⟶ B)
def point (x : A _⦋0⦌) : Q ⟶ A.homology Q 0 :=
  (A.chainComplex Q).liftCycles (A.ιChainComplex x) 0 (by simp) (by simp) ≫
    (A.chainComplex Q).homologyπ 0
lemma point_ε (x : A _⦋0⦌) : point x ≫ A.homology₀ε Q = 𝟙 Q := by
  rw [point, assoc]
  exact SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε A Q x
lemma point_map (x : A _⦋0⦌) :
    point x ≫ homologyMap (SSet.chainComplexMap f Q) 0 = point (f.app _ x) := by
  rw [point, assoc, homologyπ_naturality, ← assoc,
    liftCycles_comp_cyclesMap, SSet.ι_chainComplexMap_f]
  rfl
lemma mono_zero_ss (x : A _⦋0⦌) [IsIso (A.homology₀ε Q)] :
    Mono (homologyMap (SSet.chainComplexMap f Q) 0) := by
  have ep : Epi (point x) := by
    have : IsIso (point x ≫ A.homology₀ε Q) := by rw [point_ε]; infer_instance
    have := IsIso.of_isIso_comp_right (point x) (A.homology₀ε Q)
    infer_instance
  have eq : homologyMap (SSet.chainComplexMap f Q) 0 ≫ B.homology₀ε Q =
      A.homology₀ε Q := by
    rw [← cancel_epi (point x), ← assoc, point_map, point_ε, point_ε]
  have : Mono (homologyMap (SSet.chainComplexMap f Q) 0 ≫ B.homology₀ε Q) := by
    rw [eq]
    infer_instance
  exact mono_of_mono _ (B.homology₀ε Q)
lemma mono_zero {U W : TopCat.{0}} (i : U ⟶ W) [PathConnectedSpace U] :
    Mono (homologyMap (singular.map i) 0) := by
  have : IsIso ((TopCat.toSSet.obj U).homology₀ε Q) :=
    inferInstanceAs (IsIso (U.singularHomology₀ε Q))
  exact mono_zero_ss (TopCat.toSSet.map i) (TopCat.toSSetObj₀Equiv.symm (arbitrary U))
end HZero
section
variable {R : Type} [Ring R]
def glueSequence {L W E : ChainComplex (ModuleCat.{0} R) ℕ} (i : L ⟶ W) (j : L ⟶ E) :=
  (IsPushout.of_hasPushout i j).shortComplex
lemma glueExact {L W E : ChainComplex (ModuleCat.{0} R) ℕ} (i : L ⟶ W) (j : L ⟶ E) [Mono i] :
    (glueSequence i j).ShortExact := by
  have s := IsPushout.of_hasPushout i j
  have hm : Mono s.shortComplex.f := by
    change Mono (biprod.lift i (-j))
    have : Mono (biprod.lift i (-j) ≫ biprod.fst) := by rw [biprod.lift_fst]; infer_instance
    exact mono_of_mono _ biprod.fst
  exact ShortComplex.ShortExact.mk' s.exact_shortComplex hm s.epi_shortComplex_g
lemma sumZero {W E : ChainComplex (ModuleCat.{0} R) ℕ} (n : ℕ) (hW : IsZero (W.homology n))
    (hE : IsZero (E.homology n)) : IsZero ((W ⊞ E).homology n) := by
  have := preservesBinaryBiproducts_of_preservesBiproducts (homologyFunctor (ModuleCat R) (.down ℕ) n)
  refine IsZero.of_iso ?_ ((homologyFunctor (ModuleCat R) (.down ℕ) n).mapBiprod W E)
  rw [IsZero.iff_id_eq_zero]
  apply biprod.hom_ext
  · exact hW.eq_of_tgt _ _
  · exact hE.eq_of_tgt _ _
end
lemma push_one {L W E : TopCat.{0}} (i : L ⟶ W) (j : L ⟶ E) [Mono i]
    [PathConnectedSpace L] [ContractibleSpace W] [ContractibleSpace E] :
    IsZero ((pushout (singular.map i) (singular.map j)).homology 1) := by
  have s := glueExact (singular.map i) (singular.map j)
  have z : IsZero ((glueSequence (singular.map i) (singular.map j)).X₂.homology 1) :=
    sumZero 1 (contractibleHomol Q W 1 one_ne_zero) (contractibleHomol Q E 1 one_ne_zero)
  have := s.mono_δ 1 0 rfl z
  have hm := mono_zero i
  apply IsZero.of_mono_eq_zero (s.δ 1 0 rfl)
  have : Mono (homologyMap (glueSequence (singular.map i) (singular.map j)).f 0) := by
    change Mono (homologyMap (biprod.lift (singular.map i) (-singular.map j)) 0)
    have : Mono (homologyMap (biprod.lift (singular.map i) (-singular.map j)) 0 ≫
        homologyMap biprod.fst 0) := by
      rw [← homologyMap_comp, biprod.lift_fst]
      exact hm
    exact mono_of_mono _ (homologyMap biprod.fst 0)
  exact zero_of_comp_mono _ (s.δ_comp 1 0 rfl)
namespace Cuts
variable {X : Type} [TopologicalSpace X] (a b : X)
abbrev puncture := ↥({a}ᶜ : Set X)
abbrev overlap := {z : puncture a // z.val ≠ b}
def into : TopCat.of (puncture a) ⟶ TopCat.of X :=
  ofHom ⟨Subtype.val,continuous_subtypeVal⟩
end Cuts
def contractRight (B D : Type) [TopologicalSpace B] [TopologicalSpace D] [ContractibleSpace D] :
    (B × D) ≃ₕ B :=
  ((ContinuousMap.HomotopyEquiv.refl _).prodCongr
      (hequiv_unit D).some).trans
      (Homeomorph.prodUnique _ Unit).toHomotopyEquiv
namespace SphereCuts
open Cuts Metric
abbrev R (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev unit (E : Type) [NormedAddCommGroup E] := ↥(sphere (0 : E) 1)
def sphereP (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (Cuts.puncture (0:E)) ≃ₕ (unit E) := by
  have : ContractibleSpace (Set.Ioi (0 : ℝ)) :=
    (convex_Ioi (0 : ℝ)).contractibleSpace ⟨1, by simp⟩
  exact (homeomorphUnitSphereProd _).toHomotopyEquiv.trans (contractRight _ _)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ)
  [Fact (finrank ℝ E = n + 1)] (a : unit E)
def chart : puncture a ≃ₜ R n :=
  (Homeomorph.setCongr (stereographic'_source (n := n) a).symm).trans
    ((stereographic' n a).toHomeomorphSourceTarget.trans
      ((Homeomorph.setCongr (stereographic'_target a)).trans (Homeomorph.Set.univ _)))
lemma opposite : -a ≠ a := by
  intro h
  have hh : -(a.val) = a.val := congrArg Subtype.val h
  have hneg : (-1 : ℝ) • a.val = (1 : ℝ) • a.val := by rw [neg_one_smul, one_smul, hh]
  have := smul_left_injective ℝ (ne_zero_of_mem_unit_sphere a) hneg
  norm_num at this
def other : puncture a := ⟨-a, opposite a⟩
lemma chart_zero : chart n a (other a) = 0 := by
  change (OrthonormalBasis.fromOrthogonalSpanSingleton n (ne_zero_of_mem_unit_sphere a)).repr
    (stereographic (norm_eq_of_mem_sphere a) (-a)) = 0
  rw [stereographic_apply_neg, map_zero]
def overlapChart : overlap a (-a) ≃ₜ puncture (0 : R n) :=
  (chart n a).subtype (fun x => by
    change x.val ≠ -a ↔ chart n a x ≠ 0
    rw [← chart_zero n a, (chart n a).injective.ne_iff]
    exact not_congr ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩)
lemma overlapConnected (hn : 1 < n) : PathConnectedSpace (overlap a (-a)) := by
  have : PathConnectedSpace (puncture (0 : R n)) :=
    isPathConnected_iff_pathConnectedSpace.mp
      (isPathConnected_compl_singleton_of_one_lt_rank
        (Module.one_lt_rank_of_one_lt_finrank
          (show 1 < finrank ℝ (R n) by simpa [R] using hn)) 0)
  exact (overlapChart n a).symm.surjective.pathConnectedSpace (overlapChart n a).symm.continuous
def overlapEquiv : (overlap a (-a)) ≃ₕ (unit (R n)) := by
  exact (overlapChart n a).toHomotopyEquiv.trans (sphereP _)
end SphereCuts
open LensTower SphereCuts
end
section
open AlgebraicTopology
open Cuts SphereCuts
lemma euler {A B C D : V} (u : A ⟶ B) (v : B ⟶ C) (w : C ⟶ D)
    [Mono u] [Epi w] [Module.Finite ℚ B] [Module.Finite ℚ C]
    (h : u ≫ v = 0) (k : v ≫ w = 0)
    (ex : (ShortComplex.mk _ _ h).Exact) (ex' : (ShortComplex.mk _ _ k).Exact) :
    finrank ℚ A + finrank ℚ C =
      finrank ℚ B + finrank ℚ D := by
  have e : LinearMap.range u.hom = LinearMap.ker v.hom :=
    (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp ex
  have e' : LinearMap.range v.hom = LinearMap.ker w.hom :=
    (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp ex'
  have a := (LinearEquiv.ofInjective u.hom ((ModuleCat.mono_iff_injective _).mp
    (inferInstanceAs (Mono u)))).finrank_eq
  rw [e] at a
  have b := v.hom.finrank_range_add_finrank_ker
  have c := w.hom.finrank_range_add_finrank_ker
  rw [e'] at b
  rw [LinearMap.range_eq_top.mpr ((ModuleCat.epi_iff_surjective _).mp (inferInstanceAs (Epi w))),
    finrank_top] at c
  omega
def zeroIso (A : TopCat.{0}) [PathConnectedSpace A] : (chains A).homology 0 ≅ Q :=
  by
    let e := asIso (A.singularHomology₀ε Q)
    exact e
def zeroSum (A B : TopCat.{0}) [PathConnectedSpace A] [PathConnectedSpace B] :
    (chains A ⊞ chains B).homology 0 ≅ ModuleCat.of ℚ (ℚ × ℚ) := by
  have := preservesBinaryBiproducts_of_preservesBiproducts (homologyFunctor V (.down ℕ) 0)
  exact (homologyFunctor V (.down ℕ) 0).mapBiprod (chains A) (chains B) ≪≫
    biprod.mapIso (zeroIso A) (zeroIso B) ≪≫ ModuleCat.biprodIsoProd _ _
lemma euler_one {S : ShortComplex Chain} (s : S.ShortExact)
    (z : IsZero (S.X₂.homology 1))
    (b : S.X₁.homology 0 ≅ ModuleCat.of ℚ (ℚ × ℚ))
    (c : S.X₂.homology 0 ≅ ModuleCat.of ℚ (ℚ × ℚ))
    (d : S.X₃.homology 0 ≅ Q) :
    finrank ℚ (S.X₃.homology 1) = 1 := by
  have := s.epi_g
  have := s.mono_δ 1 0 rfl z
  have := epi_homologyMap_of_epi_of_not_rel S.g 0 (by intro j; simp)
  have := Module.Finite.equiv b.toLinearEquiv.symm
  have := Module.Finite.equiv c.toLinearEquiv.symm
  have eq := euler (s.δ 1 0 rfl) (homologyMap S.f 0) (homologyMap S.g 0)
    (s.δ_comp 1 0 rfl) _ (s.homology_exact₁ 1 0 rfl) (s.homology_exact₂ 0)
  rw [b.toLinearEquiv.finrank_eq, c.toLinearEquiv.finrank_eq, d.toLinearEquiv.finrank_eq] at eq
  have : finrank ℚ Q = 1 := Module.finrank_self ℚ
  omega
abbrev ZeroSphere := SphereCuts.unit ℝ
lemma card_two : card ZeroSphere = 2 := by
  change Set.ncard (Metric.sphere (0 : ℝ) 1) = 2
  rw [Real.sphere_eq_pair _ (by norm_num)]
  exact Set.ncard_pair (by norm_num)
def zeroSphereIso : homologyOf ZeroSphere 0 ≅ ModuleCat.of ℚ (ℚ × ℚ) := by
  have : Finite ZeroSphere := Nat.finite_of_card_ne_zero (by rw [card_two]; decide)
  let := Fintype.ofFinite ZeroSphere
  have hcard := (Nat.card_eq_fintype_card.symm.trans card_two)
  have : TotallyDisconnectedSpace (TopCat.of ZeroSphere) :=
    inferInstanceAs (TotallyDisconnectedSpace ZeroSphere)
  let e := singularHomologyFunctorZeroOfTotallyDisconnectedSpace V Q (TopCat.of ZeroSphere)
  let f := biproduct.isoCoproduct (fun _ : ZeroSphere => Q)
  let g := ModuleCat.biproductIsoPi (fun _ : ZeroSphere => Q)
  let h := LinearEquiv.ofFinrankEq (R := ℚ) (ZeroSphere → ℚ) (ℚ × ℚ)
    (by simp [finrank_prod, hcard])
  exact e ≪≫ f.symm ≪≫ g ≪≫ h.toModuleIso
def punctureReal : puncture (0 : R 1) ≃ₜ puncture (0 : ℝ) := by
  let e : R 1 ≃ₜ ℝ := (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans
    (Homeomorph.funUnique (Fin 1) ℝ)
  exact e.subtype (fun x => by
    change x ≠ 0 ↔ e x ≠ 0
    exact (e.injective.ne_iff (x := x) (y := 0)).symm)
def punctureToZeroSphere : (puncture (0 : R 1)) ≃ₕ ZeroSphere := by
  exact punctureReal.toHomotopyEquiv.trans (sphereP _)
abbrev S1 := SphereCuts.unit (R 2)
abbrev S2 := SphereCuts.unit (R 3)
end
end CapHomology
end
open CapHomology (S1)
namespace LensTower
noncomputable section
section TwoCharts
open Set
open Path.Homotopic.Quotient
variable {X : Type*} [TopologicalSpace X]
lemma chartPaths {U : Set X} (hU : IsSimplyConnected U) {x y : X}
    (p q : Path x y) (hp : ∀ t, p t ∈ U) (hq : ∀ t, q t ∈ U) :
    p.Homotopic q := by
  let := hU.simplyConnectedSpace
  let a : U := ⟨x, by simpa using hp 0⟩
  let b : U := ⟨y, by simpa using hp 1⟩
  let r : Path a b :=
    { toFun := fun t => ⟨p t, hp t⟩
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }
  let s : Path a b :=
    { toFun := fun t => ⟨q t, hq t⟩
      source' := Subtype.ext q.source
      target' := Subtype.ext q.target }
  exact (SimplyConnectedSpace.paths_homotopic r s).map
    (⟨Subtype.val, continuous_subtypeVal⟩ : C(↥U, X))
end TwoCharts
end
end LensTower
noncomputable section
namespace PiHandle
open Set Path.Homotopic.Quotient
variable {W X : Type*} [TopologicalSpace W] [TopologicalSpace X]
abbrev incl (U : Set W) : C(↥U, W) := ⟨Subtype.val, continuous_subtypeVal⟩
lemma subdivide {ι : Type*} (U : ι → Set W)
    (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i)
    (P : ∀ {x y : W}, Path.Homotopic.Quotient x y → Prop)
    (hid : ∀ x, P (refl x))
    (hcomp : ∀ {x y z : W} (p : Path.Homotopic.Quotient x y)
      (q : Path.Homotopic.Quotient y z), P p → P q → P (trans p q))
    (hs : ∀ {x y : W} (p : Path x y) (i : ι), (∀ t, p t ∈ U i) → P (mk p))
    {x y : W} (p : Path x y) : P (mk p) := by
  obtain ⟨t, ht0, htm, ⟨N, htN⟩, hstep⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (c := fun i => p ⁻¹' U i)
      (fun i => (ho i).preimage p.continuous)
      (fun a _ => mem_iUnion.mpr (hc (p a)))
  have all (n : ℕ) : P (mk (p.subpath 0 (t n))) := by
    induction n with
    | zero => rw [ht0, Path.subpath_self, mk_refl]; exact hid _
    | succ n ih =>
      obtain ⟨i, hi⟩ := hstep n
      have he : ∀ u, (p.subpath (t n) (t (n+1))) u ∈ U i := by
        intro u
        have hu := mem_range_self (f := p.subpath (t n) (t (n+1))) u
        rw [p.range_subpath_of_le _ _ (htm (Nat.le_succ n))] at hu
        exact image_subset_iff.mpr hi hu
      have htrans : ((p.subpath 0 (t n)).trans (p.subpath (t n) (t (n+1)))).Homotopic
          (p.subpath 0 (t (n+1))) := ⟨Path.Homotopy.subpathTransSubpath _ _ _ _⟩
      rw [← eq.mpr htrans, mk_trans]
      exact hcomp _ _ ih (hs _ i he)
  have hz := all N
  rw [htN N le_rfl, Path.subpath_zero_one] at hz
  have uncast {a b : W} (ha : a = x) (hb : b = y) (h : P (mk (p.cast ha hb))) :
      P (mk p) := by subst a b; exact h
  exact uncast _ _ hz
lemma joined_mem {a b c : W} {p : Path a b} {q : Path b c} {D : Set W}
    (hp : ∀ t, p t ∈ D) (hq : ∀ t, q t ∈ D) : ∀ t, (p.trans q) t ∈ D := by
  rw [← range_subset_iff,Path.trans_range]
  exact union_subset (range_subset_iff.mpr hp) (range_subset_iff.mpr hq)
private def Connector (U V : Set W) {a x : W} (r : Path a x) : Prop :=
  (x ∈ U → ∀ t, r t ∈ U) ∧ (x ∈ V → ∀ t, r t ∈ V)
private lemma connector {U V : Set W} (cov : ∀ x, x ∈ U ∨ x ∈ V)
    (hv : IsSimplyConnected V) (hi : IsPathConnected (U ∩ V)) (x : W) :
    ∃ a ∈ U, ∃ r : Path a x, Connector U V r := by
  by_cases hx : x ∈ U
  · exact ⟨x,hx,Path.refl x,fun h _ => h,fun h _ => h⟩
  obtain ⟨a,ha⟩ := hi.nonempty
  have h := hv.isPathConnected.joinedIn a ha.2 x ((cov x).resolve_left hx)
  exact ⟨a,ha.1,h.somePath,fun h => (hx h).elim,fun _ => h.somePath_mem⟩
lemma incl_surj (U V : Set W) (hu : IsOpen U) (hv : IsOpen V)
    (hcov : ∀ x, x ∈ U ∨ x ∈ V) (hV : IsSimplyConnected V)
    (hUV : IsPathConnected (U ∩ V)) (b : U) :
    Surjective (FundamentalGroup.map (incl U) b) := by
  let P : ∀ {x y : W}, Path.Homotopic.Quotient x y → Prop :=
    fun {x y} p => ∀ {a d : W}, a ∈ U → d ∈ U → ∀ (r : Path a x) (s : Path d y),
      Connector U V r → Connector U V s →
      ∃ q : Path a d, (∀ t, q t ∈ U) ∧ mk q = (trans (mk r) p).trans (symm (mk s))
  let A : Bool → Set W := fun i => if i then U else V
  have ho (i) : IsOpen (A i) := by cases i; exact hv; exact hu
  have hc (x) : ∃ i, x ∈ A i := (hcov x).elim (fun h => ⟨true, h⟩) (fun h => ⟨false, h⟩)
  have step {x y : W} (p : Path x y) (i : Bool) (hp : ∀ t, p t ∈ A i) : P (mk p) := by
    intro a d ha hd r s hr hs
    have hx : x ∈ A i := by simpa using hp 0
    have hy : y ∈ A i := by simpa using hp 1
    have hr' : ∀ t, r t ∈ A i := by cases i; exact hr.2 hx; exact hr.1 hx
    have hs' : ∀ t, s t ∈ A i := by cases i; exact hs.2 hy; exact hs.1 hy
    have ht : ∀ t, ((r.trans p).trans s.symm) t ∈ A i :=
      joined_mem (joined_mem hr' hp) (fun t => hs' _)
    rw [← mk_trans, ← mk_symm, ← mk_trans]
    cases i
    · have ha' : a ∈ V := by simpa [A] using hr' 0
      have hd' : d ∈ V := by simpa [A] using hs' 0
      have j := hUV.joinedIn a ⟨ha, ha'⟩ d ⟨hd, hd'⟩
      exact ⟨j.somePath, fun t => (j.somePath_mem t).1, eq.mpr
        (LensTower.chartPaths hV _ _ (fun t => (j.somePath_mem t).2) ht)⟩
    · exact ⟨_, ht, rfl⟩
  have comp {x y z : W} (p : Path.Homotopic.Quotient x y)
      (q : Path.Homotopic.Quotient y z) (hp : P p) (hq : P q) : P (trans p q) := by
    intro a d ha hd r s hr hs
    obtain ⟨c, hcu, u, hu'⟩ := connector hcov hV hUV y
    obtain ⟨v, hv', ev⟩ := hp ha hcu r u hr hu'
    obtain ⟨w, hw', ew⟩ := hq hcu hd u s hu' hs
    refine ⟨v.trans w,joined_mem hv' hw',?_⟩
    · rw [mk_trans, ev, ew, ← trans_assoc, ← trans_assoc, ← trans_assoc,
          trans_assoc _ (symm (mk u)) (mk u), symm_trans, trans_refl]
  have hid (x : W) : P (refl x) := by
    obtain ⟨i, hi⟩ := hc x
    exact step (Path.refl x) i (fun _ => hi)
  intro γ
  obtain ⟨p, hp⟩ := mk_surjective (FundamentalGroup.toPath γ)
  have h : P (mk p) := subdivide A ho hc P hid comp step p
  have hr : Connector U V (Path.refl b.val) := ⟨fun e _ => e, fun e _ => e⟩
  obtain ⟨q, hq, eq'⟩ := h b.prop b.prop _ _ hr hr
  let q' : Path b b :=
    ⟨⟨fun t => ⟨q t,hq t⟩,q.continuous.subtype_mk _⟩,Subtype.ext q.source,Subtype.ext q.target⟩
  refine ⟨FundamentalGroup.fromPath (mk q'), ?_⟩
  apply congrArg FundamentalGroup.fromPath (a₂ := FundamentalGroup.toPath γ)
  change mk q = FundamentalGroup.toPath γ
  rw [eq', mk_refl, refl_trans]
  exact (trans_refl _).trans hp
lemma equiv_bij (e : X ≃ₕ W) (x : X) :
    Bijective (FundamentalGroup.map e.toFun x) := by
  let F := FundamentalGroupoidFunctor.equivOfHomotopyEquiv e
  have h := F.fullyFaithfulFunctor.map_bijective (FundamentalGroupoid.mk x) (FundamentalGroupoid.mk x)
  refine ⟨fun a b hab => ?_, fun b => ?_⟩
  · exact CategoryTheory.End.ext (h.1 (congrArg CategoryTheory.End.asHom hab))
  · obtain ⟨a, ha⟩ := h.2 b.asHom
    exact ⟨.of a, CategoryTheory.End.ext ha⟩
lemma end_surj (U V : Set W) (hu : IsOpen U) (hv : IsOpen V)
    (hcov : ∀ x, x ∈ U ∨ x ∈ V) (hV : IsSimplyConnected V)
    (hUV : IsPathConnected (U ∩ V)) (e : X ≃ₕ ↥U) (x : X) :
    Surjective (FundamentalGroup.map ((incl U).comp e.toFun) x) := by
  intro γ
  obtain ⟨δ, hδ⟩ := incl_surj U V hu hv hcov hV hUV (e x) γ
  obtain ⟨ε, hε⟩ := (equiv_bij e x).2 δ
  exact ⟨ε, (congrArg FundamentalGroup.fromPath Path.Homotopic.Quotient.map_comp).trans
    ((congrArg (FundamentalGroup.map (incl U) (e x)) hε).trans hδ)⟩
end PiHandle
end
namespace LensTower
noncomputable section
open Set
variable {X : Type*} [TopologicalSpace X]
lemma simplyConnectedOfTwoCharts [PathConnectedSpace X] (U V : Set X)
    (hu : IsOpen U) (hv : IsOpen V) (hcov : ∀ x, x ∈ U ∨ x ∈ V)
    (hU : IsSimplyConnected U) (hV : IsSimplyConnected V)
    (hUV : IsPathConnected (U ∩ V)) : SimplyConnectedSpace X := by
  have trivialOn (A B : Set X) (ha : IsOpen A) (hb : IsOpen B)
      (cov : ∀ x, x ∈ A ∨ x ∈ B) (sa : IsSimplyConnected A) (sb : IsSimplyConnected B)
      (connected : IsPathConnected (A ∩ B)) (x : X) (hx : x ∈ A) :
      Subsingleton (FundamentalGroup X x) := by
    have := sa.simplyConnectedSpace
    exact (PiHandle.incl_surj A B ha hb cov sb connected ⟨x,hx⟩).subsingleton
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨inferInstance,fun x p => ?_⟩
  have : Subsingleton (FundamentalGroup X x) := by
    rcases hcov x with h|h
    · exact trivialOn U V hu hv hcov hU hV hUV x h
    · exact trivialOn V U hv hu (fun y => (hcov y).symm) hV hU (inter_comm U V ▸ hUV) x h
  exact Path.Homotopic.Quotient.eq.mp (congrArg FundamentalGroup.toPath (Subsingleton.elim (FundamentalGroup.fromPath (.mk p)) (FundamentalGroup.fromPath (.refl x))))
open Set Metric
def sphereChart (x : S3) : ↥({x}ᶜ : Set S3) ≃ₜ EuclideanSpace ℝ (Fin 3) := by
  let _ : Fact (finrank ℝ V = 3 + 1) := ⟨dimV⟩
  have h := (stereographic' 3 x).toHomeomorphSourceTarget
  rw [stereographic'_source, stereographic'_target] at h
  exact h.trans (Homeomorph.Set.univ _)
lemma sphereChartSimplyConnected (x : S3) : IsSimplyConnected ({x}ᶜ : Set S3) :=
  (sphereChart x).toHomotopyEquiv.simplyConnectedSpace
lemma sphereOverlap (x y : S3) (hne : x ≠ y) :
    IsPathConnected (({x}ᶜ : Set S3) ∩ {y}ᶜ) := by
  let D : Set S3 := {x}ᶜ
  let a : D := ⟨y, hne.symm⟩
  have hr : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) :=
    Module.one_lt_rank_of_one_lt_finrank (by rw [finrank_euclideanSpace_fin]; decide)
  have h := (sphereChart x).isPathConnected_preimage.mpr
    (isPathConnected_compl_singleton_of_one_lt_rank hr (sphereChart x a))
  have he : Subtype.val '' ((sphereChart x) ⁻¹' ({sphereChart x a}ᶜ)) =
      (({x}ᶜ : Set S3) ∩ {y}ᶜ) := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨w.prop, fun e => hw ?_⟩
      exact congrArg (sphereChart x) (Subtype.ext e)
    · rintro ⟨hz, hzy⟩
      refine ⟨⟨z, hz⟩, fun hza => hzy ?_, rfl⟩
      exact congrArg Subtype.val ((sphereChart x).injective hza)
  rw [← he]
  exact h.image continuous_subtypeVal
scoped instance : SimplyConnectedSpace S3 := by
  obtain ⟨x⟩ := (inferInstance : Nonempty S3)
  have hx := ne_neg_of_mem_unit_sphere ℂ x
  refine simplyConnectedOfTwoCharts {x}ᶜ {-x}ᶜ isClosed_singleton.isOpen_compl
    isClosed_singleton.isOpen_compl ?_ (sphereChartSimplyConnected x)
    (sphereChartSimplyConnected (-x)) (sphereOverlap x (-x) hx)
  intro y
  by_cases h : y = x
  · exact Or.inr (h.symm ▸ hx)
  · exact Or.inl h
end
section
open Set
noncomputable section
lemma uniqueThirdSubgroup (K : Subgroup G) (hk : card K = 3) : K = H := by
  refine Subgroup.eq_of_le_of_card_ge ?_ (by rw [cardH, hk])
  intro g hg
  have h : (⟨g, hg⟩ : K) ^ card K = 1 := pow_card_eq_one'
  rw [hk] at h
  exact (mem_rootsOfUnity 3 g.val).mpr (congrArg (fun k : K => k.val.val) h)
section Lift
variable {E : Type*} [TopologicalSpace E] {p : E → L9}
lemma coverHausdorff {X : Type*} [TopologicalSpace X] [T2Space X]
    {p : E → X} (hp : IsCoveringMap p) : T2Space E := by
  constructor
  intro a b h
  by_cases he : p a = p b
  · exact hp.isSeparatedMap a b he h
  · obtain ⟨U, V, hu, hv, ha, hb, hd⟩ := t2_separation he
    exact ⟨p ⁻¹' U, p ⁻¹' V, hu.preimage hp.continuous, hv.preimage hp.continuous,
      ha, hb, hd.preimage _⟩
lemma sphereLocallyPathConnected : LocallyPathConnectedSpace S3 := by
  let _ : Fact (finrank ℝ V = 3 + 1) := ⟨dimV⟩
  exact ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) S3
def liftKernel (F : C(S3, E)) : Subgroup G where
  carrier := { g | ∀ x : S3, F (g • x) = F x }
  one_mem' := fun x => by rw [one_smul]
  mul_mem' := by
    intro g h hg hh x
    rw [mul_smul, hg, hh]
  inv_mem' := by
    intro g hg x
    simpa using (hg (g⁻¹ • x)).symm
variable (hp : IsCoveringMap p) (F : C(S3, E)) (hF : p ∘ F = q9)
include hp hF
lemma liftKernelIff (g : G) (x : S3) :
    g ∈ liftKernel F ↔ F (g • x) = F x := by
  refine ⟨fun h => h x, fun h => ?_⟩
  have he : p ∘ (fun y => F (g • y)) = p ∘ F := by
    funext y
    exact (congrFun hF (g • y)).trans
      ((covering9.map_smul g).trans (congrFun hF y).symm)
  exact congrFun (hp.eq_of_comp_eq (F.continuous.comp (continuous_const_smul g))
    F.continuous he x h)
lemma liftSurj [ConnectedSpace E] : Surjective F := by
  have := coverHausdorff hp
  have hl : IsLocalHomeomorph (p ∘ F) := hF.symm ▸ covering9.isCoveringMap.isLocalHomeomorph
  have hc : IsClopen (range F) :=
    ⟨(isCompact_range F.continuous).isClosed,
      (hl.of_comp hp.isLocalHomeomorph F.continuous).isOpenMap.isOpen_range⟩
  exact range_eq_univ.mp (hc.eq_univ (range_nonempty F))
lemma liftKernelCoset (x : S3) (g h : G) :
    (g : G ⧸ liftKernel F) = h ↔ F (g • x) = F (h • x) := by
  rw [QuotientGroup.eq_iff_div_mem, liftKernelIff hp F hF _ (h • x),
    ← mul_smul, div_mul_cancel]
def liftFiberEquiv [ConnectedSpace E] (x : S3) :
    (G ⧸ liftKernel F) ≃ (p ⁻¹' {q9 x}) := by
  let f : G → (p ⁻¹' {q9 x}) :=
    fun g => ⟨F (g • x), (congrFun hF (g • x)).trans (covering9.map_smul g)⟩
  let f' : G ⧸ liftKernel F → (p ⁻¹' {q9 x}) :=
    Quotient.lift f (by
      intro g h e
      exact Subtype.ext ((liftKernelCoset hp F hF x g h).mp (Quotient.sound e)))
  refine Equiv.ofBijective f' ⟨?_, ?_⟩
  · intro u v huv
    obtain ⟨g, rfl⟩ := mk_surjective u
    obtain ⟨h, rfl⟩ := mk_surjective v
    exact (liftKernelCoset hp F hF x g h).mpr (congrArg Subtype.val huv)
  · intro e
    obtain ⟨y, hy⟩ := liftSurj hp F hF e.val
    have hxy : q9 y = q9 x :=
      (congrFun hF y).symm.trans ((congrArg p hy).trans e.prop)
    obtain ⟨g, rfl⟩ := covering9.apply_eq_iff_mem_orbit.mp hxy
    exact ⟨(g : G ⧸ liftKernel F), Subtype.ext hy⟩
lemma liftKernel_eq [ConnectedSpace E] (x : S3)
    (hd : card (p ⁻¹' {q9 x}) = 3) : liftKernel F = H := by
  have h := (liftKernel F).card_eq_card_quotient_mul_card_subgroup
  rw [cardG, card_congr (liftFiberEquiv hp F hF x), hd] at h
  apply uniqueThirdSubgroup
  omega
lemma liftEqIff (hK : liftKernel F = H) (x y : S3) :
    F x = F y ↔ q3 x = q3 y := by
  rw [covering3.apply_eq_iff_mem_orbit]
  constructor
  · intro e
    have hxy : q9 x = q9 y :=
      (congrFun hF x).symm.trans ((congrArg p e).trans (congrFun hF y))
    obtain ⟨g, rfl⟩ := covering9.apply_eq_iff_mem_orbit.mp hxy
    have hg := (liftKernelIff hp F hF g y).mpr e
    rw [hK] at hg
    exact ⟨⟨g, hg⟩, rfl⟩
  · rintro ⟨g, rfl⟩
    exact (liftKernelIff hp F hF g.val y).mp (hK.symm ▸ g.prop)
lemma liftDescends [ConnectedSpace E] (hK : liftKernel F = H) :
    ∃ e : L3 ≃ₜ E, e ∘ q3 = F ∧ p ∘ e = project := by
  have := coverHausdorff hp
  let f : L3 → E := Quotient.lift F (by
    intro x y h
    exact (liftEqIff hp F hF hK x y).mpr (Quotient.sound h))
  have hb : Bijective f := by
    constructor
    · intro a b h
      obtain ⟨x, rfl⟩ := covering3.toIsQuotientMap.surjective a
      obtain ⟨y, rfl⟩ := covering3.toIsQuotientMap.surjective b
      exact (liftEqIff hp F hF hK x y).mp h
    · intro a
      obtain ⟨x, hx⟩ := liftSurj hp F hF a
      exact ⟨q3 x, hx⟩
  have hc : Continuous f := covering3.toIsQuotientMap.continuous_iff.mpr F.continuous
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb) hc, rfl, ?_⟩
  funext a
  obtain ⟨x, rfl⟩ := covering3.toIsQuotientMap.surjective a
  exact congrFun hF x
omit hF in
lemma classifyTripleCoverBased [ConnectedSpace E] (x : S3) (a : E) (ha : p a = q9 x)
    (hd : card (p ⁻¹' {q9 x}) = 3) :
    ∃ e : L3 ≃ₜ E, e (q3 x) = a ∧ p ∘ e = project := by
  have := sphereLocallyPathConnected
  obtain ⟨f, ⟨hx, hf⟩, _⟩ := hp.existsUnique_continuousMap_lifts
    ⟨q9, covering9.toIsQuotientMap.continuous⟩ x a ha
  obtain ⟨e, he, he'⟩ := liftDescends hp f hf (liftKernel_eq hp f hf x hd)
  exact ⟨e, (congrFun he x).trans hx, he'⟩
omit hF in
lemma classifyTripleCover [ConnectedSpace E] (hd : ∀ x : L9, card (p ⁻¹' {x}) = 3) :
    ∃ e : L3 ≃ₜ E, p ∘ e = project := by
  obtain ⟨a⟩ := (inferInstance : Nonempty E)
  obtain ⟨x, hx⟩ := covering9.toIsQuotientMap.surjective (p a)
  obtain ⟨e, _, he⟩ := classifyTripleCoverBased hp x a hx.symm (hd _)
  exact ⟨e, he⟩
end Lift
end
noncomputable section
variable {B W E : Type*} [TopologicalSpace B] [TopologicalSpace W] [TopologicalSpace E]
abbrev Pull (i : C(B, W)) (p : E → W) := {z : B × E // i z.1 = p z.2}
namespace Pull
def proj (i : C(B, W)) (p : E → W) : Pull i p → B := fun z => z.val.1
lemma proj_continuous (i : C(B, W)) (p : E → W) : Continuous (proj i p) :=
  continuous_fst.comp continuous_subtypeVal
def fiberEquiv (i : C(B, W)) (p : E → W) (b : B) :
    (proj i p ⁻¹' {b}) ≃ (p ⁻¹' {i b}) where
  toFun z := ⟨z.val.val.2, z.val.prop.symm.trans (congrArg i z.prop)⟩
  invFun e := ⟨⟨(b, e.val), e.prop.symm⟩, rfl⟩
  left_inv z := Subtype.ext (Subtype.ext (Prod.ext z.prop.symm rfl))
  right_inv _ := rfl
lemma covering (i : C(B, W)) {p : E → W} (hp : IsCoveringMap p) :
    IsCoveringMap (proj i p) := by
  intro b
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage («I» := p ⁻¹' {i b})
  obtain ⟨hd, U, hx, hu, _, f, hf⟩ := hp (i b)
  let D := i ⁻¹' U
  let A := proj i p ⁻¹' D
  let e : A → p ⁻¹' U := fun z =>
    ⟨z.val.val.2, by rw [mem_preimage, ← z.val.prop]; exact z.prop⟩
  let j : D → U := fun z => ⟨i z.val, z.prop⟩
  let k : D × (p ⁻¹' {i b}) → p ⁻¹' U := fun w => f.symm (j w.1, w.2)
  have hk (w) : p (k w).val = i w.1.val := by
    rw [← hf]
    simp [k, j]
  have he : Continuous e :=
    (continuous_snd.comp (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _
  have hj : Continuous j := (i.continuous.comp continuous_subtypeVal).subtype_mk _
  have hc : Continuous k :=
    f.symm.continuous.comp ((hj.comp continuous_fst).prodMk continuous_snd)
  refine ⟨hd, D, hx, hu.preimage i.continuous,
    (hu.preimage i.continuous).preimage (proj_continuous i p),
      { toFun := fun z => (⟨z.val.val.1, z.prop⟩, (f (e z)).2)
        invFun := fun w => ⟨⟨(w.1.val, (k w).val), (hk w).symm⟩, w.1.prop⟩
        left_inv := ?_
        right_inv := ?_
        continuous_toFun := ?_
        continuous_invFun := ?_ }, fun _ => rfl⟩
  · intro z
    have hw : j ⟨z.val.val.1, z.prop⟩ = (f (e z)).1 :=
      Subtype.ext (z.val.prop.trans (hf (e z)).symm)
    apply Subtype.ext
    refine Subtype.ext (Prod.ext rfl ?_)
    change (f.symm (j ⟨z.val.val.1, z.prop⟩, (f (e z)).2)).val = (e z).val
    rw [hw, Prod.mk.eta, f.symm_apply_apply]
  · intro w
    refine Prod.ext rfl ?_
    change (f (f.symm (j w.1, w.2))).2 = w.2
    rw [f.apply_symm_apply]
  · exact (((proj_continuous i p).comp continuous_subtypeVal).subtype_mk _).prodMk
      (continuous_snd.comp (f.continuous.comp he))
  · exact (((continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_subtypeVal.comp hc)).subtype_mk _).subtype_mk _
open Path.Homotopic.Quotient
lemma pathClassSurjective [PathConnectedSpace B] (i : C(B, W)) (b : B)
    (hi : Surjective (FundamentalGroup.map i b)) (a : B)
    (δ : Path.Homotopic.Quotient (i b) (i a)) :
    ∃ γ : Path b a, (mk γ).map i = δ := by
  let c := somePath b a
  obtain ⟨α, hα⟩ := hi (.fromPath (δ.trans ((mk c).map i).symm))
  obtain ⟨r, hr⟩ := mk_surjective α.toPath
  refine ⟨r.trans c, ?_⟩
  replace hα : α.toPath.map i = δ.trans ((mk c).map i).symm := congrArg FundamentalGroup.toPath hα
  rw [← mk_map, Path.map_trans, mk_trans, mk_map, mk_map, hr, hα, trans_assoc, symm_trans,
    trans_refl]
lemma joined [PathConnectedSpace B] [PathConnectedSpace E] (i : C(B, W))
    {p : E → W} (hp : IsCoveringMap p) (z w : Pull i p)
    (hi : Surjective (FundamentalGroup.map i z.val.1)) : Joined z w := by
  let d := somePath z.val.2 w.val.2
  let δ := (mk d).map ⟨p, hp.continuous⟩
  obtain ⟨γ, hγ⟩ :=
    pathClassSurjective i z.val.1 hi w.val.1 (δ.cast z.prop w.prop)
  let a : p ⁻¹' {i z.val.1} := ⟨z.val.2, z.prop.symm⟩
  let b : p ⁻¹' {i w.val.1} := ⟨w.val.2, w.prop.symm⟩
  have hmono : hp.monodromy ((mk γ).map i) a = b := by
    apply hp.monodromy_eq_of_map_eq (mk d)
    rw [hγ]
    change δ = (δ.cast z.prop w.prop).cast z.prop.symm w.prop.symm
    rw [Path.Homotopic.Quotient.cast_cast]
    exact (cast_rfl_rfl δ).symm
  let c : C(unitInterval, W) := (γ.map i.continuous).toContinuousMap
  let hc : c 0 = p z.val.2 := (γ.map i.continuous).source.trans z.prop
  let f := hp.liftPath c z.val.2 hc
  have h1 : f 1 = w.val.2 := congrArg Subtype.val hmono
  have h0 : f 0 = z.val.2 := hp.liftPath_zero ..
  have hf (t) : i (γ t) = p (f t) := (congrFun (hp.liftPath_lifts c z.val.2 hc) t).symm
  exact ⟨{ toFun := fun t => ⟨(γ t, f t), hf t⟩
           continuous_toFun := (γ.continuous.prodMk f.continuous).subtype_mk _
           source' := Subtype.ext (Prod.ext γ.source h0)
           target' := Subtype.ext (Prod.ext γ.target h1) }⟩
lemma pathConnected [PathConnectedSpace B] [PathConnectedSpace E] (i : C(B, W))
    {p : E → W} (hp : IsCoveringMap p) (b : B)
    (hi : Surjective (FundamentalGroup.map i b))
    (he : Nonempty (p ⁻¹' {i b})) : PathConnectedSpace (Pull i p) := by
  obtain ⟨a⟩ := he
  let z : Pull i p := ⟨(b, a.val), a.prop.symm⟩
  have h (w : Pull i p) := joined i hp z w hi
  exact ⟨⟨z⟩, fun x y => (h x).symm.trans (h y)⟩
lemma lensRestr [PathConnectedSpace E] (i : C(L9, W))
    {p : E → W} (hp : IsCoveringMap p) (hd : ∀ w, card (p ⁻¹' {w}) = 3)
    (b : L9) (hi : Surjective (FundamentalGroup.map i b)) :
    ∃ e : L3 ≃ₜ Pull i p, proj i p ∘ e = project := by
  have he : Nonempty (p ⁻¹' {i b}) := by
    exact (Nat.card_pos_iff.mp (by rw [hd]; decide : 0 < card (p ⁻¹' {i b}))).1
  have := pathConnected i hp b hi he
  exact classifyTripleCover (covering i hp)
    (fun x => (card_congr (fiberEquiv i p x)).trans (hd _))
end Pull
end
end
end LensTower
noncomputable section
namespace LensTower.Cyclic
open Set Filter
open Path.Homotopic.Quotient
abbrev Deck := Multiplicative (ZMod 3)
variable {W : Type*} [TopologicalSpace W] {b : W}
section
variable {Γ : Type} [CommGroup Γ]
  (χ : FundamentalGroup W b →* Γ)
structure Total (χ : FundamentalGroup W b →* Γ) where
  point : W
  tag : Γ
def pr (z : Total χ) : W := z.point
def fiberEquiv (x : W) : (pr χ ⁻¹' {x}) ≃ Γ where
  toFun z := z.val.tag
  invFun a := ⟨⟨x, a⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨y, a⟩, h⟩
    change y = x at h
    subst y
    rfl
  right_inv _ := rfl
structure Neighborhood (U : Set W) : Prop where
  isPathConnected : IsPathConnected U
  agree : ∀ {x y : W} (p q : Path x y), (∀ t, p t ∈ U) → (∀ t, q t ∈ U) → p.Homotopic q
def LocalCharts (W : Type*) [TopologicalSpace W] : Prop :=
  ∀ x : W, ∃ U : Set W, IsOpen U ∧ x ∈ U ∧ Neighborhood U
variable [PathConnectedSpace W]
def reference (b x : W) : Path.Homotopic.Quotient b x := by
  classical
  exact if h : x = b then (refl b).cast rfl h else mk (somePath b x)
@[simp] lemma reference_self (b : W) : reference b b = refl b := by simp [reference]
def wt {x y : W} (γ : Path.Homotopic.Quotient x y) : Γ :=
  χ (.fromPath (((reference b x).trans γ).trans (reference b y).symm))
lemma wt_trans {x y z : W} (γ : Path.Homotopic.Quotient x y)
    (δ : Path.Homotopic.Quotient y z) : wt χ (γ.trans δ) = wt χ γ * wt χ δ := by
  unfold wt
  rw [mul_comm, ← map_mul, FundamentalGroup.mul_def]
  change χ (FundamentalGroup.fromPath _) = χ (FundamentalGroup.fromPath _)
  congr 2
  simp only [trans_assoc]
  rw [← trans_assoc (reference b y).symm, symm_trans, refl_trans]
lemma wt_refl (x : W) : wt χ (refl x) = 1 := by
  unfold wt
  rw [trans_refl, trans_symm]
  exact map_one χ
lemma wt_loop (γ : Path.Homotopic.Quotient b b) : wt χ γ = χ (.fromPath γ) := by
  unfold wt
  rw [reference_self, refl_trans]
  have h : (refl b).symm = refl b := by
    simpa using symm_trans (refl b)
  rw [h, trans_refl]
instance : TopologicalSpace (Total χ) where
  IsOpen O := ∀ z ∈ O, ∃ U : Set W, IsOpen U ∧ z.point ∈ U ∧
    ∀ y (γ : Path z.point y), (∀ t, γ t ∈ U) → (⟨y, z.tag * wt χ (mk γ)⟩ : Total χ) ∈ O
  isOpen_univ z _ := ⟨univ, isOpen_univ, trivial, fun _ _ _ => trivial⟩
  isOpen_inter O P hO hP z hz := by
    obtain ⟨U, hu, hx, hs⟩ := hO z hz.1
    obtain ⟨V, hv, hy, ht⟩ := hP z hz.2
    exact ⟨U ∩ V, hu.inter hv, ⟨hx, hy⟩, fun y γ hγ =>
      ⟨hs y γ (fun t => (hγ t).1), ht y γ (fun t => (hγ t).2)⟩⟩
  isOpen_sUnion S hS z hz := by
    obtain ⟨O, hO, hz⟩ := mem_sUnion.mp hz
    obtain ⟨U, hu, hx, hs⟩ := hS O hO z hz
    exact ⟨U, hu, hx, fun y γ hγ => mem_sUnion.mpr ⟨O, hO, hs y γ hγ⟩⟩
lemma open_iff (O : Set (Total χ)) : IsOpen O ↔
    ∀ z ∈ O, ∃ U : Set W, IsOpen U ∧ z.point ∈ U ∧
    ∀ y (γ : Path z.point y), (∀ t, γ t ∈ U) → (⟨y, z.tag * wt χ (mk γ)⟩ : Total χ) ∈ O := Iff.rfl
lemma cont_pr : Continuous (pr χ) := by
  constructor
  intro U hu
  rw [open_iff]
  refine fun z hz => ⟨U, hu, hz, fun y γ hγ => ?_⟩
  change y ∈ U
  simpa using hγ 1
section Chart
variable {U : Set W} (hu : IsOpen U) (hU : Neighborhood U) (x : U)
def offset (hU : Neighborhood U) (x y : U) : Γ :=
  wt χ (mk (hU.isPathConnected.joinedIn x.val x.prop y.val y.prop).somePath)
include hU in
lemma offset_trans (y z : U) (γ : Path y.val z.val) (hγ : ∀ t, γ t ∈ U) :
    offset χ hU x z = offset χ hU x y * wt χ (mk γ) := by
  have hy := hU.isPathConnected.joinedIn x.val x.prop y.val y.prop
  have hz := hU.isPathConnected.joinedIn x.val x.prop z.val z.prop
  have h : (hy.somePath.trans γ).Homotopic hz.somePath := by
    apply hU.agree _ _ _ hz.somePath_mem
    exact PiHandle.joined_mem hy.somePath_mem hγ
  unfold offset
  rw [← wt_trans, ← mk_trans]
  exact congrArg (wt χ) (Path.Homotopic.Quotient.eq.mpr h).symm
def label (hU : Neighborhood U) (x : U) (z : pr χ ⁻¹' U) : Γ :=
  z.val.tag / offset χ hU x ⟨z.val.point, z.prop⟩
variable [TopologicalSpace Γ]
include hu in
lemma labelContinuous : Continuous (label χ hU x) := by
  constructor
  intro S _
  let O : Set (Total χ) := {z | ∃ h : pr χ z ∈ U, label χ hU x ⟨z, h⟩ ∈ S}
  have ho : IsOpen O := by
    rw [open_iff]
    rintro z ⟨hz, hs⟩
    refine ⟨U, hu, hz, fun y γ hγ => ?_⟩
    have hy : y ∈ U := by simpa using hγ 1
    refine ⟨hy, ?_⟩
    change z.tag * wt χ (mk γ) / offset χ hU x ⟨y, hy⟩ ∈ S
    rw [offset_trans χ hU x ⟨z.point, hz⟩ ⟨y, hy⟩ γ hγ, mul_div_mul_right_eq_div]
    exact hs
  have he : label χ hU x ⁻¹' S = Subtype.val ⁻¹' O := by
    ext z
    exact ⟨fun h => ⟨z.prop, h⟩, fun ⟨_, h⟩ => h⟩
  rw [he]
  exact ho.preimage continuous_subtypeVal
def fromChart (hU : Neighborhood U) (x : U) (w : U × Γ) : Total χ :=
  ⟨w.1.val, w.2 * offset χ hU x w.1⟩
variable [DiscreteTopology Γ] [LocallyPathConnectedSpace W]
include hu in
lemma fromChartContinuous : Continuous (fromChart χ hU x) := by
  constructor
  intro O hO
  rw [isOpen_iff_mem_nhds]
  intro w hw
  obtain ⟨V, hv, hx, hs⟩ := (open_iff χ O).mp hO _ hw
  let D := pathComponentIn (U ∩ V) w.1.val
  have hop : IsOpen D := (hu.inter hv).pathComponentIn _
  have hmem : w.1.val ∈ D := mem_pathComponentIn_self ⟨w.1.prop, hx⟩
  have h₁ : (fun z : U × Γ => z.1.val) ⁻¹' D ∈ 𝓝 w :=
    (hop.preimage (continuous_subtypeVal.comp continuous_fst)).mem_nhds hmem
  have h₂ : (Prod.snd : U × Γ → Γ) ⁻¹' {w.2} ∈ 𝓝 w :=
    ((isOpen_discrete _).preimage continuous_snd).mem_nhds rfl
  filter_upwards [h₁, h₂] with z hz he
  have h : JoinedIn (U ∩ V) w.1.val z.1.val := hz
  change z.2 = w.2 at he
  change (⟨z.1.val, z.2 * offset χ hU x z.1⟩ : Total χ) ∈ O
  rw [he, offset_trans χ hU x w.1 z.1 h.somePath (fun t => (h.somePath_mem t).1),
    ← mul_assoc]
  exact hs z.1.val h.somePath (fun t => (h.somePath_mem t).2)
def chart (hu : IsOpen U) (hU : Neighborhood U) (x : U) :
    (pr χ ⁻¹' U) ≃ₜ U × Γ where
  toFun z := (⟨z.val.point, z.prop⟩, label χ hU x z)
  invFun w := ⟨fromChart χ hU x w, w.1.prop⟩
  left_inv := by
    rintro ⟨⟨y, a⟩, hy⟩
    simp [fromChart, label]
  right_inv := by
    rintro ⟨y, a⟩
    simp [fromChart, label]
  continuous_toFun :=
    (((cont_pr χ).comp continuous_subtypeVal).subtype_mk _).prodMk
      (labelContinuous χ hu hU x)
  continuous_invFun := (fromChartContinuous χ hu hU x).subtype_mk _
end Chart
lemma coveringOfCharts [TopologicalSpace Γ] [DiscreteTopology Γ]
    [LocallyPathConnectedSpace W] (hW : LocalCharts W) :
    IsCoveringMap (pr χ) := by
  intro x
  obtain ⟨U, hu, hx, hU⟩ := hW x
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage («I» := Γ)
  exact ⟨inferInstance, U, hx, hu, hu.preimage (cont_pr χ),
    chart χ hu hU ⟨x, hx⟩, fun _ => rfl⟩
def tracePath {x y : W} (a : Γ) (γ : Path x y) (t : I) : Total χ :=
  ⟨γ t, a * wt χ (mk (γ.subpath 0 t))⟩
lemma tracePath_zero {x y : W} (a : Γ) (γ : Path x y) :
    tracePath χ a γ 0 = ⟨x, a⟩ := by
  unfold tracePath
  rw [Path.subpath_self, mk_refl, wt_refl, mul_one, γ.source]
lemma wt_cast {x y z w : W} (p : Path x y) (hx : z = x) (hy : w = y) :
    wt χ (mk (p.cast hx hy)) = wt χ (mk p) := by
  subst z w
  rfl
lemma tracePath_one {x y : W} (a : Γ) (γ : Path x y) :
    tracePath χ a γ 1 = ⟨y, a * wt χ (mk γ)⟩ := by
  unfold tracePath
  rw [Path.subpath_zero_one, wt_cast, γ.target]
lemma traceContinuous {x y : W} (a : Γ) (γ : Path x y) :
    Continuous (tracePath χ a γ) := by
  constructor
  intro O hO
  rw [isOpen_iff_mem_nhds]
  intro t ht
  obtain ⟨U, hu, hx, hs⟩ := (open_iff χ O).mp hO _ ht
  have hm : t ∈ γ ⁻¹' U := hx
  filter_upwards [ordConnectedComponent_mem_nhds.mpr ((hu.preimage γ.continuous).mem_nhds hm)]
    with u hu'
  have hsub : Set.uIcc t u ⊆ γ ⁻¹' U := hu'
  have hγ (s : I) : (γ.subpath t u) s ∈ U := by
    have h := mem_range_self (f := γ.subpath t u) s
    rw [Path.range_subpath] at h
    exact image_subset_iff.mpr hsub h
  have hcat : ((γ.subpath 0 t).trans (γ.subpath t u)).Homotopic (γ.subpath 0 u) :=
    ⟨Path.Homotopy.subpathTransSubpath _ _ _ _⟩
  change (⟨γ u, a * wt χ (mk (γ.subpath 0 u))⟩ : Total χ) ∈ O
  rw [← Path.Homotopic.Quotient.eq.mpr hcat, mk_trans, wt_trans, ← mul_assoc]
  exact hs _ (γ.subpath t u) hγ
def lift {x y : W} (a : Γ) (γ : Path x y) :
    Path (⟨x, a⟩ : Total χ) ⟨y, a * wt χ (mk γ)⟩ where
  toFun := tracePath χ a γ
  continuous_toFun := traceContinuous χ a γ
  source' := tracePath_zero χ a γ
  target' := tracePath_one χ a γ
lemma pathConnected (hs : Surjective χ) : PathConnectedSpace (Total χ) := by
  let o : Total χ := ⟨b, 1⟩
  have h (z : Total χ) : Joined o z := by
    obtain ⟨y, a⟩ := z
    let c := somePath b y
    obtain ⟨α, hα⟩ := hs (a / wt χ (mk c))
    obtain ⟨r, hr⟩ := mk_surjective α.toPath
    have he : 1 * wt χ (mk (r.trans c)) = a := by
      rw [one_mul, mk_trans, wt_trans, hr, wt_loop]
      change χ α * wt χ (mk c) = a
      rw [hα, div_mul_cancel]
    exact ⟨(lift χ 1 (r.trans c)).cast rfl (congrArg (Total.mk y) he.symm)⟩
  exact ⟨⟨o⟩, fun x y => (h x).symm.trans (h y)⟩
end
variable (χ : FundamentalGroup W b →* Deck)
lemma degree (x : W) : card (pr χ ⁻¹' {x}) = 3 :=
  (card_congr (fiberEquiv χ x)).trans (Nat.card_zmod 3)
def ChartCondition (W : Type*) [TopologicalSpace W] : Prop :=
  ∀ x : W, ∃ U : Set W, IsOpen U ∧ x ∈ U ∧ IsSimplyConnected U
variable [PathConnectedSpace W]
variable [LocallyPathConnectedSpace W]
lemma covering (hW : ChartCondition W) : IsCoveringMap (pr χ) := by
  apply coveringOfCharts χ
  intro x
  obtain ⟨U,ho,hx,hs⟩ := hW x
  exact ⟨U,ho,hx,hs.isPathConnected,fun _ _ => chartPaths hs _ _⟩
lemma lensRestr (hW : ChartCondition W) (hχ : Surjective χ)
    (i : C(L9, W)) (x : L9) (hi : Surjective (FundamentalGroup.map i x)) :
    ∃ e : L3 ≃ₜ Pull i (pr χ), Pull.proj i (pr χ) ∘ e = project := by
  have := pathConnected χ hχ
  exact Pull.lensRestr i (covering χ hW) (degree χ) x hi
end LensTower.Cyclic
namespace CapHomology
open AlgebraicTopology Simplicial
structure AtMost (A : V) (k : ℕ) : Prop where
  finite : Module.Finite ℚ A
  rank : finrank ℚ A ≤ k
namespace AtMost
variable {A B : V} {m n : ℕ}
lemma quotient (h : AtMost A m) (f : A ⟶ B) [Epi f] : AtMost B m := by
  have := h.finite
  have ep := (ModuleCat.epi_iff_surjective f).mp (inferInstanceAs (Epi f))
  exact ⟨Module.Finite.of_surjective f.hom ep,
    (LinearMap.finrank_le_finrank_of_surjective (f := f.hom) ep).trans h.rank⟩
lemma transport (h : AtMost A m) (e : B ≅ A) : AtMost B m := h.quotient e.inv
lemma sum (h : AtMost A m) (k : AtMost B n) : AtMost (A ⊞ B) (m+n) := by
  have := h.finite
  have := k.finite
  refine AtMost.transport ?_ (ModuleCat.biprodIsoProd A B)
  exact ⟨inferInstanceAs (Module.Finite ℚ (A × B)),
    (finrank_prod (R := ℚ) (M := A) (M' := B)).le.trans (Nat.add_le_add h.rank k.rank)⟩
lemma ofZero (h : IsZero A) : AtMost A 0 := by
  have := ModuleCat.isZero_iff_subsingleton.mp h
  exact ⟨inferInstance,Module.finrank_zero_of_subsingleton.le⟩
lemma zero (h : AtMost A 0) : IsZero A := by
  have := h.finite
  exact ModuleCat.isZero_iff_subsingleton.mpr (Module.finrank_zero_iff.mp (Nat.eq_zero_of_le_zero h.rank))
end AtMost
end CapHomology
end
section
open AlgebraicTopology
open TopCat
variable {K : Type} [Field K] (R : ModuleCat.{0} K)
  {X : TopCat.{0}} (U V : Set X)
noncomputable abbrev traceChains := ((SSet.chainComplexFunctor (ModuleCat K)).obj R)
lemma openCover_iso (hU : IsOpen U) (hV : IsOpen V) (cov : U ∪ V = Set.univ)
    (p : pushout ((traceChains R).map (toSSet.map (ofHom (ContinuousMap.inclusion (Set.inter_subset_left (s := U) (t := V))))))
      ((traceChains R).map (toSSet.map (ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := U) (t := V)))))) ⟶
      (traceChains R).obj (toSSet.obj X))
    (hl : pushout.inl _ _ ≫ p = (traceChains R).map (toSSet.map (ofHom (ContinuousMap.subtypeVal U))))
    (hr : pushout.inr _ _ ≫ p = (traceChains R).map (toSSet.map (ofHom (ContinuousMap.subtypeVal V)))) (n : ℕ) :
    IsIso (homologyMap p n) := by
  let F := traceChains R
  let A := X.smallSingSubcx ![U,V]
  have sq := (isPushout_toSSet_inter_smallSingSubcx U V).map F
  have e : p = sq.isoPushout.inv ≫ F.map A.ι := by
    apply pushout.hom_ext
    · rw [hl, ← assoc, sq.inl_isoPushout_inv, ← F.map_comp]
      rw [toSmallSingSubcx_ι]
    · rw [hr, ← assoc, sq.inr_isoPushout_inv, ← F.map_comp]
      rw [toSmallSingSubcx_ι]
  have : IsIso (homologyMap (F.map A.ι) n) :=
    TauCeti.isIso_homolMap_smallSingChainι R ![U,V] (hU.vecCons hV)
      ((U.iUnion_vecCons_pair V).trans cov) n
  rw [e,homologyMap_comp]
  infer_instance
end
noncomputable section
namespace CapHomology.OpenCover
open AlgebraicTopology Simplicial
variable {X : Type} [TopologicalSpace X] (U V : Set X)
abbrev left : TopCat.of ↥(U ∩ V) ⟶ TopCat.of ↥U :=
  ofHom ⟨fun z => ⟨z.val,z.prop.1⟩,continuous_subtypeVal.subtype_mk _⟩
instance mono_left : Mono (left U V) :=
  (TopCat.mono_iff_injective _).mpr fun _ _ h => Subtype.ext (congrArg (fun z : ↥U => z.val) h)
abbrev right : TopCat.of ↥(U ∩ V) ⟶ TopCat.of ↥V :=
  ofHom ⟨fun z => ⟨z.val,z.prop.2⟩,continuous_subtypeVal.subtype_mk _⟩
abbrev into : TopCat.of ↥U ⟶ TopCat.of X :=
  ofHom ⟨Subtype.val,continuous_subtypeVal⟩
def comparison :
    pushout (singular.map (left U V)) (singular.map (right U V)) ⟶ chainOf X :=
  pushout.desc (singular.map (into U)) (singular.map (into V)) (by
    rw [← singular.map_comp, ← singular.map_comp]
    rfl)
abbrev small := pushout (singular.map (left U V)) (singular.map (right U V))
lemma iso (hU : IsOpen U) (hV : IsOpen V) (cov : U ∪ V = Set.univ) (n : ℕ) :
    IsIso (homologyMap (comparison U V) n) :=
  openCover_iso Q (X := TopCat.of X) U V hU hV cov (comparison U V)
    (pushout.inl_desc _ _ _) (pushout.inr_desc _ _ _) n
lemma epi (hU : IsOpen U) (hV : IsOpen V) (cov : U ∪ V = Set.univ) :
    Epi (homologyMap (comparison U V) 2) := by
  have := iso U V hU hV cov 2
  infer_instance
lemma mono_all (n : ℕ) (hU : IsOpen U) (hV : IsOpen V) (cov : U ∪ V = Set.univ) :
    Mono (homologyMap (comparison U V) n) := by
  have := iso U V hU hV cov n
  infer_instance
variable (hU : IsOpen U) (hV : IsOpen V) (cov : U ∪ V = Set.univ)
include hU hV cov in
lemma epi_all (n : ℕ) : Epi (homologyMap (comparison U V) n) := by
  have := iso U V hU hV cov n
  infer_instance
include hU hV cov in
lemma quasi_cmp : QuasiIso (comparison U V) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact iso U V hU hV cov n
end CapHomology.OpenCover
namespace CapHomology
open AlgebraicTopology Simplicial
namespace Cuts
variable {X : Type} [TopologicalSpace X] (a b : X)
abbrev S (T : Type) [TopologicalSpace T] := TopCat.toSSet.obj (TopCat.of T)
abbrev value {n : ℕ} (z : S X _⦋n⦌) :=
  (TopCat.of X).toSSetObjEquiv _ z
end Cuts
namespace Mesh
abbrev Delta (n : ℕ) := (Convexity.StdSimplex ℝ (Fin (n+1)))
namespace Universal
abbrev simplices (X : TopCat.{0}) := TopCat.toSSet.obj X
abbrev gen {X : TopCat.{0}} {n : ℕ} (z : simplices X _⦋n⦌) : Q ⟶ (chains X).X n :=
  (simplices X).ιChainComplex z
def post {X Y : TopCat.{0}} (f : X ⟶ Y) {n : ℕ}
    (z : simplices X _⦋n⦌) : simplices Y _⦋n⦌ :=
  (TopCat.toSSet.map f).app _ z
lemma gen_map {X Y : TopCat.{0}} (f : X ⟶ Y) {n : ℕ} (z : simplices X _⦋n⦌) :
    gen z ≫ (singular.map f).f n = gen (post f z) :=
  SSet.ι_chainComplexMap_f _ _ _ _ _
lemma gen_ext {X : TopCat.{0}} {n : ℕ} {T : V} {f g : (chains X).X n ⟶ T}
    (h : ∀ z : simplices X _⦋n⦌, gen z ≫ f = gen z ≫ g) : f = g :=
  SSet.chainComplex_hom_ext (X := simplices X) (R := Q) h
end Universal
open SphereCuts Cuts
def circlePole : S1 := ⟨EuclideanSpace.single 0 1, by simp⟩
def twoPole : S2 := ⟨EuclideanSpace.single 0 1, by simp⟩
def threePole : LensTower.S3 := ⟨EuclideanSpace.single 0 1, by simp⟩
section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma cover (a : SphereCuts.unit E) :
    ({a}ᶜ : Set (SphereCuts.unit E)) ∪ {-a}ᶜ = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  by_cases h : x = a
  · exact Or.inr (h.symm ▸ (opposite a).symm : x ≠ -a)
  · exact Or.inl h
def overlapHomeo {X : Type} [TopologicalSpace X] (a b : X) :
    ↥(({a}ᶜ ∩ {b}ᶜ) : Set X) ≃ₜ overlap a b where
  toFun x := ⟨⟨x.val,x.property.1⟩,x.property.2⟩
  invFun x := ⟨x.val.val,x.val.property,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
lemma first (n : ℕ) [Fact (finrank ℝ E = n+1)]
    (a : SphereCuts.unit E) (hn : 1 < n) :
    IsZero (homologyOf (SphereCuts.unit E) 1) := by
  let U := ({a}ᶜ : Set (SphereCuts.unit E))
  let T := ({-a}ᶜ : Set (SphereCuts.unit E))
  have : ContractibleSpace ↥U := (chart n a).contractibleSpace
  have : ContractibleSpace ↥T := (chart n (-a)).contractibleSpace
  have := overlapConnected n a hn
  have : PathConnectedSpace ↥(U ∩ T) := (overlapHomeo a (-a)).symm.surjective.pathConnectedSpace
    (overlapHomeo a (-a)).symm.continuous
  have := OpenCover.iso U T isOpen_compl_singleton isOpen_compl_singleton (cover a) 1
  exact IsZero.of_epi (homologyMap (OpenCover.comparison U T) 1)
    (push_one (OpenCover.left U T) (OpenCover.right U T))
end
def punctureShift {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (k : ℕ) [Fact (finrank ℝ E = k+1)] (a : SphereCuts.unit E)
    (n : ℕ) (hn : n ≠ 0) :
    homologyOf (SphereCuts.unit E) (n+1) ≅
      homologyOf (overlap a (-a)) n := by
  let U := ({a}ᶜ : Set (SphereCuts.unit E))
  let T := ({-a}ᶜ : Set (SphereCuts.unit E))
  have := OpenCover.quasi_cmp U T isOpen_compl_singleton isOpen_compl_singleton (cover a)
  let s := glueExact (singular.map (OpenCover.left U T)) (singular.map (OpenCover.right U T))
  have : ContractibleSpace ↥U := (chart k a).contractibleSpace
  have : ContractibleSpace ↥T := (chart k (-a)).contractibleSpace
  let z (i : ℕ) (hi : i ≠ 0) :=
    sumZero i (contractibleHomol Q ↥U i hi) (contractibleHomol Q ↥T i hi)
  exact (isoOfQuasiIsoAt (OpenCover.comparison U T) (n+1)).symm ≪≫
    s.δIso (n+1) n rfl (z (n+1) (by omega)) (z n hn) ≪≫
    homologyIso (overlapHomeo a (-a)).toHomotopyEquiv n
lemma connectedCircle : PathConnectedSpace S1 :=
  isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere (Module.one_lt_rank_of_one_lt_finrank
      (show 1 < finrank ℝ (R 2) by simp [R])) (0 : R 2) (zero_le_one))
lemma circle_rank :
    finrank ℚ (homologyOf S1 1) = 1 := by
  let a := circlePole
  have : Fact (finrank ℝ (R 2) = 1 + 1) := ⟨by simp [R]⟩
  have := CapHomology.Mesh.connectedCircle
  let s := ({a}ᶜ : Set S1)
  let t := ({-a}ᶜ : Set S1)
  have := OpenCover.quasi_cmp s t isOpen_compl_singleton isOpen_compl_singleton (cover a)
  have ha : ContractibleSpace ↥s := (SphereCuts.chart 1 a).contractibleSpace
  have hb : ContractibleSpace ↥t := (SphereCuts.chart 1 (-a)).contractibleSpace
  let i := overlapHomeo a (-a)
  let e := homologyIso (i.toHomotopyEquiv.trans
    ((overlapChart 1 a).toHomotopyEquiv.trans punctureToZeroSphere)) 0
  rw [← (isoOfQuasiIsoAt (OpenCover.comparison s t) 1).toLinearEquiv.finrank_eq]
  have rank := euler_one (glueExact (singular.map (OpenCover.left s t)) (singular.map (OpenCover.right s t)))
    (sumZero 1 (contractibleHomol Q ↥s 1 one_ne_zero) (contractibleHomol Q ↥t 1 one_ne_zero))
    (e ≪≫ zeroSphereIso) (zeroSum (TopCat.of ↥s) (TopCat.of ↥t)) (isoOfQuasiIsoAt (OpenCover.comparison s t) 0 ≪≫ zeroIso (TopCat.of S1))
  exact rank
lemma circleBound : AtMost (homologyOf S1 1) 1 :=
  ⟨Module.finite_of_finrank_eq_succ circle_rank, circle_rank.le⟩
lemma sphere : EndVanishing (chainOf LensTower.S3) := by
  have : Fact (finrank ℝ LensTower.V = 3 + 1) := ⟨LensTower.dimV⟩
  have : Fact (finrank ℝ (R 3) = 2 + 1) := ⟨by simp [R]⟩
  exact ⟨first 3 threePole (by decide), (first 2 twoPole (by decide)).of_iso
    (punctureShift 3 threePole 1 one_ne_zero ≪≫ homologyIso (overlapEquiv 3 threePole) 1)⟩
open scoped LensTower
lemma lens_three : EndVanishing (chainOf LensTower.L3) :=
  quot_end LensTower.covering3 sphere
lemma lens_nine : EndVanishing (chainOf LensTower.L9) :=
  quot_end LensTower.covering9 sphere
end Mesh
end CapHomology
namespace FreePlug
open Metric LensTower
namespace A2
open Filter
abbrev X := {p : V × ℂ // p.1 ≠ 0 ∧ p.1 0 * p.1 1 = p.2^3 - 1}
abbrev P := CapHomology.Cuts.puncture (0 : V)
abbrev U := CapHomology.Cuts.puncture (0 : ℂ)
abbrev u (x : X) := x.val.1 0
abbrev v (x : X) := x.val.1 1
abbrev z (x : X) := x.val.2
lemma veq {x y : V} (a : x 0 = y 0) (b : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · exact a
  · exact b
lemma xeq {x y : X} (a : u x = u y) (b : v x = v y) (c : z x = z y) : x = y :=
  Subtype.ext (Prod.ext (veq a b) c)
def Q (r : H) (y : ℂ) := y^2 + root r*y + root r^2
lemma Q_factor (r : H) (y : ℂ) : (y - root r) * Q r y = y^3 - 1 := by
  unfold Q
  linear_combination -(root_cube r)
lemma Q_ne (r : H) : Q r (root r) ≠ 0 := by
  have h := Units.ne_zero r.val.val
  rw [show Q r (root r) = 3 * root r ^ 2 by unfold Q; ring]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ h)
def panel (r : H) : Set X := {x | u x ≠ 0 ∨ Q r (z x) ≠ 0}
lemma panel_open (r : H) : IsOpen (panel r) := by
  exact (isOpen_ne_fun (by unfold u; fun_prop) continuous_const).union
    (isOpen_ne_fun (by unfold Q z; fun_prop) continuous_const)
lemma mem_panel (r : H) (x : X) : x ∈ panel r ↔ u x ≠ 0 ∨ z x = root r := by
  constructor
  · rintro (h|h)
    · exact .inl h
    by_cases k : u x = 0
    · right
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp _).resolve_right h
      rw [Q_factor]
      exact (show u x * v x = _ from x.prop.2).symm.trans (by rw [k,zero_mul])
    · exact .inl k
  · rintro (h|h)
    · exact .inl h
    · right; rw [h]; exact Q_ne _
def common : Set X := {x | u x ≠ 0}
lemma intersection {r s : H} (h : r ≠ s) : panel r ∩ panel s = common := by
  ext x
  simp only [Set.mem_inter_iff, mem_panel, common, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a,b⟩ c
    exact h (root_inj ((a.resolve_left (not_not.mpr c)).symm.trans
      (b.resolve_left (not_not.mpr c))))
  · exact fun e => ⟨.inl e,.inl e⟩
def Z (r : H) (y : P) := root r + y.val 0 * y.val 1
def fromPair (r : H) (y : P) : ↥(panel r) := by
  let a := y.val 0
  let b := y.val 1 * Q r (Z r y)
  have h : (!₂[a,b] : V) ≠ 0 := by
    intro e
    have k : y.val 0 = 0 := congrArg (fun f : V => f 0) e
    have l : b = 0 := congrArg (fun f : V => f 1) e
    have j : Z r y = root r := by simp [Z,k]
    exact y.prop (veq k ((mul_eq_zero.mp l).resolve_right (by rw [j]; exact Q_ne _)))
  refine ⟨⟨(!₂[a,b],Z r y),h,?_⟩,?_⟩
  · change y.val 0 * (y.val 1 * Q r (Z r y)) = Z r y ^ 3 - 1
    rw [← Q_factor r, ← mul_assoc]
    congr 1
    unfold Z
    ring
  · rw [mem_panel]
    change y.val 0 ≠ 0 ∨ Z r y = root r
    by_cases e : y.val 0 = 0
    · right; simp [Z,e]
    · exact .inl e
lemma fromPair_cont (r : H) : Continuous (fromPair r) := by
  apply subtype_mk
  apply subtype_mk
  apply Continuous.prodMk
  · apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun y : P => y.val 0)
      fun_prop
    · change Continuous (fun y : P => y.val 1 * Q r (Z r y))
      unfold Q Z
      fun_prop
  · unfold Z
    fun_prop
def w (r : H) (x : X) : ℂ :=
  if u x = 0 then v x / Q r (z x) else (z x - root r)/u x
lemma w_of_Q (r : H) (x : X) (e : Q r (z x) ≠ 0) :
    w r x = v x / Q r (z x) := by
  unfold w
  split
  · rfl
  · rename_i h
    rw [div_eq_div_iff h e,Q_factor,mul_comm (v x)]
    exact x.prop.2.symm
lemma w_cont (r : H) : Continuous (fun x : ↥(panel r) => w r x.val) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rcases x.prop with h|h
  · have c : Continuous (fun p : ↥(panel r) => u p.val) := by unfold u; fun_prop
    have d : Continuous (fun p : ↥(panel r) => z p.val - root r) := by unfold z; fun_prop
    apply (d.continuousAt.div c.continuousAt h).congr_of_eventuallyEq
    filter_upwards [c.continuousAt.eventually_ne h] with y hy
    simp [w,hy]
  · have c : Continuous (fun p : ↥(panel r) => Q r (z p.val)) := by unfold Q z; fun_prop
    have d : Continuous (fun p : ↥(panel r) => v p.val) := by unfold v; fun_prop
    apply (d.continuousAt.div c.continuousAt h).congr_of_eventuallyEq
    filter_upwards [c.continuousAt.eventually_ne h] with y hy
    exact w_of_Q _ _ hy
lemma wu (r : H) (x : ↥(panel r)) : root r + u x.val * w r x.val = z x.val := by
  by_cases h : u x.val = 0
  · rw [h,zero_mul,add_zero]
    exact (((mem_panel _ _).mp x.prop).resolve_left (not_not.mpr h)).symm
  rw [w,ite_eq_right h,mul_div_cancel₀ _ h]
  ring
lemma wv (r : H) (x : ↥(panel r)) : w r x.val * Q r (z x.val) = v x.val := by
  rcases x.prop with h|h
  · apply mul_left_cancel₀ h
    rw [← mul_assoc, show u x.val * w r x.val = z x.val - root r from by
      linear_combination wu r x, Q_factor]
    exact x.val.prop.2.symm
  · rw [w_of_Q _ _ h,div_mul_cancel₀ _ h]
def toPair (r : H) (x : ↥(panel r)) : P :=
  ⟨!₂[u x.val,w r x.val],by
    intro e
    have k : u x.val = 0 := congrArg (fun f : V => f 0) e
    have l : w r x.val = 0 := congrArg (fun f : V => f 1) e
    exact x.val.prop.1 (veq k (by change v x.val = 0; rw [← wv r x,l,zero_mul]))⟩
lemma toPair_cont (r : H) : Continuous (toPair r) := by
  apply subtype_mk
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun x : ↥(panel r) => u x.val)
    unfold u
    fun_prop
  · exact w_cont r
def chart (r : H) : ↥(panel r) ≃ₜ P where
  toFun := toPair r
  invFun := fromPair r
  continuous_toFun := toPair_cont r
  continuous_invFun := fromPair_cont r
  left_inv x := by
    refine Subtype.ext (xeq rfl ?_ (wu r x))
    change w r x.val * Q r (root r + u x.val * w r x.val) = v x.val
    rw [wu,wv]
  right_inv y := by
    refine Subtype.ext (veq rfl ?_)
    change w r (fromPair r y).val = y.val 1
    unfold w
    change (if y.val 0 = 0 then (y.val 1 * Q r (Z r y)) / Q r (Z r y)
      else (Z r y - root r) / y.val 0) = y.val 1
    split
    · rename_i h
      rw [show Z r y = root r by simp [Z,h],mul_div_cancel_right₀ _ (Q_ne r)]
    · rename_i h
      rw [Z,add_sub_cancel_left,mul_div_cancel_left₀ _ h]
end A2
end FreePlug
end
namespace CapHomology
open AlgebraicTopology
lemma rankExact {S : ShortComplex V} {m n : ℕ} (ex : S.Exact)
    (a : AtMost S.X₁ m) (b : AtMost S.X₃ n) : AtMost S.X₂ (m+n) := by
  have h := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp ex
  have := a.finite
  have := b.finite
  have e : Function.Exact S.f.hom S.g.hom.rangeRestrict :=
    LinearMap.exact_iff.mpr (S.g.hom.ker_rangeRestrict.trans h.symm)
  have : Module.Finite ℚ S.X₂ := Module.Finite.of_exact e (by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩)
  refine ⟨this,?_⟩
  rw [← S.g.hom.finrank_range_add_finrank_ker,← h,add_comm]
  exact Nat.add_le_add (S.f.hom.finrank_range_le.trans a.rank)
    (S.g.hom.range.finrank_le.trans b.rank)
abbrev rankAt (W : Type) [TopologicalSpace W] (n k : ℕ) :=
  AtMost (homologyOf W n) k
lemma rankOpen {W : Type} [TopologicalSpace W] (s t : Set W)
    (hs : IsOpen s) (ht : IsOpen t) (hc : s ∪ t = Set.univ)
    {m n k d : ℕ} (a : rankAt ↥s (d+1) m) (b : rankAt ↥t (d+1) n) (c : rankAt ↥(s ∩ t) d k) :
    rankAt W (d+1) (m+n+k) := by
  have := preservesBinaryBiproducts_of_preservesBiproducts (homologyFunctor V (.down ℕ) (d+1))
  let e := (homologyFunctor V (.down ℕ) (d+1)).mapBiprod
    (chainOf ↥s) (chainOf ↥t)
  let p := glueExact (singular.map (OpenCover.left s t)) (singular.map (OpenCover.right s t))
  have ep := OpenCover.epi_all s t hs ht hc (d+1)
  have r := rankExact (p.homology_exact₃ (d+1) d rfl) ((a.sum b).transport e) c
  exact @AtMost.quotient _ _ _ r (homologyMap (OpenCover.comparison s t) (d+1)) ep
def HandleCover (W L : Type) [TopologicalSpace W] [TopologicalSpace L] (k : ℕ) : Prop :=
  ∃ U V : Set W, IsOpen U ∧ IsOpen V ∧ U ∪ V = Set.univ ∧
    Nonempty (↥U ≃ₕ L) ∧
    Nonempty (↥V ≃ₕ (Fin k)) ∧
    Nonempty (↥(U ∩ V : Set W) ≃ₕ (Fin k × S1))
namespace HandleCover
variable {W L A : Type} [TopologicalSpace W] [TopologicalSpace L] [TopologicalSpace A]
  {k : ℕ}
lemma ofEquiv (e : W ≃ₕ L)
    (v : EndVanishing (chainOf L)) : EndVanishing (chainOf W) :=
  ⟨v.h₁.of_iso (homologyIso e 1), v.h₂.of_iso (homologyIso e 2)⟩
lemma disconnected (k : ℕ) : EndVanishing (chainOf (Fin k)) :=
  ⟨isZero_singularHomologyFunctor_of_totallyDisconnectedSpace V 1 Q (TopCat.of (Fin k)) one_ne_zero,
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace V 2 Q (TopCat.of (Fin k)) (by decide)⟩
lemma coverBound {U V : Set W} (hu : IsOpen U) (hv : IsOpen V) (cov : U ∪ V = Set.univ)
    (c : EndVanishing (chainOf ↥U)) (d : EndVanishing (chainOf ↥V))
    (b : rankAt ↥(U ∩ V) 1 k) : rankAt W 2 k := by
  simpa only [Nat.zero_add] using rankOpen U V hu hv cov (AtMost.ofZero c.h₂) (AtMost.ofZero d.h₂) b
lemma handleRank (h : HandleCover W L k) (v : EndVanishing (chainOf L))
    (circles : AtMost (homologyOf (Fin k × S1) 1) k) :
    AtMost (homologyOf W 2) k := by
  obtain ⟨U,V,hU,hV,cov,⟨eu⟩,⟨ev⟩,⟨e⟩⟩ := h
  exact coverBound hU hV cov
    (ofEquiv eu v) (ofEquiv ev (disconnected k)) (circles.transport (homologyIso e 1))
end HandleCover
end CapHomology
noncomputable section
namespace FreePlug
open Metric LensTower
namespace A2
open Filter
open CapHomology
def makeCommon (p : U × ℂ) : ↥common :=
  ⟨⟨(!₂[p.1.val,(p.2^3 - 1)/p.1.val],p.2),
    fun h => p.1.prop (congrArg (fun f : LensTower.V => f 0) h),
    mul_div_cancel₀ _ (show p.1.val ≠ 0 from p.1.prop)⟩, p.1.prop⟩
lemma makeCommon_cont : Continuous makeCommon := by
  apply subtype_mk
  apply subtype_mk
  apply Continuous.prodMk
  · apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_subtypeVal.comp continuous_fst
    · change Continuous (fun p : U × ℂ => (p.2^3 - 1) / p.1.val)
      exact Continuous.div (by fun_prop) (by fun_prop) (fun p => p.1.prop)
  · exact continuous_snd
def commonHomeo : ↥common ≃ₜ U × ℂ where
  toFun x := (⟨u x.val,x.prop⟩,z x.val)
  invFun := makeCommon
  continuous_toFun := by unfold u z; fun_prop
  continuous_invFun := makeCommon_cont
  left_inv x := by
    refine Subtype.ext (xeq rfl ?_ rfl)
    change (z x.val ^ 3 - 1) / u x.val = v x.val
    rw [div_eq_iff (show u x.val ≠ 0 from x.prop),mul_comm]
    exact x.val.prop.2.symm
  right_inv _ := rfl
export CapHomology (contractRight)
export CapHomology.SphereCuts (sphereP)
def punctureC : U ≃ₜ Cuts.puncture (0 : SphereCuts.R 2) := by
  let e := Complex.orthonormalBasisOneI.repr
  exact e.toHomeomorph.subtype (fun x => by
    change x ≠ 0 ↔ e x ≠ 0
    rw [← e.map_zero, e.injective.ne_iff])
def commonCircle : ↥common ≃ₕ S1 :=
  ((commonHomeo.toHomotopyEquiv.trans (contractRight _ _)).trans
    punctureC.toHomotopyEquiv).trans (sphereP _)
lemma panelVanishing (r : H) : EndVanishing (chainOf (↥(panel r))) := by
  exact HandleCover.ofEquiv ((chart r).toHomotopyEquiv.trans (sphereP _)) Mesh.sphere
lemma panels_cover : (panel (label 0) ∪ panel (label 1)) ∪ panel (label 2) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  simp only [Set.mem_union, mem_panel]
  by_cases e : u x = 0
  · have h : z x ^ 3 = 1 := sub_eq_zero.mp (x.prop.2.symm.trans
      (show u x * v x = 0 by rw [e,zero_mul]))
    obtain ⟨r,hr⟩ := cube_lift _ h
    obtain ⟨i,rfl⟩ := label.surjective r
    fin_cases i
    · exact .inl (.inl (.inr hr.symm))
    · exact .inl (.inr (.inr hr.symm))
    · exact .inr (.inr hr.symm)
  · exact .inr (.inl e)
end A2
end FreePlug
namespace FreePlug.A2
open CapHomology
def inside {W : Type} [TopologicalSpace W] {s t : Set W} (h : s ⊆ t) :
    ↥((Subtype.val : ↥t → W) ⁻¹' s) ≃ₜ ↥s where
  toFun x := ⟨x.val.val,x.prop⟩
  invFun x := ⟨⟨x.val,h x.prop⟩,x.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
lemma rankUnion {W : Type} [TopologicalSpace W] (s t : Set W)
    (hs : IsOpen s) (ht : IsOpen t)
    {m n k d : ℕ} (a : rankAt ↥s (d+1) m) (b : rankAt ↥t (d+1) n) (c : rankAt ↥(s ∩ t) d k) :
    rankAt ↥(s ∪ t) (d+1) (m+n+k) := by
  let f := (Subtype.val : ↥(s ∪ t) → W)
  have e : f ⁻¹' s ∪ f ⁻¹' t = Set.univ := Set.eq_univ_of_forall (fun x => x.prop)
  exact rankOpen _ _ (hs.preimage continuous_subtypeVal) (ht.preimage continuous_subtypeVal)
    e (a.transport (homologyIso (inside Set.subset_union_left).toHomotopyEquiv (d+1)))
      (b.transport (homologyIso (inside Set.subset_union_right).toHomotopyEquiv (d+1)))
      (c.transport (homologyIso
        (inside (Set.inter_subset_left.trans Set.subset_union_left)).toHomotopyEquiv d))
lemma affineEstimate {d m k : ℕ}
    (sphere : rankAt LensTower.S3 (d+1) m) (circle : rankAt S1 d k) :
    rankAt X (d+1) (m+m+k+m+k) := by
  have panelRank (r : LensTower.H) : rankAt ↥(panel r) (d+1) m :=
    sphere.transport (homologyIso ((chart r).toHomotopyEquiv.trans (sphereP _)) (d+1))
  have shared := circle.transport (homologyIso commonCircle d)
  have i01 := intersection (label.injective.ne (by decide : (0 : Fin 3) ≠ 1))
  have i02 := intersection (label.injective.ne (by decide : (0 : Fin 3) ≠ 2))
  have i12 := intersection (label.injective.ne (by decide : (1 : Fin 3) ≠ 2))
  have a := rankUnion _ _ (panel_open (label 0)) (panel_open (label 1))
    (panelRank _) (panelRank _) (k := k) (by rw [i01]; exact shared)
  exact rankOpen _ _ ((panel_open _).union (panel_open _)) (panel_open _)
    panels_cover a (panelRank _) (k := k)
    (by rw [Set.union_inter_distrib_right,i02,i12,Set.union_self]; exact shared)
lemma affineBound : rankAt X 2 2 :=
  affineEstimate (AtMost.ofZero Mesh.sphere.h₂) Mesh.circleBound
end FreePlug.A2
namespace FreePlug
section
open Metric LensTower
namespace A2
open Filter
section
open CapHomology
abbrev onHomology {B D : Type} [TopologicalSpace B] [TopologicalSpace D] (f : C(B,D)) :=
  homologyMap (singular.map (ofHom f))
lemma epi {B D : Type} [TopologicalSpace B] [TopologicalSpace D]
    (f : C(B,D)) (g : C(D,B)) (h : (g.comp f).Homotopic (idMap B))
    (n : ℕ) : Epi (onHomology g n) :=
  epi_of_epi_fac (homol_comp CapHomology.Q f g h n)
abbrev Cone := {p : LensTower.V × ℝ × ℂ // p.1 ≠ 0 ∧ 0 ≤ p.2.1 ∧
  p.2.2^3 = (p.2.1 : ℂ) + p.1 0 * p.1 1}
def shiftV (s : I) (x : Cone) := x.val.1 1 - (s.val : ℂ) * conj (x.val.1 0)
def shiftU (s : I) (x : Cone) := x.val.1 0 - (s.val : ℂ) * conj (shiftV s x)
def increment (s : I) (x : Cone) :=
  x.val.2.1 + s.val * (‖x.val.1 0‖ ^ 2 + ‖shiftV s x‖ ^ 2)
lemma shiftEq (s : I) (x : Cone) :
    x.val.2.2 ^ 3 = (increment s x : ℂ) + shiftU s x * shiftV s x := by
  rw [x.prop.2.2,increment,ofReal_add,ofReal_mul,ofReal_add,
    ← normSq_eq_norm_sq,← normSq_eq_norm_sq,← mul_conj,
    ← mul_conj,shiftU,shiftV]
  ring
lemma shiftNe (s : I) (x : Cone) (a : x.val.1 0 = 0) (b : shiftV s x = 0) : False :=
  x.prop.1 (veq a (by simpa [shiftV,a] using b))
def shear (s : I) (x : Cone) : Cone :=
  ⟨(!₂[shiftU s x,shiftV s x],increment s x,x.val.2.2),by
    intro e
    have a : shiftU s x = 0 := congrArg (fun v : LensTower.V => v 0) e
    have b : shiftV s x = 0 := congrArg (fun v : LensTower.V => v 1) e
    exact shiftNe s x (by simpa [shiftU,b] using a) b,
    add_nonneg x.prop.2.1 (mul_nonneg s.prop.1 (by positivity)),shiftEq s x⟩
lemma shear_pos (x : Cone) : 0 < increment 1 x := by
  apply add_pos_of_nonneg_of_pos x.prop.2.1
  apply mul_pos (by exact zero_lt_one)
  by_cases e : x.val.1 0 = 0
  · have := (show shiftV 1 x ≠ 0 from shiftNe 1 x e)
    positivity
  · positivity
lemma shear_cont : Continuous (fun x : I × Cone => shear x.1 x.2) := by
  apply subtype_mk
  apply Continuous.prodMk
  · apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun x : I × Cone => shiftU x.1 x.2)
      unfold shiftU shiftV
      fun_prop
    · change Continuous (fun x : I × Cone => shiftV x.1 x.2)
      unfold shiftV
      fun_prop
  · unfold increment shiftV
    fun_prop
lemma shear_zero (x : Cone) : shear 0 x = x := by
  apply Subtype.ext
  refine Prod.ext (veq ?_ ?_) (Prod.ext ?_ rfl)
  · change shiftU 0 x = _
    simp [shiftU]
  · change shiftV 0 x = _
    simp [shiftV]
  · change increment 0 x = _
    simp [increment]
end
def cbrt (a : ℝ) : ℂ := ↑(a ^ ((3 : ℝ)⁻¹))
lemma cbrt_cont : Continuous cbrt :=
  continuous_ofReal.comp (Real.continuous_rpow_const (by positivity))
lemma cbrt_pow {a : ℝ} (h : 0 ≤ a) : cbrt a ^ 3 = (a : ℂ) := by
  rw [cbrt,← ofReal_pow,← Real.rpow_mul_natCast h]
  norm_num
lemma cbrt_ne {a : ℝ} (h : 0 < a) : cbrt a ≠ 0 := by
  intro e
  have k := cbrt_pow h.le
  rw [e,zero_pow (by decide)] at k
  exact h.ne' (by exact_mod_cast k.symm)
lemma sqrt_ne {a : ℝ} (h : 0 < a) : (sqrt a : ℂ) ≠ 0 :=
  by exact_mod_cast (sqrt_pos.mpr h).ne'
lemma sqrt_pow {a : ℝ} (h : 0 ≤ a) : (sqrt a : ℂ) ^ 2 = (a : ℂ) := by
  rw [← ofReal_pow,sq_sqrt h]
end A2
end
section
open LensTower
def Seams := Fin 3 × S3
instance : TopologicalSpace Seams := inferInstanceAs (TopologicalSpace (Fin 3 × S3))
instance : CompactSpace Seams := inferInstanceAs (CompactSpace (Fin 3 × S3))
instance : T2Space Seams := inferInstanceAs (T2Space (Fin 3 × S3))
instance : MulAction H Seams where
  smul h x := (x.1,twist h x.2)
  one_smul x := Prod.ext rfl (twist_one x.2)
  mul_smul h k x := Prod.ext rfl (twist_mul h k x.2)
instance : ContinuousConstSMul H Seams where
  continuous_const_smul h := continuous_fst.prodMk ((twist_cont h).comp continuous_snd)
instance : IsCancelSMul H Seams where
  right_cancel' h k x e := twist_free h k x.2 (congrArg Prod.snd e)
def seams {X : Type} [TopologicalSpace X] (m : Fin 3 → C(S3,X)) : C(Seams,X) :=
  ⟨fun x => m x.1 x.2,continuous_prod_of_discrete_left.mpr fun i => (m i).continuous⟩
end
section
open Metric LensTower
def height (p : Shell) : I := p.val.2.1
lemma height_cont : Continuous height := by unfold height; fun_prop
lemma height_outer (x : L3) : height (outer x) = 1 :=
  (mem_outer_iff _).mp ⟨_,rfl⟩
def contracted : C(I,I) :=
  ⟨fun t => ⟨t.val / 3, by constructor <;> linarith [t.prop.1,t.prop.2]⟩,by fun_prop⟩
def reflected : C(I,I) :=
  ⟨fun t => ⟨1 - t.val / 3, by constructor <;> linarith [t.prop.1,t.prop.2]⟩,by fun_prop⟩
lemma cutoff_contracted (t : I) : cutoff (contracted t) = 0 := by
  change min 1 (max 0 (3*(t.val / 3) - 1)) = (0 : ℝ)
  rw [max_eq_left (by linarith [t.prop.2]),min_eq_right zero_le_one]
lemma cutoff_reflected (t : I) : cutoff (reflected t) = 1 := by
  change min 1 (max 0 (3*(1-t.val / 3) - 1)) = (1 : ℝ)
  exact min_eq_left (le_max_of_le_right (by linarith [t.prop.2]))
def slide (x : Shell) (t : I) (e : cutoff t = cutoff (height x)) : Shell :=
  ⟨(x.val.1,t,x.val.2.2),by
    change x.val.2.2 ^ 3 = rhs x.val.1 t
    rw [x.prop,rhs,rhs,e]
    rfl⟩
lemma slide_eq {x y : Shell} {s t : I} {a : cutoff s = cutoff (height x)}
    {b : cutoff t = cutoff (height y)} (k : height x = height y)
    (e : slide x s a = slide y t b) : x = y ∧ s = t :=
  ⟨Subtype.ext (Prod.ext (by have h' := (congrArg (fun z : Shell => z.val.1) e); exact h')
    (Prod.ext k (by have h' := (congrArg (fun z : Shell => z.val.2.2) e); exact h'))),congrArg height e⟩
def innerCollar : C(Seams × I,Shell) :=
  ⟨fun x => slide (seams inner x.1) (contracted x.2)
    ((cutoff_contracted _).trans cutoff_zero.symm),by
    unfold slide
    fun_prop⟩
def outerCollar : C(L3 × I,Shell) :=
  ⟨fun x => slide (outer x.1) (reflected x.2)
    (by rw [cutoff_reflected,height_outer,cutoff_one]),by
    unfold slide
    fun_prop⟩
lemma innerCollar_zero (x : Seams) : innerCollar (x,0) = seams inner x := by
  apply Subtype.ext
  refine Prod.ext rfl (Prod.ext (Subtype.ext ?_) rfl)
  change (0:ℝ)/3 = 0
  norm_num
lemma outerCollar_zero (x : L3) : outerCollar (x,0) = outer x := by
  apply Subtype.ext
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  change reflected 0 = height (outer x)
  rw [height_outer]
  exact Subtype.ext (show 1 - (0:ℝ)/3 = 1 by norm_num)
lemma outerCollar_equiv (g : G) (h : H) (e : root h = (g.val : ℂ)^3) (x : L3) (t : I) :
    h • outerCollar (x,t) = outerCollar (rotate g x,t) := by
  have a := outer_equiv g h e x
  exact Subtype.ext (Prod.ext (by have h' := (congrArg (fun p : Shell => p.val.1) a); exact h')
    (Prod.ext rfl (by have h' := (congrArg (fun p : Shell => p.val.2.2) a); exact h')))
lemma innerCollar_closed : IsClosedEmbedding innerCollar := by
  apply innerCollar.continuous.isClosedEmbedding
  rintro ⟨⟨i,x⟩,s⟩ ⟨⟨j,y⟩,t⟩ e
  unfold innerCollar at e
  change slide (inner i x) (contracted s) ((cutoff_contracted _).trans cutoff_zero.symm) =
    slide (inner j y) (contracted t) ((cutoff_contracted _).trans cutoff_zero.symm) at e
  obtain ⟨f,k⟩ := slide_eq (x := inner i x) (y := inner j y) rfl e
  obtain ⟨rfl,rfl⟩ := (inner_eq_iff _ _ _ _).mp f
  refine Prod.ext rfl (Subtype.ext ?_)
  have := congrArg Subtype.val k
  change s.val / 3 = t.val / 3 at this
  linarith
lemma outerCollar_closed : IsClosedEmbedding outerCollar := by
  apply outerCollar.continuous.isClosedEmbedding
  rintro ⟨x,s⟩ ⟨y,t⟩ e
  change slide (outer x) (reflected s) (by rw [cutoff_reflected,height_outer,cutoff_one]) =
    slide (outer y) (reflected t) (by rw [cutoff_reflected,height_outer,cutoff_one]) at e
  obtain ⟨f,k⟩ := slide_eq ((height_outer x).trans (height_outer y).symm) e
  refine Prod.ext (outer_inj f) (Subtype.ext ?_)
  have := congrArg Subtype.val k
  change 1 - s.val / 3 = 1 - t.val / 3 at this
  linarith
lemma innerCollar_iff (p : Shell) : (∃ x t, t ≠ 1 ∧ innerCollar (x,t) = p) ↔
    (height p).val < 1/3 := by
  constructor
  · rintro ⟨x,t,h,rfl⟩
    change t.val/3 < 1/3
    have : t.val < 1 := lt_of_le_of_ne t.prop.2 (fun e => h (Subtype.ext e))
    linarith
  · intro e
    let t : I := ⟨3*(height p).val, by constructor <;> linarith [(height p).prop.1]⟩
    have h : contracted t = height p := Subtype.ext (show 3*(height p).val / 3 = _ by ring)
    let q := slide p 0 (by rw [← h,cutoff_contracted,cutoff_zero])
    obtain ⟨i,x,eq⟩ := (mem_inner_iff q).mpr rfl
    refine ⟨(i,x),t,?_,?_⟩
    · intro g
      have k : 3*(height p).val = 1 := congrArg Subtype.val g
      linarith
    · have hx := congrArg (fun z : Shell => z.val.1) eq
      have hz := congrArg (fun z : Shell => z.val.2.2) eq
      exact Subtype.ext (Prod.ext hx (Prod.ext h hz))
lemma outerCollar_iff (p : Shell) : (∃ x t, t ≠ 1 ∧ outerCollar (x,t) = p) ↔
    2/3 < (height p).val := by
  constructor
  · rintro ⟨x,t,h,rfl⟩
    change 2/3 < 1-t.val/3
    have : t.val < 1 := lt_of_le_of_ne t.prop.2 (fun e => h (Subtype.ext e))
    linarith
  · intro e
    let t : I := ⟨3*(1-(height p).val), by constructor <;> linarith [(height p).prop.2]⟩
    have h : reflected t = height p := Subtype.ext (show 1-3*(1-(height p).val) / 3 = _ by ring)
    let q := slide p 1 (by rw [← h,cutoff_reflected,cutoff_one])
    obtain ⟨x,eq⟩ := (mem_outer_iff q).mpr rfl
    refine ⟨x,t,?_,?_⟩
    · intro g
      have k : 3*(1-(height p).val) = 1 := congrArg Subtype.val g
      linarith
    · have hx := congrArg (fun z : Shell => z.val.1) eq
      have hz := congrArg (fun z : Shell => z.val.2.2) eq
      exact Subtype.ext (Prod.ext hx (Prod.ext h hz))
lemma innerCollar_open : IsOpen {p : Shell | ∃ x t, t ≠ 1 ∧ innerCollar (x,t) = p} := by
  simp_rw [innerCollar_iff]
  exact isOpen_lt (continuous_subtypeVal.comp height_cont) continuous_const
lemma outerCollar_open : IsOpen {p : Shell | ∃ x t, t ≠ 1 ∧ outerCollar (x,t) = p} := by
  simp_rw [outerCollar_iff]
  exact isOpen_lt continuous_const (continuous_subtypeVal.comp height_cont)
namespace A2
open Filter
def F (x : S3) (a : ℝ) := 1 - (a : ℂ) + (a : ℂ) * (x.val 0*x.val 1)
abbrev Bare := {p : S3 × I × ℂ // p.2.2 ^ 3 = F p.1 p.2.1.val}
abbrev Lower := {p : Bare // 0 < p.val.2.1.val}
def bareMap : C(Shell,Bare) :=
  ⟨fun p => ⟨(p.val.1,⟨cutoff (height p),cutoff_bounds _⟩,p.val.2.2),p.prop⟩,by (have := FreePlug.cutoff_cont; have := FreePlug.height_cont; fun_prop)⟩
def sectionTime (t : I) : I := ⟨(t.val + 1)/3,by
  constructor <;> linarith [t.prop.1,t.prop.2]⟩
lemma section_cutoff (t : I) : cutoff (sectionTime t) = t.val := by
  change min 1 (max 0 (3*((t.val+1)/3)-1)) = t.val
  rw [show 3*((t.val+1)/3)-1 = t.val by ring,max_eq_right t.prop.1,min_eq_right t.prop.2]
def bareSection : C(Bare,Shell) :=
  ⟨fun p => ⟨(p.val.1,sectionTime p.val.2.1,p.val.2.2),by
    change p.val.2.2 ^ 3 = F p.val.1 (cutoff (sectionTime p.val.2.1))
    rw [section_cutoff]; exact p.prop⟩,by unfold sectionTime; fun_prop⟩
def shrinkTime (s t : I) : I := ⟨(1-s.val)*t.val + s.val*((cutoff t+1)/3),by
  obtain ⟨a,b⟩ := cutoff_bounds t
  constructor
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr s.prop.2) t.prop.1)
      (mul_nonneg s.prop.1 (by positivity))
  · nlinarith [mul_nonneg (sub_nonneg.mpr s.prop.2) (sub_nonneg.mpr t.prop.2),
      mul_le_mul_of_nonneg_left b s.prop.1,s.prop.1]⟩
lemma cutoff_shrink (s t : I) : cutoff (shrinkTime s t) = cutoff t := by
  change min 1 (max 0 (3*((1-s.val)*t.val + s.val*((cutoff t+1)/3))-1)) = cutoff t
  by_cases h : 3*t.val-1 ≤ 0
  · have e : cutoff t = 0 := by unfold cutoff; rw [max_eq_left h,min_eq_right zero_le_one]
    rw [e,max_eq_left (by nlinarith [mul_nonneg (sub_nonneg.mpr s.prop.2) (neg_nonneg.mpr h)]),
      min_eq_right zero_le_one]
  by_cases k : 1 ≤ 3*t.val-1
  · have e : cutoff t = 1 := min_eq_left (le_max_of_le_right k)
    rw [e]
    exact min_eq_left (le_max_of_le_right (by
      nlinarith [mul_nonneg (sub_nonneg.mpr s.prop.2) (sub_nonneg.mpr k)]))
  have e : cutoff t = 3*t.val-1 := by
    unfold cutoff
    rw [max_eq_right (by linarith),min_eq_right (by linarith)]
  rw [e,show 3*((1-s.val)*t.val + s.val*((3*t.val-1+1)/3))-1 = 3*t.val-1 by ring]
  exact e
lemma bareEpi (n : ℕ) : Epi (onHomology bareSection n) := by
  refine epi bareMap bareSection (Homotopic.symm ⟨?_⟩) n
  exact { toFun := fun x => slide x.2 (shrinkTime x.1 (height x.2)) (cutoff_shrink _ _)
          continuous_toFun := by unfold slide shrinkTime; (have := FreePlug.height_cont; have := FreePlug.cutoff_cont; fun_prop)
          map_zero_left := fun x => by
            refine Subtype.ext (Prod.ext rfl (Prod.ext (Subtype.ext ?_) rfl))
            change (1-(0:ℝ))*(height x).val + 0*_ = (height x).val
            ring
          map_one_left := fun x => by
            refine Subtype.ext (Prod.ext rfl (Prod.ext (Subtype.ext ?_) rfl))
            change (1-(1:ℝ))*(height x).val + 1*((cutoff (height x)+1)/3) = (cutoff (height x)+1)/3
            ring }
def frac (x : S3) (t : I) := F x (min t.val (1/4))
lemma frac_slit (x : S3) (t : I) : frac x t ∈ Complex.slitPlane := by
  have a (i : Fin 2) : ‖x.val i‖ ≤ 1 := (PiLp.norm_apply_le x.val i).trans_eq
    (mem_sphere_zero_iff_norm.mp x.prop)
  have l : -1 ≤ (x.val 0 * x.val 1).re := by
    have b : ‖x.val 0 * x.val 1‖ ≤ 1 := by
      rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (a 0)).trans (a 1)
    exact (abs_le.mp ((Complex.abs_re_le_norm _).trans b)).1
  apply Complex.mem_slitPlane_iff.mpr
  left
  simp only [frac,F,Complex.add_re,Complex.sub_re,Complex.one_re,Complex.ofReal_re,
    Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero]
  have n : 0 ≤ min t.val (1/4) := le_min t.prop.1 (by norm_num)
  rw [Complex.mul_re] at l
  nlinarith [mul_le_mul_of_nonneg_left l n, min_le_right t.val (1/4)]
def branch (x : S3) (t : I) := frac x t ^ ((3 : ℂ)⁻¹)
lemma branch_cont : Continuous (fun p : S3 × I => branch p.1 p.2) := by
  unfold branch
  exact Continuous.cpow (by unfold frac F; fun_prop) continuous_const (fun _ => frac_slit _ _)
lemma branch_ne (x : S3) (t : I) : branch x t ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero (frac_slit _ _)))
lemma branch_pow (x : S3) (t : I) : (branch x t)^3 = frac x t := by
  rw [branch,← Complex.cpow_mul_nat]
  norm_num
def raised (s t : I) : I :=
  ⟨max t.val (s.val/4), le_max_of_le_left t.prop.1, max_le t.prop.2 (by linarith [s.prop.2])⟩
def raiseZ (s : I) (p : Bare) :=
  p.val.2.2 * (branch p.val.1 (raised s p.val.2.1) / branch p.val.1 p.val.2.1)
lemma raiseEq (s : I) (p : Bare) :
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
lemma raise_cont : Continuous (fun x : I × Bare => raiseP x.1 x.2) := by
  have a : Continuous (fun p : I × Bare => p.2.val.1) := continuous_snd.subtypeVal.fst
  have b : Continuous (fun p : I × Bare => p.2.val.2.1) := continuous_snd.subtypeVal.snd.fst
  have c : Continuous (fun p : I × Bare => raised p.1 p.2.val.2.1) := by
    unfold raised
    fun_prop
  have d := branch_cont.comp (a.prodMk c)
  have e := branch_cont.comp (a.prodMk b)
  exact (a.prodMk (c.prodMk (continuous_snd.subtypeVal.snd.snd.mul
    (d.div e (fun p => branch_ne p.2.val.1 p.2.val.2.1))))).subtype_mk _

lemma raise_zero (p : Bare) : raiseP 0 p = p := by
  have h : raised 0 p.val.2.1 = p.val.2.1 := Subtype.ext (max_eq_left
    (show (0:ℝ)/4 ≤ p.val.2.1.val by linarith [p.val.2.1.prop.1]))
  refine Subtype.ext (Prod.ext rfl (Prod.ext h ?_))
  change raiseZ 0 p = p.val.2.2
  rw [raiseZ,h,div_self (branch_ne _ _),mul_one]
def injectLower : C(Lower,Bare) := ⟨Subtype.val,continuous_subtypeVal⟩
lemma lowerEpi (n : ℕ) : Epi (onHomology injectLower n) := by
  have h (p : Bare) : 0 < (raiseP 1 p).val.2.1.val :=
    lt_of_lt_of_le (show 0 < (1:ℝ)/4 by norm_num) (le_max_right _ _)
  let f : C(Bare,Lower) := ⟨fun p => ⟨raiseP 1 p,h p⟩,
    subtype_mk (raise_cont.comp (continuous_const.prodMk continuous_id)) _⟩
  refine epi f injectLower (Homotopic.symm ⟨?_⟩) n
  exact { toFun := fun x => raiseP x.1 x.2
          continuous_toFun := raise_cont
          map_zero_left := raise_zero
          map_one_left := fun _ => rfl }
abbrev timeP (x : Lower) := x.val.val.2.1.val
abbrev dirP (x : Lower) := x.val.val.1
abbrev valP (x : Lower) := x.val.val.2.2
def liftPoint (x : Lower) : Cone := by
  have h : 0 < timeP x := x.prop
  refine ⟨((sqrt (timeP x) : ℂ) • (dirP x).val,1 - timeP x,valP x),
    smul_ne_zero (sqrt_ne h) (norm_ne_zero_iff.mp (by
      rw [mem_sphere_zero_iff_norm.mp (dirP x).prop]
      exact one_ne_zero)),sub_nonneg.mpr x.val.val.2.1.prop.2,?_⟩
  change valP x ^ 3 = ((1-timeP x : ℝ):ℂ) +
    ((sqrt (timeP x) : ℂ) * (dirP x).val 0) *
      ((sqrt (timeP x) : ℂ) * (dirP x).val 1)
  rw [mul_mul_mul_comm (sqrt (timeP x) : ℂ) ((dirP x).val 0),
    ← sq,sqrt_pow h.le,ofReal_sub,ofReal_one]
  exact x.val.prop
lemma lift_cont : Continuous liftPoint := by
  apply subtype_mk
  unfold timeP dirP valP
  fun_prop
def total (p : Cone) : ℝ := ‖p.val.1‖^2 + p.val.2.1
lemma total_cont : Continuous total := by unfold total; fun_prop
lemma cone_norm_pos (p : Cone) : 0 < ‖p.val.1‖ := norm_pos_iff.mpr p.prop.1
lemma total_pos (p : Cone) : 0 < total p :=
  add_pos_of_pos_of_nonneg (pow_pos (cone_norm_pos p) _) p.prop.2.1
lemma cone_norm_ne (p : Cone) : (‖p.val.1‖ : ℂ) ≠ 0 :=
  by exact_mod_cast (cone_norm_pos p).ne'
def direction (p : Cone) : S3 :=
  ⟨(‖p.val.1‖ : ℂ)⁻¹ • p.val.1,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,norm_inv,norm_real,norm_eq_abs,abs_of_pos (cone_norm_pos p),
      inv_mul_cancel₀ (cone_norm_pos p).ne'])⟩
lemma dir_cont : Continuous direction := by
  apply subtype_mk
  exact (Continuous.inv₀ (by fun_prop) cone_norm_ne).smul (by fun_prop)
def fraction (p : Cone) : I :=
  ⟨‖p.val.1‖^2 / total p,
    div_nonneg (sq_nonneg _) (total_pos p).le,
    (div_le_one (total_pos p)).mpr (le_add_of_nonneg_right p.prop.2.1)⟩
lemma fraction_cont : Continuous fraction := by
  apply subtype_mk
  exact Continuous.div (continuous_subtypeVal.fst.norm.pow 2) total_cont (fun p => (total_pos p).ne')
lemma rad_eq (p : Cone) :
    (p.val.2.2 / cbrt (total p)) ^ 3 = F (direction p) (fraction p).val := by
  have hn := cone_norm_ne p
  have ht : (total p : ℂ) ≠ 0 := by exact_mod_cast (total_pos p).ne'
  have u : (total p : ℂ) = (‖p.val.1‖ : ℂ) ^ 2 + (p.val.2.1 : ℂ) := by
    rw [total,ofReal_add,ofReal_pow]
  rw [div_pow,cbrt_pow (total_pos p).le,p.prop.2.2,F]
  change _ = 1 - ((‖p.val.1‖^2 / total p : ℝ):ℂ) +
    ((‖p.val.1‖^2 / total p : ℝ):ℂ) *
      (((‖p.val.1‖ : ℂ)⁻¹ * p.val.1 0) * ((‖p.val.1‖ : ℂ)⁻¹ * p.val.1 1))
  rw [Complex.ofReal_div,ofReal_pow]
  field_simp
  rw [u]
  ring
def radial (p : Cone) : Lower :=
  ⟨⟨(direction p,fraction p,p.val.2.2 / cbrt (total p)),rad_eq p⟩,
    div_pos (pow_pos (cone_norm_pos p) _) (total_pos p)⟩
lemma radial_cont : Continuous radial := by
  apply subtype_mk
  apply subtype_mk
  exact dir_cont.prodMk (fraction_cont.prodMk (Continuous.div (by fun_prop)
    (cbrt_cont.comp total_cont) (fun p => cbrt_ne (total_pos p))))
lemma lift_norm (x : Lower) : ‖(liftPoint x).val.1‖ = sqrt (timeP x) := by
  change ‖(sqrt (timeP x) : ℂ) • (dirP x).val‖ = _
  rw [norm_smul,mem_sphere_zero_iff_norm.mp (dirP x).prop,mul_one,norm_real,
    norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
lemma lift_total (x : Lower) : total (liftPoint x) = 1 := by
  rw [total,lift_norm,sq_sqrt (show 0 ≤ timeP x from x.val.val.2.1.prop.1)]
  change timeP x + (1 - timeP x) = 1
  ring
lemma radial_lift (x : Lower) : radial (liftPoint x) = x := by
  have h : 0 < timeP x := x.prop
  refine Subtype.ext (Subtype.ext (Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) ?_)))
  · change (‖(liftPoint x).val.1‖ : ℂ)⁻¹ • (liftPoint x).val.1 = (dirP x).val
    rw [lift_norm]
    exact inv_smul_smul₀ (sqrt_ne h) _
  · change ‖(liftPoint x).val.1‖ ^ 2 / total (liftPoint x) = timeP x
    rw [lift_total,lift_norm,sq_sqrt h.le,div_one]
  · change valP x / cbrt (total (liftPoint x)) = valP x
    rw [lift_total,cbrt,Real.one_rpow,ofReal_one,div_one]
open CapHomology Set
def middle : Set Shell := {p | cutoff (height p) ∈ Ioo (0 : ℝ) 1}
lemma middle_open : IsOpen middle := isOpen_Ioo.preimage (cutoff_cont.comp height_cont)
def affineRadius (s : ℝ) := sqrt (s / (1-s))
lemma affineRadius_pos {s : ℝ} (h : s ∈ Ioo (0 : ℝ) 1) : 0 < affineRadius s :=
  sqrt_pos.mpr (div_pos h.1 (sub_pos.mpr h.2))
lemma affineRadius_eq {s : ℝ} (h : s ∈ Ioo (0 : ℝ) 1) (x y z : ℂ) :
    (affineRadius s : ℂ) * x * ((affineRadius s : ℂ) * y) = (z / cbrt (1-s))^3 - 1 ↔
    z^3 = 1 - (s : ℂ) + (s : ℂ) * (x*y) := by
  have a := sub_pos.mpr h.2
  have b : 1 - (s : ℂ) ≠ 0 := by exact_mod_cast a.ne'
  rw [mul_mul_mul_comm,← sq,affineRadius,sqrt_pow (div_pos h.1 a).le,div_pow,cbrt_pow a.le,
    Complex.ofReal_div,ofReal_sub,ofReal_one]
  field_simp
  constructor <;> intro e <;> linear_combination -e
def toAffine (p : ↥middle) : X := by
  let s := cutoff (height p.val)
  have a : (affineRadius s : ℂ) ≠ 0 := by exact_mod_cast (affineRadius_pos p.prop).ne'
  have b : p.val.val.1.val ≠ 0 := norm_ne_zero_iff.mp (by
    rw [mem_sphere_zero_iff_norm.mp p.val.val.1.prop]; exact one_ne_zero)
  exact ⟨((affineRadius s : ℂ) • p.val.val.1.val,p.val.val.2.2 / cbrt (1-s)),
    smul_ne_zero a b,(affineRadius_eq p.prop _ _ _).mpr p.val.prop⟩
lemma toAffine_cont : Continuous toAffine := by
  have h : Continuous (fun p : ↥middle => affineRadius (cutoff (height p.val))) :=
    (Continuous.div (FreePlug.cutoff_cont.comp (FreePlug.height_cont.comp continuous_subtypeVal)) (continuous_const.sub (FreePlug.cutoff_cont.comp (FreePlug.height_cont.comp continuous_subtypeVal)))
      (fun p => (sub_pos.mpr p.prop.2).ne')).sqrt
  apply subtype_mk
  exact ((continuous_ofReal.comp h).smul (by fun_prop)).prodMk
    (Continuous.div (by fun_prop) (by (have := FreePlug.cutoff_cont; have := FreePlug.height_cont; have := FreePlug.A2.cbrt_cont; fun_prop)) (fun p => cbrt_ne (sub_pos.mpr p.prop.2)))
def affineWeight (x : X) : I := ⟨‖x.val.1‖^2 / (1 + ‖x.val.1‖^2),by
  constructor
  · positivity
  · exact (div_le_one (by positivity)).mpr (by linarith)⟩
lemma affineWeight_range (x : X) : (affineWeight x).val ∈ Ioo (0 : ℝ) 1 := by
  have h := norm_pos_iff.mpr x.prop.1
  exact ⟨div_pos (pow_pos h _) (by positivity),(div_lt_one (by positivity)).mpr (by linarith)⟩
lemma affineWeight_cont : Continuous affineWeight := by
  apply subtype_mk
  exact Continuous.div (continuous_subtypeVal.fst.norm.pow 2) (continuous_const.add (continuous_subtypeVal.fst.norm.pow 2)) (fun x => (show 0 < 1 + ‖x.val.1‖^2 by positivity).ne')
lemma affineRadius_affineWeight (x : X) : affineRadius (affineWeight x).val = ‖x.val.1‖ := by
  have a : 1 + ‖x.val.1‖ ^ 2 ≠ 0 := by positivity
  have b := (sub_pos.mpr (affineWeight_range x).2).ne'
  have e : (affineWeight x).val / (1 - (affineWeight x).val) = ‖x.val.1‖ ^ 2 := by
    rw [div_eq_iff b]
    simp only [affineWeight]
    field_simp
    ring
  rw [affineRadius,e,sqrt_sq (norm_nonneg _)]
lemma affineWeight_toAffine (p : ↥middle) : (affineWeight (toAffine p)).val = cutoff (height p.val) := by
  let s := cutoff (height p.val)
  have h : s ∈ Ioo (0 : ℝ) 1 := p.prop
  have hn : ‖(toAffine p).val.1‖ = affineRadius s := by
    change ‖(affineRadius s : ℂ) • p.val.val.1.val‖ = _
    rw [norm_smul,mem_sphere_zero_iff_norm.mp p.val.val.1.prop,mul_one,norm_real,
      norm_eq_abs,abs_of_pos (affineRadius_pos h)]
  have a := sub_pos.mpr h.2
  change ‖(toAffine p).val.1‖ ^ 2 / (1 + ‖(toAffine p).val.1‖ ^ 2) = s
  rw [hn,div_eq_iff (by positivity),affineRadius,sq_sqrt (div_pos h.1 a).le]
  field_simp
  ring
lemma section_time (p : ↥middle) : sectionTime (affineWeight (toAffine p)) = height p.val := by
  apply Subtype.ext
  change ((affineWeight (toAffine p)).val + 1)/3 = _
  rw [affineWeight_toAffine]
  generalize he : height p.val = t
  have h : cutoff t ∈ Ioo (0 : ℝ) 1 := he ▸ p.prop
  have a := lt_of_lt_of_le h.1 (min_le_right _ _)
  have b := h.2
  unfold cutoff at a b ⊢
  simp only [lt_max_iff,lt_self_iff_false,false_or] at a
  rw [max_eq_right a.le] at b ⊢
  rw [min_eq_right (lt_of_not_ge (fun e => b.ne (min_eq_left e))).le]
  ring
lemma vector_ne (x : X) : (‖x.val.1‖ : ℂ) ≠ 0 := by
  exact_mod_cast (norm_pos_iff.mpr x.prop.1).ne'
def unitDir (x : X) : S3 :=
  ⟨(‖x.val.1‖ : ℂ)⁻¹ • x.val.1,mem_sphere_zero_iff_norm.mpr (by
    have h := norm_pos_iff.mpr x.prop.1
    rw [norm_smul,norm_inv,norm_real,norm_eq_abs,abs_of_pos h,inv_mul_cancel₀ h.ne'])⟩
lemma unit_recover (x : X) :
    (affineRadius (affineWeight x).val : ℂ) • (unitDir x).val = x.val.1 := by
  rw [affineRadius_affineWeight]
  exact smul_inv_smul₀ (vector_ne x) _
def fromAffine (x : X) : ↥middle := by
  let t := sectionTime (affineWeight x)
  let z := x.val.2 * cbrt (1 - (affineWeight x).val)
  have he : cutoff t = (affineWeight x).val := section_cutoff _
  refine ⟨⟨(unitDir x,t,z),?_⟩,show cutoff t ∈ Ioo (0 : ℝ) 1 by rw [he]; exact affineWeight_range x⟩
  change z ^ 3 = rhs (unitDir x) t
  rw [rhs,he,← affineRadius_eq (affineWeight_range x)]
  change ((affineRadius (affineWeight x).val : ℂ) • (unitDir x).val : LensTower.V) 0 *
    ((affineRadius (affineWeight x).val : ℂ) • (unitDir x).val : LensTower.V) 1 = _
  rw [unit_recover,show z / cbrt (1 - (affineWeight x).val) = x.val.2 from
    mul_div_cancel_right₀ _ (cbrt_ne (sub_pos.mpr (affineWeight_range x).2))]
  exact x.prop.2
lemma fromAffine_cont : Continuous fromAffine := by
  have ha : Continuous unitDir := subtype_mk
    ((Continuous.inv₀ (by fun_prop) vector_ne).smul (by fun_prop)) _
  have hb : Continuous sectionTime := by unfold sectionTime; fun_prop
  apply subtype_mk
  apply subtype_mk
  exact ha.prodMk ((hb.comp affineWeight_cont).prodMk
    ((continuous_subtypeVal.snd).mul (cbrt_cont.comp
      (continuous_const.sub affineWeight_cont.subtypeVal))))
lemma affine_left (p : ↥middle) : fromAffine (toAffine p) = p := by
  let s := cutoff (height p.val)
  have h : s ∈ Ioo (0 : ℝ) 1 := p.prop
  refine Subtype.ext (Subtype.ext (Prod.ext (Subtype.ext ?_) (Prod.ext (section_time p) ?_)))
  · have e := unit_recover (toAffine p)
    rw [affineWeight_toAffine] at e
    exact smul_right_injective LensTower.V (show (affineRadius s : ℂ) ≠ 0 by
      exact_mod_cast (affineRadius_pos h).ne') e
  · change (p.val.val.2.2 / cbrt (1-s)) * cbrt (1-(affineWeight (toAffine p)).val) = _
    rw [affineWeight_toAffine]
    exact div_mul_cancel₀ _ (cbrt_ne (sub_pos.mpr h.2))
def middleHomeo : ↥middle ≃ₜ X where
  toFun := toAffine
  invFun := fromAffine
  left_inv := affine_left
  right_inv x := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change (affineRadius (cutoff (sectionTime (affineWeight x))) : ℂ) • (unitDir x).val = _
      rw [section_cutoff,unit_recover]
    · change x.val.2 * cbrt (1-(affineWeight x).val) /
        cbrt (1-cutoff (sectionTime (affineWeight x))) = _
      rw [section_cutoff,mul_div_cancel_right₀ _ (cbrt_ne (sub_pos.mpr (affineWeight_range x).2))]
  continuous_toFun := toAffine_cont
  continuous_invFun := fromAffine_cont
def toLower : C(↥middle,Lower) :=
  ⟨fun p => ⟨bareMap p.val,p.prop.1⟩,
    (bareMap.continuous.comp continuous_subtypeVal).subtype_mk _⟩
lemma middleEpi (n : ℕ) : Epi (onHomology toLower n) := by
  let move (s : I) (x : Lower) := radial (shear s (liftPoint x))
  have hm : Continuous (fun p : I × Lower => move p.1 p.2) :=
    by
      have h : Continuous (fun p : I × Lower => (p.1, liftPoint p.2)) :=
        continuous_fst.prodMk (lift_cont.comp continuous_snd)
      have h' := shear_cont.comp h
      exact radial_cont.comp h'
  have inside (x : Lower) : bareSection (move 1 x).val ∈ middle := by
    change cutoff (sectionTime (move 1 x).val.val.2.1) ∈ Ioo (0 : ℝ) 1
    rw [section_cutoff]
    refine ⟨(move 1 x).prop,?_⟩
    let p := shear 1 (liftPoint x)
    change ‖p.val.1‖ ^ 2 / total p < 1
    exact (div_lt_one (total_pos p)).mpr (lt_add_of_pos_right _ (shear_pos _))
  let f : C(Lower,↥middle) := ⟨fun x => ⟨_,inside x⟩,
    (bareSection.continuous.comp (hm.comp (continuous_const.prodMk continuous_id)).subtypeVal).subtype_mk _⟩
  refine epi f toLower (Homotopic.symm ⟨?_⟩) n
  refine { toFun := fun p => move p.1 p.2
           continuous_toFun := hm
           map_zero_left := fun x => ?_
           map_one_left := fun x => ?_ }
  · unfold move
    rw [shear_zero,radial_lift]
    rfl
  · exact Subtype.ext (Subtype.ext (Prod.ext rfl
      (Prod.ext (Subtype.ext (section_cutoff _).symm) rfl)))
abbrev start := middleHomeo.toHomotopyEquiv.invFun
def cptify : C(X,Shell) :=
  bareSection.comp (injectLower.comp (toLower.comp start))
lemma ontoShell (n : ℕ) : Epi (onHomology cptify n) := by
  have : Epi (onHomology start n) := inferInstanceAs (Epi (homologyIso middleHomeo.toHomotopyEquiv n).inv)
  have := middleEpi n
  have := lowerEpi n
  have := bareEpi n
  change Epi (homologyMap (singular.map (ofHom start ≫ ofHom toLower ≫
    ofHom injectLower ≫ ofHom bareSection)) n)
  simp only [singular.map_comp,homologyMap_comp]
  infer_instance
lemma shell_bound {n k : ℕ} (a : rankAt X n k) : rankAt Shell n k := by
  have := ontoShell n
  exact a.quotient (onHomology cptify n)
lemma shellBound : rankAt Shell 2 2 := shell_bound affineBound
end A2
end
end FreePlug
namespace CapHomology.Mesh.Radial
open AlgebraicTopology Simplicial Universal
abbrev Cn (X : Type) [TopologicalSpace X] (n : ℕ) := (chainOf X).X n
abbrev d (X : Type) [TopologicalSpace X] (n : ℕ) := (chainOf X).d (n+1) n
variable {X : Type} [TopologicalSpace X] (U V : Set X) (n : ℕ)
abbrev incl (U : Set X) := (singular.map (OpenCover.into U)).f n
lemma split (hU : IsOpen U) (hV : IsOpen V) (cov : U ∪ V = Set.univ)
    (w : Q ⟶ Cn X n) (hw : w ≫ (chainOf X).d n (n-1) = 0) :
    ∃ (u : Q ⟶ Cn ↥U n) (v : Q ⟶ Cn ↥V n) (p : Q ⟶ Cn X (n+1)),
      (u ≫ incl n U + v ≫ incl n V) - w = p ≫ d X n := by
  let A := OpenCover.small U V
  let B := chainOf X
  let f := OpenCover.comparison U V
  have : Epi (homologyMap f n) := OpenCover.epi_all U V hU hV cov n
  have hn : (ComplexShape.down ℕ).next n = n-1 := by
    cases n with
    | zero => exact ChainComplex.next_nat_zero
    | succ k => exact next_nat_succ k
  let z := B.liftCycles w (n-1) hn hw
  let y := Projective.factorThru (z ≫ B.homologyπ n) (homologyMap f n)
  let x := Projective.factorThru y (A.homologyπ n)
  have hz : (x ≫ cyclesMap f n - z) ≫ B.homologyπ n = 0 := by
    rw [sub_comp,assoc,← homologyπ_naturality,← assoc,
      Projective.factorThru_comp,Projective.factorThru_comp,sub_self]
  obtain ⟨_,π,hπ,q,hq⟩ :=
    (B.comp_homologyπ_eq_zero_iff_up_to_refinements (n+1) n (ChainComplex.prev ℕ n) _).mp hz
  let p := Projective.factorThru (𝟙 Q) π ≫ q
  have hp : x ≫ cyclesMap f n - z = p ≫ B.toCycles (n+1) n := by
    unfold p
    rw [assoc,← hq,← assoc,Projective.factorThru_comp,Category.id_comp]
  let i := singular.map (OpenCover.left U V)
  let j := singular.map (OpenCover.right U V)
  let g := biprod.desc ((pushout.inl i j).f n) ((pushout.inr i j).f n)
  have : Epi g :=
    ((IsPushout.of_hasPushout i j).map (HomologicalComplex.eval _ _ n)).epi_shortComplex_g
  let t := Projective.factorThru (x ≫ A.iCycles n) g
  refine ⟨t ≫ biprod.fst,t ≫ biprod.snd,p,?_⟩
  have ht : t ≫ g = x ≫ A.iCycles n := Projective.factorThru_comp _ _
  have eq := congrArg (· ≫ B.iCycles n) hp
  rw [sub_comp,assoc,cyclesMap_i,← assoc,← ht,
    assoc p,toCycles_i] at eq
  unfold z g f at eq
  rw [liftCycles_i,biprod.desc_eq,comp_add,add_comp,
    assoc,assoc,assoc,assoc,
    ← comp_f,← comp_f,OpenCover.comparison,pushout.inl_desc,pushout.inr_desc] at eq
  rw [assoc,assoc]
  exact eq
end CapHomology.Mesh.Radial
namespace FreePlug.A2
open CapHomology
variable {W : Type} [TopologicalSpace W] (s t : Set W)
lemma zero_open_cover (hs : IsOpen s) (ht : IsOpen t) (hc : s ∪ t = Set.univ)
    (n : ℕ) (a : IsZero (homologyOf ↥s (n+1)))
    (b : IsZero (homologyOf ↥t (n+1)))
    (c : IsZero (homologyOf ↥(s ∩ t) n)) :
    IsZero (homologyOf W (n+1)) := by
  exact (rankOpen s t hs ht hc (AtMost.ofZero a) (AtMost.ofZero b) (AtMost.ofZero c)).zero
end FreePlug.A2
namespace Chiral.AW
open AlgebraicTopology Simplicial
open CapHomology CapHomology.Mesh.Universal
section
variable {T : SSet.{0}}
def front4 (z : T _⦋4⦌) : T _⦋2⦌ := T.δ 3 (T.δ 4 z)
def back4 (z : T _⦋4⦌) : T _⦋2⦌ := T.δ 0 (T.δ 0 z)
def first (z : T _⦋5⦌) : T _⦋3⦌ := T.δ 4 (T.δ 5 z)
def front5 (z : T _⦋5⦌) : T _⦋2⦌ := T.δ 3 (first z)
def back5 (z : T _⦋5⦌) : T _⦋3⦌ := T.δ 0 (T.δ 0 z)
lemma restrictions5 (z : T _⦋5⦌) (i : Fin 6) :
    front4 (T.δ i z) = T.δ (⟨min i.val 3,by omega⟩ : Fin 4) (first z) ∧
    back4 (T.δ i z) = T.δ (⟨i.val - 2,by omega⟩ : Fin 4) (back5 z) := by
  constructor
  all_goals
    simp only [front4, first, back4, back5, SimplicialObject.δ, ← ConcreteCategory.comp_apply,
      ← Functor.map_comp, ← op_comp]
    congr 4
    ext x
    fin_cases i <;> fin_cases x <;> rfl
end
section
variable {B Y : TopCat.{0}}
def cap4 (a : (chains Y).X 2 ⟶ Q) : (chains Y).X 4 ⟶ (chains Y).X 2 :=
  Sigma.desc (fun z : simplices Y _⦋4⦌ => gen (front4 z) ≫ a ≫ gen (back4 z))
def cap5 (a : (chains Y).X 2 ⟶ Q) : (chains Y).X 5 ⟶ (chains Y).X 3 :=
  Sigma.desc (fun z : simplices Y _⦋5⦌ => gen (front5 z) ≫ a ≫ gen (back5 z))
lemma gen_cap4 (a : (chains Y).X 2 ⟶ Q) (z : simplices Y _⦋4⦌) :
    gen z ≫ cap4 a = gen (front4 z) ≫ a ≫ gen (back4 z) :=
  Sigma.ι_comp_desc (f := fun _ : simplices Y _⦋4⦌ => Q) _ z
lemma gen_cap5 (a : (chains Y).X 2 ⟶ Q) (z : simplices Y _⦋5⦌) :
    gen z ≫ cap5 a = gen (front5 z) ≫ a ≫ gen (back5 z) :=
  Sigma.ι_comp_desc (f := fun _ : simplices Y _⦋5⦌ => Q) _ z
lemma cap4_natural (i : B ⟶ Y) (a : (chains Y).X 2 ⟶ Q) :
    (singular.map i).f 4 ≫ cap4 a =
      cap4 ((singular.map i).f 2 ≫ a) ≫ (singular.map i).f 2 := by
  apply gen_ext
  intro z
  rw [← assoc,gen_map,← assoc (gen z),gen_cap4,gen_cap4,assoc,
    assoc,assoc,gen_map,← assoc (gen (front4 z)),gen_map]
  simp only [post,front4,back4,SSet.δ_naturality_apply]
end
end Chiral.AW
end
section
open ChiralBand
open Set Filter
open scoped ContDiff Matrix
namespace BandCharts
abbrev B := ℝ × ℝ
abbrev A := B × ℝ
noncomputable section
def coord : E3 ≃L[ℝ] (Fin 3 → ℝ) := EuclideanSpace.equiv (Fin 3) ℝ
def tangent (b : B → E3) (p : B) : B →L[ℝ] (Fin 3 → ℝ) :=
  coord.toContinuousLinearMap.comp (fderiv ℝ b p)
def normal (b : B → E3) (p : B) : E3 :=
  coord.symm (crossProduct (tangent b p (1,0)) (tangent b p (0,1)))
def tube (b : B → E3) (z : A) : E3 := b z.1 + z.2 • normal b z.1
@[simp] lemma tube_zero (b : B → E3) (p : B) : tube b (p,0) = b p := by
  simp [tube]
variable {K : Set E3} {b : B → E3}
lemma normal_smooth (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ (normal b) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ b) := hb.fderiv_right (by simp)
  have ht (w : B) : ContDiff ℝ ∞ (fun p => tangent b p w) :=
    coord.contDiff.comp (h.clm_apply contDiff_const)
  apply coord.symm.contDiff.comp
  apply contDiff_pi.mpr
  intro i
  have hu := contDiff_pi.mp (ht (1,0))
  have hv := contDiff_pi.mp (ht (0,1))
  fin_cases i <;> simp [cross_apply] <;> fun_prop
lemma tube_smooth (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ (tube b) :=
  (hb.comp contDiff_fst).add (contDiff_snd.smul ((normal_smooth hb).comp contDiff_fst))
lemma normal_ne_zero (hb : IsBand K b) {p : B} (hp : p ∈ square) :
    coord (normal b p) ≠ 0 := by
  have hi := coord.injective.comp (hb.2.2.1 p hp)
  rw [normal, ContinuousLinearEquiv.apply_symm_apply,
    crossProduct_ne_zero_iff_linearIndependent, linearIndependent_fin2]
  change tangent b p (0,1) ≠ 0 ∧ ∀ a : ℝ, a • tangent b p (0,1) ≠ tangent b p (1,0)
  constructor
  · intro he
    have := hi (he.trans (map_zero (tangent b p)).symm)
    simp at this
  · intro a he
    rw [← map_smul] at he
    simpa using congrArg Prod.fst (hi he)
lemma tangent_dot_normal (b : B → E3) (p w : B) :
    tangent b p w ⬝ᵥ coord (normal b p) = 0 := by
  have hw : w = w.1 • ((1,0) : B) + w.2 • ((0,1) : B) := by ext <;> simp
  rw [hw, map_add, map_smul, map_smul, normal, ContinuousLinearEquiv.apply_symm_apply,
    add_dotProduct, smul_dotProduct, smul_dotProduct, dot_self_cross, dot_cross_self]
  simp
lemma tube_deriv (hb : ContDiff ℝ ∞ b) (p : B) (w : A) :
    fderiv ℝ (tube b) (p,0) w = fderiv ℝ b p w.1 + w.2 • normal b p := by
  have h₁ := ((hb.differentiable (by simp)) p).hasFDerivAt.comp (f := Prod.fst) ((p,0) : A) hasFDerivAt_fst
  have h₂ := (((normal_smooth hb).differentiable (by simp)) p).hasFDerivAt.comp (f := Prod.fst)
    ((p,0) : A) hasFDerivAt_fst
  have hd := h₁.add (hasFDerivAt_snd.smul h₂)
  change fderiv ℝ ((b ∘ Prod.fst) + (Prod.snd : A → ℝ) • (normal b ∘ (Prod.fst : A → B))) (p,0) w = _
  rw [hd.fderiv]
  simp
lemma tube_deriv_inj (hb : IsBand K b) {p : B} (hp : p ∈ square) :
    Injective (fderiv ℝ (tube b) (p,0)) := by
  change Injective (fderiv ℝ (tube b) (p,0)).toLinearMap
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  change fderiv ℝ (tube b) (p,0) z = 0 at hz
  rw [tube_deriv hb.1] at hz
  have he := congrArg coord hz
  rw [map_add, map_smul, map_zero] at he
  have he' := congrArg (fun y => y ⬝ᵥ coord (normal b p)) he
  change (tangent b p z.1 + z.2 • coord (normal b p)) ⬝ᵥ coord (normal b p) =
    0 ⬝ᵥ coord (normal b p) at he'
  rw [add_dotProduct, tangent_dot_normal, zero_add, smul_dotProduct, zero_dotProduct,
    smul_eq_mul, mul_eq_zero, dotProduct_self_eq_zero] at he'
  have hz₂ := he'.resolve_right (normal_ne_zero hb hp)
  rw [hz₂, zero_smul, add_zero] at hz
  exact Prod.ext (hb.2.2.1 p hp (hz.trans (map_zero _).symm)) hz₂
lemma tube_strict (hb : IsBand K b) {p : B} (hp : p ∈ square) :
    ∃ d : A ≃L[ℝ] E3, HasStrictFDerivAt (tube b) (d : A →L[ℝ] E3) (p,0) := by
  have hrank : finrank ℝ A = finrank ℝ E3 := by
    norm_num [A, B, E3, finrank_prod, finrank_euclideanSpace]
  let d := (LinearEquiv.ofInjectiveOfFinrankEq
    (fderiv ℝ (tube b) (p,0)).toLinearMap (tube_deriv_inj hb hp)
    hrank).toContinuousLinearEquiv
  have hd : HasStrictFDerivAt (tube b) (d : A →L[ℝ] E3) (p,0) :=
    (tube_smooth hb.1).hasStrictFDerivAt (by simp)
  exact ⟨d,hd⟩
lemma tube_local (hb : IsBand K b) {p : B} (hp : p ∈ square) :
    ∃ e : OpenPartialHomeomorph A E3, (e : A → E3) = tube b ∧ (p,0) ∈ e.source := by
  obtain ⟨d,hd⟩ := tube_strict hb hp
  exact ⟨hd.toOpenPartialHomeomorph (tube b), rfl, hd.mem_toOpenPartialHomeomorph_source⟩
lemma cpt_chart {X Y : Type*} [TopologicalSpace X] [Nonempty X] [TopologicalSpace Y]
    [T2Space Y] {C : Set X} (hc : IsCompact C) {f : X → Y} (hf : Continuous f)
    (hi : InjOn f C) (hl : ∀ x ∈ C, ∃ e : OpenPartialHomeomorph X Y,
      (e : X → Y) = f ∧ x ∈ e.source) :
    ∃ e : OpenPartialHomeomorph X Y, (e : X → Y) = f ∧ C ⊆ e.source := by
  let D : Set (X × X) := {z | f z.1 = f z.2 → z.1 = z.2}
  have hD : C ×ˢ C ⊆ interior D := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    by_cases hxy : x = y
    · subst y
      obtain ⟨e,he,hex⟩ := hl x hx
      refine mem_interior_iff_mem_nhds.mpr (mem_of_superset
        ((e.open_source.prod e.open_source).mem_nhds (mk_mem_prod hex hex)) ?_)
      rintro ⟨v,w⟩ ⟨hv,hw⟩
      change f v = f w → v = w
      rw [← he]
      exact e.injOn hv hw
    · have hne : f x ≠ f y := fun h => hxy (hi hx hy h)
      have ho := isOpen_ne_fun (hf.comp (continuous_fst (Y := X))) (hf.comp continuous_snd)
      refine mem_interior_iff_mem_nhds.mpr
        (mem_of_superset (ho.mem_nhds (x := (x,y)) hne) ?_)
      exact fun _ h h' => False.elim (h h')
  obtain ⟨u,v,hu,hv,hcu,hcv,huv⟩ := generalized_tube_lemma hc hc isOpen_interior hD
  let G := {a : X | map f (𝓝 a) = 𝓝 (f a)}
  have hG : C ⊆ interior G := by
    intro x hx
    obtain ⟨e,he,hex⟩ := hl x hx
    refine mem_interior_iff_mem_nhds.mpr (mem_of_superset (e.open_source.mem_nhds hex) ?_)
    intro y hy
    change map f (𝓝 y) = 𝓝 (f y)
    rw [← he]
    exact e.map_nhds_eq hy
  let W := (u ∩ v) ∩ interior G
  have hw : IsOpen W := (hu.inter hv).inter isOpen_interior
  have hin : InjOn f W := by
    intro x hx y hy he
    exact (show (x,y) ∈ D from interior_subset (huv (mk_mem_prod hx.1.1 hy.1.2))) he
  have hop : IsOpenMap (W.domRestrict f) := by
    apply IsOpenMap.of_nhds_le
    intro x
    change 𝓝 (f x.val) ≤ map (f ∘ Subtype.val) (𝓝 x)
    rw [← Filter.map_map, hw.isOpenEmbedding_subtypeVal.map_nhds_eq]
    exact le_of_eq (Eq.symm (show map f (𝓝 x.val) = 𝓝 (f x.val) from
      (show x.val ∈ G from interior_subset x.property.2)))
  refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict (hin.toPartialEquiv f W)
    hf.continuousOn hop hw, rfl, ?_⟩
  exact fun _ h => ⟨⟨hcu h,hcv h⟩, hG h⟩
lemma cpt_square : IsCompact square := isCompact_Icc.prod isCompact_Icc
lemma tube_chart (hb : IsBand K b) :
    ∃ e : OpenPartialHomeomorph A E3, (e : A → E3) = tube b ∧
      square ×ˢ ({0} : Set ℝ) ⊆ e.source := by
  refine cpt_chart (cpt_square.prod isCompact_singleton)
    (tube_smooth hb.1).continuous ?_ ?_
  · rintro ⟨p,t⟩ ⟨hp,ht⟩ ⟨q,u⟩ ⟨hq,hu⟩ he
    change t = 0 at ht
    change u = 0 at hu
    subst t u
    rw [tube_zero, tube_zero] at he
    exact Prod.ext (hb.2.1 hp hq he) rfl
  · rintro ⟨p,t⟩ ⟨hp,ht⟩
    change t = 0 at ht
    subst t
    exact tube_local hb hp
lemma short_branch {γ : ℝ → E3} (hc : Continuous γ) (hp : Function.Periodic γ 1)
    (hi : InjOn γ (Ico 0 1)) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) {U : Set ℝ}
    (hu : U ∈ 𝓝 t) : ∀ᶠ y in 𝓝 (γ t), y ∈ range γ → ∃ u ∈ U, γ u = y := by
  obtain ⟨W,hwu,hwo,htw⟩ := mem_nhds_iff.mp hu
  let V := W ∪ (fun r : ℝ => r - 1) ⁻¹' W
  have hvo : IsOpen V := hwo.union (hwo.preimage (by fun_prop))
  have hr : γ '' Icc 0 1 = range γ := by simpa using hp.image_Icc one_pos 0
  have hsv (r : ℝ) (hr' : r ∈ Icc (0 : ℝ) 1) (he : γ r = γ t) : r ∈ V := by
    rcases hr'.2.eq_or_lt with h|h
    · subst r
      have he₀ : γ 0 = γ t := (show γ 1 = γ 0 by simpa using hp 0).symm.trans he
      have ht₀ := hi (show (0 : ℝ) ∈ Ico 0 1 from ⟨le_rfl,one_pos⟩) ht he₀
      right
      change (1 : ℝ) - 1 ∈ W
      rwa [sub_self, ht₀]
    · left
      rwa [hi (show r ∈ Ico 0 1 from ⟨hr'.1,h⟩) ht he]
  have hclosed : IsClosed (γ '' (Icc 0 1 \ V)) :=
    ((isCompact_Icc.diff hvo).image hc).isClosed
  have hnot : γ t ∉ γ '' (Icc 0 1 \ V) := by
    rintro ⟨r,hr',he⟩
    exact hr'.2 (hsv r hr'.1 he)
  filter_upwards [hclosed.isOpen_compl.mem_nhds hnot] with y hy hy'
  rw [← hr] at hy'
  obtain ⟨r,hr',rfl⟩ := hy'
  have hrV : r ∈ V := by
    by_contra h
    exact hy ⟨r,⟨hr',h⟩,rfl⟩
  rcases hrV with h|h
  · exact ⟨r,hwu h,rfl⟩
  · exact ⟨r-1,hwu h,hp.sub_eq r⟩
lemma knot_cpt (hk : IsSmoothKnot K) : IsCompact K := by
  obtain ⟨γ,hγ,hp,_,_,rfl⟩ := hk
  rw [← hp.image_Icc one_pos 0]
  exact isCompact_Icc.image hγ.continuous
lemma knot_parameter (hk : IsSmoothKnot K) {y : E3} (hy : y ∈ K) :
    ∃ (γ : ℝ → E3) (g : E3 → ℝ), ContDiff ℝ ∞ γ ∧ DifferentiableAt ℝ g y ∧
      γ (g y) = y ∧ ∀ᶠ z in 𝓝 y, z ∈ K → γ (g z) = z := by
  obtain ⟨γ,hγ,hp,hi,hd,rfl⟩ := hk
  have hr : γ '' Icc 0 1 = range γ := by simpa using hp.image_Icc one_pos 0
  have ht : ∃ t ∈ Ico (0 : ℝ) 1, γ t = y := by
    rw [← hr] at hy
    obtain ⟨t,ht,he⟩ := hy
    rcases ht.2.eq_or_lt with h|h
    · subst t
      exact ⟨0,⟨le_rfl,one_pos⟩,(show γ 1 = γ 0 by simpa using hp 0).symm.trans he⟩
    · exact ⟨t,⟨ht.1,h⟩,he⟩
  obtain ⟨t,ht,rfl⟩ := ht
  obtain ⟨L,_,hL⟩ := exists_dual_vector ℝ (deriv γ t) (norm_ne_zero_iff.mpr (hd t))
  have hL₀ : L (deriv γ t) ≠ 0 := by rw [hL]; simpa using hd t
  have hf := L.hasStrictFDerivAt.comp_hasStrictDerivAt t
    (hγ.contDiffAt.hasStrictDerivAt_deriv (by simp))
  let u := hf.localInverse (L ∘ γ) _ t hL₀
  have hu : ∀ᶠ r in 𝓝 t, u (L (γ r)) = r := hf.eventually_left_inverse hL₀
  have hd' : DifferentiableAt ℝ u (L (γ t)) :=
    (hf.to_localInverse hL₀).hasDerivAt.differentiableAt
  refine ⟨γ,u ∘ L,hγ,hd'.comp (γ t) L.differentiableAt,congrArg γ hu.self_of_nhds,?_⟩
  filter_upwards [short_branch hγ.continuous hp hi ht
    (U := {r | u (L (γ r)) = r}) hu] with z hz hz'
  obtain ⟨r,hr',rfl⟩ := hz hz'
  exact congrArg γ hr'
lemma arc_coordinate (hk : IsSmoothKnot K) {c : ℝ → E3} (hc : ContDiff ℝ ∞ c)
    (hck : MapsTo c (Icc 0 1) K) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {x : E3 → ℝ}
    (hx : ContDiffAt ℝ ∞ x (c s)) (hxc : ∀ r ∈ Icc (0 : ℝ) 1, x (c r) = r) :
    ∃ W ∈ 𝓝 (c s), InjOn x (W ∩ K) := by
  obtain ⟨γ,g,hγ,hg,he,hl⟩ := knot_parameter hk (hck hs)
  let f := x ∘ γ
  let l := g ∘ c
  have hf : ContDiffAt ℝ ∞ f (l s) := by
    apply ContDiffAt.comp (l s) _ hγ.contDiffAt
    change ContDiffAt ℝ ∞ x (γ (g (c s)))
    rwa [he]
  have hd := hf.hasStrictDerivAt_deriv (by simp)
  have hdl : DifferentiableAt ℝ l s :=
    hg.comp s ((hc.differentiable (by simp)) s)
  have hd₀ : deriv f (l s) ≠ 0 := by
    have hder := hd.hasDerivAt.comp s hdl.hasDerivAt
    have hI : id =ᶠ[𝓝[Icc (0 : ℝ) 1] s] f ∘ l := by
      have he' := (hc.continuous.continuousAt (x := s)).eventually hl
      filter_upwards [he'.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r hr hr'
      change r = x (γ (g (c r)))
      rw [hr (hck hr'), hxc r hr']
    have hs' : id s = (f ∘ l) s := by
      change s = x (γ (g (c s)))
      rw [he,hxc s hs]
    have hu := uniqueDiffOn_Icc zero_lt_one s hs
    have hv := (hder.hasDerivWithinAt.congr_of_eventuallyEq hI hs').derivWithin hu
    rw [derivWithin_id s _ hu] at hv
    intro h
    rw [h,zero_mul] at hv
    exact one_ne_zero hv
  let u := hd.localInverse f _ (l s) hd₀
  have hi : ∀ᶠ r in 𝓝 (l s), u (f r) = r := hd.eventually_left_inverse hd₀
  have hW : ∀ᶠ z in 𝓝 (c s), z ∈ K → γ (u (x z)) = z := by
    filter_upwards [hl, hg.continuousAt.eventually hi] with z hz hz' hzk
    have he' := congrArg γ hz'
    change γ (u (x (γ (g z)))) = γ (g z) at he'
    rwa [hz hzk] at he'
  refine ⟨{z | z ∈ K → γ (u (x z)) = z}, hW, ?_⟩
  intro z hz w hw h
  exact (hz.1 hz.2).symm.trans ((congrArg (γ ∘ u) h).trans (hw.1 hw.2))
lemma edge_subset : attachingEdges ⊆ square := by
  rintro ⟨s,j⟩ ⟨hs,hj⟩
  refine ⟨hs,?_⟩
  change j ∈ ({0,1} : Set ℝ) at hj
  rcases hj with h|h
  · rw [h]
    exact ⟨le_rfl,zero_le_one⟩
  · change j = 1 at h
    rw [h]
    exact ⟨zero_le_one,le_rfl⟩
lemma edge_mem (hb : IsBand K b) {p : B} (hp : p ∈ attachingEdges) : b p ∈ K :=
  (show b p ∈ b '' square ∩ K from hb.2.2.2.symm ▸ mem_image_of_mem b hp).2
lemma band_mem_iff (hb : IsBand K b) {p : B} (hp : p ∈ square) :
    b p ∈ K ↔ p ∈ attachingEdges := by
  refine ⟨fun h => ?_,edge_mem hb⟩
  have h' : b p ∈ b '' square ∩ K := ⟨mem_image_of_mem _ hp,h⟩
  rw [hb.2.2.2] at h'
  obtain ⟨q,hq,he⟩ := h'
  rwa [← hb.2.1 (edge_subset hq) hp he]
lemma tube_inverse_smooth (hb : IsBand K b) {e : OpenPartialHomeomorph A E3}
    (he : (e : A → E3) = tube b) {p : B} (hp : p ∈ square) (hs : (p,0) ∈ e.source) :
    ContDiffAt ℝ ∞ (e.symm : E3 → A) (b p) := by
  obtain ⟨d,hd⟩ := tube_strict hb hp
  have hep : e (p,0) = b p := by rw [he,tube_zero]
  rw [← hep]
  apply e.contDiffAt_symm (f₀' := d) (e.map_source hs)
  · rw [e.left_inv hs,he]
    exact hd.hasFDerivAt
  · rw [he]
    exact (tube_smooth hb.1).contDiffAt
lemma tube_near_arc (hb : IsBand K b) (hk : IsSmoothKnot K)
    {e : OpenPartialHomeomorph A E3} (he : (e : A → E3) = tube b)
    (hs : square ×ˢ ({0} : Set ℝ) ⊆ e.source) {p : B} (hp : p ∈ attachingEdges)
    {u : A → ℝ} (hu' : ContDiff ℝ ∞ u)
    (hu₀ : ∀ q ∈ attachingEdges, u (q,0) = q.1) :
    ∀ᶠ z in 𝓝 ((p,0) : A), (u z) ∈ Icc (0 : ℝ) 1 → tube b z ∈ K →
      z = (((u z),p.2),0) := by
  let c := fun s : ℝ => b (s,p.2)
  let x := fun y : E3 => u (e.symm y)
  have hc : ContDiff ℝ ∞ c := hb.1.comp (contDiff_id.prodMk contDiff_const)
  have hck : MapsTo c (Icc 0 1) K := fun _ hr => edge_mem hb ⟨hr,hp.2⟩
  have hs' : (p,0) ∈ e.source := hs (mk_mem_prod (edge_subset hp) (mem_singleton 0))
  have hx : ContDiffAt ℝ ∞ x (c p.1) :=
    hu'.contDiffAt.comp (c p.1) (tube_inverse_smooth hb he (edge_subset hp) hs')
  have hc' (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : e.symm (c r) = ((r,p.2),0) := by
    have hr' : (r,p.2) ∈ attachingEdges := ⟨hr,hp.2⟩
    have hv := e.left_inv (hs (mk_mem_prod (edge_subset hr') (mem_singleton (0 : ℝ))))
    rw [he,tube_zero] at hv
    exact hv
  have hxc (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : x (c r) = r := by
    simp only [x,hc' r hr]
    exact hu₀ (r,p.2) ⟨hr,hp.2⟩
  obtain ⟨W,hW,hxW⟩ := arc_coordinate hk hc hck hp.1 hx hxc
  have ht : ContinuousAt (tube b) (p,0) := (tube_smooth hb.1).continuous.continuousAt
  have ht' : W ∈ 𝓝 (tube b (p,0)) := by rw [tube_zero]; exact hW
  have hu : ContinuousAt (fun z : A => c (u z)) (p,0) :=
    (hc.continuous.comp hu'.continuous).continuousAt
  have hW' : W ∈ 𝓝 (c (u (p,0))) := by rw [hu₀ _ hp]; exact hW
  filter_upwards [e.open_source.mem_nhds hs',ht ht',hu hW'] with z hz hz' hw hr hy
  have hem : e.symm (tube b z) = z := by rw [← he,e.left_inv hz]
  have hxy : x (tube b z) = x (c (u z)) := by
    rw [hxc _ hr]
    simp only [x,hem]
  have hEq := hxW ⟨hz',hy⟩ ⟨hw,hck hr⟩ hxy
  exact hem.symm.trans ((congrArg e.symm hEq).trans (hc' _ hr))
def box (δ : ℝ) : Set A :=
  (Icc 0 1 ×ˢ Icc (-δ) (1+δ)) ×ˢ Icc (-δ) δ
lemma nearby {δ j : ℝ} (hδ : 0 < δ) (hj : j ∈ Icc (-δ) (1+δ)) :
    ∃ q ∈ Icc (0 : ℝ) 1, |j-q| ≤ δ := by
  rcases le_total j 0 with h|h
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,abs_le.mpr ⟨by linarith [hj.1],by linarith⟩⟩
  rcases le_total j 1 with h'|h'
  · exact ⟨j,⟨h,h'⟩,by simpa using hδ.le⟩
  · exact ⟨1,⟨zero_le_one,le_rfl⟩,abs_le.mpr ⟨by linarith,by linarith [hj.2]⟩⟩
lemma free_subset : freeEdges ⊆ square := by
  rintro ⟨s,j⟩ ⟨hs,hj⟩
  exact ⟨(edge_subset (show (j,s) ∈ attachingEdges from ⟨hj,hs⟩)).2,hj⟩
lemma clearance (hk : IsSmoothKnot K) (hb : IsBand K b)
    {u : A → ℝ} (hu : ContDiff ℝ ∞ u) (hu₀ : ∀ q ∈ attachingEdges, u (q,0) = q.1) :
    ∃ (δ : ℝ) (e : OpenPartialHomeomorph A E3), 0 < δ ∧ (e : A → E3) = tube b ∧
      ∀ z ∈ Metric.cthickening δ (square ×ˢ ({0} : Set ℝ)), z ∈ e.source ∧
      (u z ∈ Icc (0 : ℝ) 1 → tube b z ∈ K → z ∈ attachingEdges ×ˢ ({0} : Set ℝ)) := by
  obtain ⟨e,he,hs⟩ := tube_chart hb
  let D : Set A := {z | u z ∈ Icc (0 : ℝ) 1 → tube b z ∈ K →
    z ∈ attachingEdges ×ˢ ({0} : Set ℝ)}
  have hD : square ×ˢ ({0} : Set ℝ) ⊆ interior D := by
    rintro ⟨p,t⟩ ⟨hp,ht⟩
    change t = 0 at ht
    subst t
    apply mem_interior_iff_mem_nhds.mpr
    by_cases ha : p ∈ attachingEdges
    · filter_upwards [tube_near_arc hb hk he hs ha hu hu₀] with z hz
      intro hr hK
      rw [hz hr hK]
      exact ⟨⟨hr,ha.2⟩,rfl⟩
    · have hn : tube b (p,0) ∈ Kᶜ := by
        rw [tube_zero]
        exact fun h => ha ((band_mem_iff hb hp).mp h)
      have hn' := ((knot_cpt hk).isClosed.isOpen_compl.preimage
        (tube_smooth hb.1).continuous).mem_nhds (x := (p,0)) hn
      filter_upwards [hn'] with z hz
      exact fun _ h => False.elim (hz h)
  have hcomp : IsCompact (square ×ˢ ({0} : Set ℝ)) := cpt_square.prod isCompact_singleton
  obtain ⟨δ,hδ,hδ'⟩ := hcomp.exists_cthickening_subset_open
    (e.open_source.inter isOpen_interior) (subset_inter hs hD)
  exact ⟨δ,e,hδ,he,fun _ h => ⟨(hδ' h).1,show _ ∈ D from interior_subset (hδ' h).2⟩⟩
def bulge (j : ℝ) : ℝ := (j*(j-1))^2 / (1 + (j*(j-1))^2)
lemma bulge_nn (j : ℝ) : 0 ≤ bulge j := by unfold bulge; positivity
lemma bulge_lt (j : ℝ) : bulge j < 1 := by
  unfold bulge
  exact (div_lt_one (by positivity)).mpr (by linarith)
lemma bulge_zero (j : ℝ) : bulge j = 0 ↔ j ∈ ({0,1} : Set ℝ) := by
  have h : 1 + (j*(j-1))^2 ≠ 0 := by positivity
  simp [bulge,div_eq_zero_iff,h,sub_eq_zero]
lemma bulge_smooth : ContDiff ℝ ∞ bulge := by
  unfold bulge
  fun_prop (disch := intros; positivity)
def compress (a : ℝ) (z : A) : ℝ :=
  (z.1.1 + a * bulge z.1.2) / (1 + 2*a*bulge z.1.2)
lemma compress_smooth {a : ℝ} (ha : 0 ≤ a) : ContDiff ℝ ∞ (compress a) := by
  have hc : ContDiff ℝ ∞ (fun z : A => bulge z.1.2) :=
    bulge_smooth.comp (contDiff_snd.comp contDiff_fst)
  unfold compress
  fun_prop (disch := intro z; have := bulge_nn z.1.2; positivity)
lemma compress_edge (a : ℝ) (p : B) (hp : p ∈ attachingEdges) :
    compress a (p,0) = p.1 := by
  simp [compress, (bulge_zero p.2).mpr hp.2]
def widen {a : ℝ} (ha : 0 < a) : A ≃ₜ A where
  toFun z := (((1 + 2*a*bulge z.1.2)*z.1.1 - a*bulge z.1.2, z.1.2),z.2)
  invFun z := ((compress a z, z.1.2),z.2)
  left_inv := by
    intro z
    have := bulge_nn z.1.2
    have h : 1 + 2*a*bulge z.1.2 ≠ 0 := by positivity
    simp [compress,h]
  right_inv := by
    intro z
    have := bulge_nn z.1.2
    have h : 1 + 2*a*bulge z.1.2 ≠ 0 := by positivity
    simp only [compress]
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    dsimp
    field_simp
    ring
  continuous_toFun := by
    have hc : Continuous (fun z : A => bulge z.1.2) :=
      bulge_smooth.continuous.comp (continuous_snd.comp continuous_fst)
    fun_prop
  continuous_invFun := by
    have hc := (compress_smooth ha.le).continuous
    fun_prop
lemma widen_bound {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) {z : A} (hz : z ∈ box a) :
    widen ha z ∈ Metric.cthickening a (square ×ˢ ({0} : Set ℝ)) ∧
    compress 1 (widen ha z) ∈ Icc (0 : ℝ) 1 := by
  let v := bulge z.1.2
  have hv : 0 ≤ v := bulge_nn _
  have hav : a*v ≤ a := mul_le_of_le_one_right ha.le (bulge_lt _).le
  have hav' : a*v ≤ v := mul_le_of_le_one_left hv ha₁
  have hs : (widen ha z).1.1 ∈ Icc (- (a*v)) (1+a*v) := by
    change (1 + 2*a*v)*z.1.1 - a*v ∈ _
    have hnon : 0 ≤ 1 + 2*a*v := by positivity
    constructor
    · linarith [mul_nonneg hnon hz.1.1.1]
    · linarith [mul_le_of_le_one_right hnon hz.1.1.2]
  constructor
  · have hs' : (widen ha z).1.1 ∈ Icc (-a) (1+a) :=
      ⟨le_trans (neg_le_neg hav) hs.1, le_trans hs.2 (by gcongr)⟩
    obtain ⟨q,hq,hq'⟩ := nearby ha hs'
    obtain ⟨j,hj,hj'⟩ := nearby ha hz.1.2
    apply Metric.mem_cthickening_of_dist_le _ ((q,j),0) a
      (square ×ˢ ({0} : Set ℝ)) ⟨⟨hq,hj⟩,rfl⟩
    simp only [Prod.dist_eq, Real.dist_eq, sub_zero]
    exact max_le (max_le hq' hj') (abs_le.mpr hz.2)
  · change ((widen ha z).1.1 + 1*v)/(1 + 2*1*v) ∈ _
    constructor
    · exact div_nonneg (by linarith [hs.1]) (by positivity)
    · exact (div_le_one (by positivity)).mpr (by linarith [hs.2])
def corners : Set B := ({0,1} : Set ℝ) ×ˢ ({0,1} : Set ℝ)
lemma inward {a : ℝ} (ha : 0 < a) {p : B} (hp : p ∈ square) :
    (widen ha).symm (p,0) ∈ box a ∧
    (p ∉ corners → (widen ha).symm (p,0) ∈ interior (box a)) := by
  have hn := bulge_nn p.2
  have hd : 0 < 1 + 2*a*bulge p.2 := by positivity
  have h₀ := hp.1.1
  have h₁ := hp.1.2
  have hy : p.2 ∈ Ioo (-a) (1+a) := ⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩
  have ht : (0 : ℝ) ∈ Ioo (-a) a := ⟨neg_lt_zero.mpr ha,ha⟩
  have hv := mul_nonneg ha.le hn
  have hx : compress a (p,0) ∈ Icc (0 : ℝ) 1 := by
    exact ⟨div_nonneg (add_nonneg h₀ hv) hd.le,
      (div_le_one hd).mpr (by dsimp; linarith)⟩
  refine ⟨⟨⟨hx,Ioo_subset_Icc_self hy⟩,Ioo_subset_Icc_self ht⟩,fun h => ?_⟩
  simp only [box,interior_prod_eq,interior_Icc]
  refine ⟨⟨?_,hy⟩,ht⟩
  change (p.1+a*bulge p.2)/(1+2*a*bulge p.2) ∈ Ioo (0 : ℝ) 1
  by_cases hj : bulge p.2 = 0
  · have he : p.1 ∉ ({0,1} : Set ℝ) := fun hs => h ⟨hs,(bulge_zero _).mp hj⟩
    rw [hj,mul_zero,mul_zero,add_zero,add_zero,div_one]
    exact ⟨h₀.lt_of_ne (fun h' => he (Or.inl h'.symm)),h₁.lt_of_ne (fun h' => he (Or.inr h'))⟩
  · have hpos := mul_pos ha (hn.lt_of_ne (Ne.symm hj))
    exact ⟨div_pos (by linarith) hd,(div_lt_one hd).mpr (by linarith)⟩
lemma chart_interior {e : OpenPartialHomeomorph A E3} {S : Set A} (hs : S ⊆ e.source)
    {z : A} (hz : z ∈ S) : e z ∈ interior (e '' S) ↔ z ∈ interior S := by
  have h := hs hz
  constructor
  · intro hi
    have hm := mem_interior_iff_mem_nhds.mp hi
    rw [← e.map_nhds_eq h, Filter.mem_map] at hm
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [e.open_source.mem_nhds h, hm] with w hw hw'
    obtain ⟨v,hv,he⟩ := hw'
    exact (e.injOn (hs hv) hw he) ▸ hv
  · intro hi
    exact interior_maximal (image_mono interior_subset)
      (e.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans hs))
      (mem_image_of_mem _ hi)
lemma corners_edges : corners ⊆ attachingEdges ∩ freeEdges := by
  have h : ({0,1} : Set ℝ) ⊆ Icc 0 1 := by
    intro x hx
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl|rfl <;> simp
  exact fun _ hp => ⟨⟨h hp.1,hp.2⟩,⟨hp.1,h hp.2⟩⟩
lemma tangle_box (hk : IsSmoothKnot K) (hb : IsBand K b) :
    ∃ (a : ℝ) (ha : 0 < a) (e : OpenPartialHomeomorph A E3),
      box a ⊆ e.source ∧
      (∀ p ∈ square, e ((widen ha).symm (p,0)) = b p) ∧
      e '' box a ∩ K = b '' attachingEdges ∧
      e '' box a ∩ bandMove K b = b '' freeEdges ∧
      ∀ p ∉ interior (e '' box a), p ∈ K ↔ p ∈ bandMove K b := by
  obtain ⟨δ,e,hδ,he,hδ'⟩ := clearance hk hb (compress_smooth zero_le_one) (compress_edge 1)
  let a := min δ 1
  have ha : 0 < a := lt_min hδ one_pos
  let f := (widen ha).transOpenPartialHomeomorph e
  have hf : (f : A → E3) = tube b ∘ widen ha := by rw [← he]; rfl
  have hsub (z : A) (hz : z ∈ box a) := hδ' (widen ha z)
    (Metric.cthickening_mono (min_le_left δ 1) _ (widen_bound ha (min_le_right _ _) hz).1)
  have hfs : box a ⊆ f.source := fun z hz => (hsub z hz).1
  have hfb (p : B) (_ : p ∈ square) : f ((widen ha).symm (p,0)) = b p := by
    rw [hf, Function.comp_apply,Homeomorph.apply_symm_apply,tube_zero]
  have hbi : b '' square ⊆ f '' box a := by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨_,(inward ha hp).1,hfb _ hp⟩
  have hK : f '' box a ∩ K = b '' attachingEdges := by
    apply Subset.antisymm
    · rintro _ ⟨⟨z,hz,rfl⟩,hzk⟩
      rw [hf,Function.comp_apply] at hzk ⊢
      have hz' := (hsub z hz).2 (widen_bound ha (min_le_right _ _) hz).2 hzk
      refine ⟨(widen ha z).1,hz'.1,?_⟩
      have ht : (widen ha z).2 = 0 := hz'.2
      simp [tube,ht]
    · rintro _ ⟨p,hp,rfl⟩
      exact ⟨hbi (mem_image_of_mem b (edge_subset hp)),edge_mem hb hp⟩
  have hF := (image_mono (f := b) free_subset).trans hbi
  have hM : f '' box a ∩ bandMove K b = b '' freeEdges := by
    rw [bandMove,inter_union_distrib_left,← inter_sdiff_assoc,hK,sdiff_self,
      empty_union,inter_eq_right.mpr hF]
  refine ⟨a,ha,f,hfs,hfb,hK,hM,?_⟩
  have corner {p : B} (hp : p ∈ square) (h : b p ∉ interior (f '' box a)) : p ∈ corners := by
    by_contra ne
    apply h
    rw [← hfb p hp,chart_interior hfs (inward ha hp).1]
    exact (inward ha hp).2 ne
  intro y hy
  constructor
  · intro hk'
    by_cases h : y ∈ b '' attachingEdges
    · obtain ⟨p,hp,rfl⟩ := h
      exact Or.inr ⟨p,(corners_edges (corner (edge_subset hp) hy)).2,rfl⟩
    · exact Or.inl ⟨hk',h⟩
  · rintro (h|⟨p,hp,rfl⟩)
    · exact h.1
    · exact edge_mem hb (corners_edges (corner (free_subset hp) hy)).1
end
end BandCharts
end
noncomputable section
open ChiralBand
open Filter Set
namespace SphereBand
lemma extend_family {T X : Type*} [TopologicalSpace T] [CompactSpace T]
    [TopologicalSpace X] [T2Space X] (F : T → X ≃ₜ X)
    (hf : Continuous (fun p : T × X => F p.1 p.2))
    (hg : Continuous (fun p : T × X => (F p.1).symm p.2)) :
    Continuous (fun p : T × OnePoint X => (F p.1).onePointCongr p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t,x⟩
  induction x using OnePoint.rec with
  | coe x =>
    rw [ContinuousAt, nhds_prod_eq, OnePoint.nhds_coe_eq, prod_map_right, tendsto_map'_iff,
      ← nhds_prod_eq]
    exact (OnePoint.continuous_coe.comp hf).continuousAt
  | infty =>
    change _ ≤ 𝓝 (OnePoint.infty : OnePoint X)
    rw [OnePoint.le_nhds_infty]
    intro s _ hs
    let L := (fun p : T × X => (F p.1).symm p.2) '' (univ ×ˢ s)
    have hL := (isCompact_univ.prod hs).image hg
    have hU := OnePoint.hasBasis_nhds_infty.mem_of_mem (i := L) ⟨hL.isClosed, hL⟩
    rw [mem_map]
    apply mem_of_superset (continuousAt_snd.preimage_mem_nhds hU)
    rintro ⟨t',x'⟩ hx
    change x' ∈ (↑) '' Lᶜ ∪ {(OnePoint.infty : OnePoint X)} at hx
    rcases hx with ⟨z,hz,rfl⟩ | (rfl : x' = _)
    · refine Or.inl ⟨F t' z, ?_, rfl⟩
      intro h
      exact hz ⟨(t',F t' z), ⟨trivial,h⟩, (F t').symm_apply_apply z⟩
    · exact Or.inr rfl
abbrev Space := OnePoint E3
def toSphere : Space ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  onePointEquivSphereOfFinrankEq (by simp [E3])
def includeSet (A : Set E3) : Set Space := (↑) '' A
lemma extend_isotopy {A B : Set E3} (h : AmbientIsotopic A B) :
    ∃ f : Space ≃ₜ Space, f '' includeSet A = includeSet B ∧
      f OnePoint.infty = OnePoint.infty ∧
      Homotopic (idMap Space) ⟨f, f.continuous⟩ := by
  obtain ⟨F,hf,hg,h0,rfl⟩ := h
  refine ⟨(F 1).onePointCongr, ?_, rfl, ⟨⟨⟨_, extend_family F hf hg⟩, ?_, ?_⟩⟩⟩
  · rw [includeSet, includeSet, Set.image_image, Set.image_image]
    rfl
  · intro x
    induction x using OnePoint.rec with
    | infty => rfl
    | coe x => change (↑(F 0 x) : Space) = ↑x; rw [h0]
  · intro x; rfl
def flipZ (p : E3) : E3 := !₂[p 0, p 1, -p 2]
lemma flipZ_invol : Function.Involutive flipZ := by
  intro p
  ext i
  fin_cases i <;> simp [flipZ]
def mirror : E3 ≃ₜ E3 where
  toFun := flipZ
  invFun := flipZ
  left_inv := flipZ_invol
  right_inv := flipZ_invol
  continuous_toFun := by unfold flipZ; fun_prop
  continuous_invFun := by unfold flipZ; fun_prop
lemma reflected (n : ℤ) : mirror.onePointCongr '' includeSet (torusKnot n) =
    includeSet (torusKnot (-n)) := by
  unfold includeSet torusKnot
  rw [image_image, ← range_comp, ← range_comp]
  congr 1
  funext t
  change (↑(flipZ (torusKnotPoint n t)) : Space) = ↑(torusKnotPoint (-n) t)
  simp [flipZ, torusKnotPoint, neg_mul]
end SphereBand
end
noncomputable section
open ChiralBand
open Filter Set
open LensTower DiskCaps Metric
namespace TorusChart
section
def a : ℝ := sqrt 3
lemma ap : 0 < a := by unfold a; positivity
lemma asq : a^2 = 3 := sq_sqrt (by norm_num)
def xy (x : E3) : ℂ := x 0 + x 1 * Complex.I
def w (x : E3) : ℂ := (‖xy x‖ : ℂ) + x 2 * Complex.I
def cay (u : ℂ) := (u - a) / (u + a)
@[simp] lemma wre (x : E3) : (w x).re = ‖xy x‖ := by simp [w]
@[simp] lemma wim (x : E3) : (w x).im = x 2 := by simp [w]
lemma xycont : Continuous xy := by unfold xy; fun_prop
lemma wcont : Continuous w := by unfold w xy; fun_prop
lemma norm_w (x : E3) : ‖w x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [Complex.sq_norm,Complex.normSq_apply,norm_sq_eq,Fin.sum_univ_succ,xy]
  rw [← sq,Complex.sq_norm]
  simp [Complex.normSq_apply]
  ring
lemma den (u : ℂ) (hu : 0 ≤ u.re) : u + a ≠ 0 := by
  intro he
  have ht := congrArg Complex.re he
  simp at ht
  linarith [ap]
lemma sqdif (u : ℂ) : ‖u + a‖ ^ 2 - ‖u - a‖ ^ 2 = 4 * a * u.re := by
  simp [Complex.sq_norm,Complex.normSq_apply]
  ring
def raw (x : E3) : D := ⟨cay (w x), by
  have hp : 0 ≤ (w x).re := by rw [wre]; positivity
  rw [mem_closedBall_zero_iff,cay,norm_div,div_le_one (norm_pos_iff.mpr (den _ hp))]
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)).mp
  linarith [sqdif (w x),mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) ap.le) hp]⟩
lemma edge (x : E3) : ‖(raw x).val‖ = 1 ↔ xy x = 0 := by
  have hp : 0 ≤ (w x).re := by rw [wre]; positivity
  change ‖cay (w x)‖ = 1 ↔ _
  rw [cay,norm_div,div_eq_one_iff_eq (norm_ne_zero_iff.mpr (den _ hp)),
    ← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2:ℕ) ≠ 0),
    eq_comm,← sub_eq_zero,sqdif,wre]
  simp [ap.ne']
lemma cay_cancel (u : ℂ) (hu : 0 ≤ u.re) :
    cay u ≠ 1 ∧ (a : ℂ) * (1 + cay u) / (1 - cay u) = u := by
  have h := den u hu
  have ha : (a : ℂ) ≠ 0 := by exact_mod_cast ap.ne'
  have he : cay u ≠ 1 := by
    rw [cay, ne_eq,div_eq_one_iff_eq h]
    intro e
    apply ha
    linear_combination -e / 2
  refine ⟨he, (div_eq_iff (sub_ne_zero.mpr (Ne.symm he))).mpr ?_⟩
  unfold cay
  field_simp
  ring
def uncay (s : ℂ) : ℂ := a * (1+s) / (1-s)
lemma uncay_spec (s : ℂ) (hs : ‖s‖ ≤ 1) (hn : s ≠ 1) :
    0 ≤ (uncay s).re ∧ cay (uncay s) = s := by
  have he := sub_ne_zero.mpr hn.symm
  have hm : 0 ≤ (uncay s).re := by
    rw [uncay,Complex.div_re,← add_div]
    apply div_nonneg _ (Complex.normSq_nonneg _)
    simp
    have hh := pow_le_pow_left₀ (norm_nonneg _) hs 2
    rw [Complex.sq_norm,Complex.normSq_apply,one_pow] at hh
    nlinarith [mul_nonneg ap.le (sub_nonneg.mpr hh)]
  refine ⟨hm, (div_eq_iff (den _ hm)).mpr ?_⟩
  unfold uncay
  field_simp
  ring
lemma raw_cont : Continuous raw := by
  exact subtype_mk ((wcont.sub continuous_const).div (wcont.add continuous_const)
    fun x => den _ (by rw [wre]; positivity)) _
lemma raw_limit : Tendsto raw (cocompact E3) (𝓝 oneD) := by
  have hw : Tendsto w (cocompact E3) (cocompact ℂ) := by
    rw [← cobounded_eq_cocompact,← cobounded_eq_cocompact,← tendsto_norm_atTop_iff_cobounded]
    simp_rw [norm_w]
    exact tendsto_norm_cobounded_atTop
  have h : Tendsto (fun x => w x + (a:ℂ)) (cocompact E3) (Bornology.cobounded ℂ) := by
    rw [cobounded_eq_cocompact]
    exact (show Tendsto (Homeomorph.addRight (a:ℂ)) (cocompact ℂ) (cocompact ℂ) from
      (Homeomorph.addRight (a:ℂ)).map_cocompact.le).comp hw
  rw [tendsto_subtype_rng]
  have hh := tendsto_const_nhds (x := (1:ℂ)) (f := cocompact E3) |>.sub
    ((tendsto_inv₀_cobounded.comp h).const_mul (2*(a:ℂ)))
  rw [mul_zero,sub_zero] at hh
  apply hh.congr
  intro x
  change 1 - 2*(a:ℂ)*(w x + a)⁻¹ = cay (w x)
  have hn := den (w x) (by rw [wre]; positivity)
  unfold cay
  field_simp
  ring
structure Adjust where
  f : D ≃ₜ D
  fixed : f oneD = oneD
  boundary : ∀ u, ‖(f u).val‖ = 1 ↔ ‖u.val‖ = 1
variable (d : Adjust)
def first (x : E3) : ℂ := (d.f (raw x)).val
lemma fc : Continuous (first d) := continuous_subtypeVal.comp (d.f.continuous.comp raw_cont)
lemma fl : Tendsto (first d) (cocompact E3) (𝓝 1) := by
  have h := (continuous_subtypeVal.tendsto _).comp ((d.f.continuous.tendsto _).comp raw_limit)
  rw [d.fixed] at h
  exact h
lemma bound (x : E3) : ‖first d x‖ ≤ 1 :=
  mem_closedBall_zero_iff.mp (d.f (raw x)).prop
lemma fe (x : E3) : ‖first d x‖ = 1 ↔ xy x = 0 :=
  (d.boundary _).trans (edge x)
lemma fne (x : E3) : first d x ≠ 1 := by
  intro h
  have he : d.f (raw x) = d.f oneD := by rw [d.fixed]; exact Subtype.ext h
  exact (cay_cancel (w x) (by rw [wre]; positivity)).1
    (congrArg Subtype.val (d.f.injective he))
def second (x : E3) : ℂ :=
  (sqrt (1 - ‖first d x‖^2) : ℂ) * (xy x / ‖xy x‖)
lemma sn (x : E3) : ‖second d x‖ = sqrt (1 - ‖first d x‖^2) := by
  by_cases h : xy x = 0
  · simp [second,h,(fe d x).mpr h]
  · rw [second,norm_mul,norm_div,norm_real,norm_real,norm_of_nonneg
      (sqrt_nonneg _),norm_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr h),
      mul_one]
lemma sc : Continuous (second d) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases h : xy x = 0
  · have hz : second d x = 0 := by simp [second,h]
    have hc : Continuous (fun y => sqrt (1 - ‖first d y‖^2)) :=
      (continuous_const.sub ((fc d).norm.pow 2)).sqrt
    have ht := hc.tendsto x
    rw [ContinuousAt,hz,tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [sn]
    simpa only [(fe d x).mpr h, one_pow, sub_self, Real.sqrt_zero] using ht
  · unfold second
    have hh := fc d
    have hg := xycont
    have hn : (‖xy x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
    fun_prop
lemma sl : Tendsto (second d) (cocompact E3) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [sn]
  have h := (tendsto_const_nhds (x := (1:ℝ)) |>.sub ((fl d).norm.pow 2)).sqrt
  simpa using h
end
section
open SphereBand
variable (d : Adjust)
lemma normV (v : V) : ‖v‖ ^ 2 = ‖v 0‖^2 + ‖v 1‖^2 := by
  simp [norm_sq_eq,Fin.sum_univ_two]
def realize (z u : ℂ) (h : ‖z‖^2 + ‖u‖^2 = 1) : S3 :=
  ⟨!₂[z,u], by
    rw [mem_sphere_zero_iff_norm, ← pow_left_inj₀ (norm_nonneg _) zero_le_one
      (by decide : (2:ℕ) ≠ 0),normV,one_pow]
    exact h⟩
def display (x : E3) : S3 := realize (first d x) (second d x) (by
  have he := pow_le_pow_left₀ (norm_nonneg _) (bound d x) 2
  rw [one_pow] at he
  rw [sn,sq_sqrt (sub_nonneg.mpr he),add_sub_cancel])
def infinity : S3 := realize 1 0 (by simp)
def entire : Space → S3 := OnePoint.rec infinity (display d)
lemma entire_cont : Continuous (entire d) := by
  rw [OnePoint.continuous_iff,coclosedCompact_eq_cocompact]
  have hv : Continuous (fun p : ℂ × ℂ => (!₂[p.1,p.2] : V)) := by fun_prop
  constructor
  · rw [tendsto_subtype_rng]
    exact (hv.tendsto (1,0)).comp ((fl d).prodMk_nhds (sl d))
  · exact subtype_mk (hv.comp ((fc d).prodMk (sc d))) _
lemma w_eq (x y : E3) (h : first d x = first d y) : w x = w y := by
  have he := d.f.injective (Subtype.ext h)
  have hr := congrArg Subtype.val he
  exact (cay_cancel (w x) (by rw [wre];positivity)).2.symm.trans
    ((congrArg uncay hr).trans (cay_cancel (w y) (by rw [wre];positivity)).2)
lemma snpos (x : E3) (hx : xy x ≠ 0) : 0 < sqrt (1 - ‖first d x‖^2) := by
  have h := lt_of_le_of_ne (bound d x) (mt (fe d x).mp hx)
  apply sqrt_pos.2
  nlinarith [norm_nonneg (first d x)]
lemma entire_inj : Injective (entire d) := by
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
      · have hs : (sqrt (1 - ‖first d y‖^2) : ℂ) ≠ 0 := by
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
  · rw [wre,hx,norm_mul,norm_real,norm_of_nonneg hs,hv,mul_one]
  · exact wim x
lemma phase (u : ℂ) : ∃ v : ℂ, ‖v‖ = 1 ∧ (‖u‖ : ℂ) * v = u := by
  by_cases h : u = 0
  · exact ⟨1,norm_one,by simp [h]⟩
  have he : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
  exact ⟨u / ‖u‖,by rw [norm_div,norm_real,norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr h)],mul_div_cancel₀ _ he⟩
lemma entire_surj : Surjective (entire d) := by
  intro y
  have h := sphere_eq y
  by_cases hy : y.val 0 = 1
  · have hz : y.val 1 = 0 := by
      rw [hy,norm_one,one_pow] at h
      apply norm_eq_zero.mp
      nlinarith
    refine ⟨OnePoint.infty,Subtype.ext ?_⟩
    ext i
    fin_cases i <;> [exact hy.symm; exact hz.symm]
  have hbound : ‖y.val 0‖ ≤ 1 := by nlinarith [sq_nonneg ‖y.val 1‖]
  let b : D := ⟨y.val 0,mem_closedBall_zero_iff.mpr hbound⟩
  let c := d.f.symm b
  have hn : c.val ≠ 1 := fun hc => hy (congrArg Subtype.val
    ((d.f.apply_symm_apply b).symm.trans ((congrArg d.f (show c = oneD from Subtype.ext hc)).trans d.fixed)))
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
  have hsqrt : sqrt (1 - ‖first d x‖^2) = ‖y.val 1‖ := by
    rw [hfst,show 1 - ‖y.val 0‖^2 = ‖y.val 1‖^2 by linarith,sqrt_sq (norm_nonneg _)]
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
  fin_cases i <;> [exact hfst; exact hsnd]
def chart : Space ≃ₜ S3 :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (entire d) ⟨entire_inj d,entire_surj d⟩) (entire_cont d)
end
end TorusChart
end
noncomputable section
namespace TorusChart
open DiskCaps Metric ComplexConjugate
def r : ℝ := 2 - sqrt 3
def R : ℝ := sqrt (1/2)
lemma r_pos : 0 < r := by
  unfold r
  nlinarith [sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
lemma r_lt_one : r < 1 := by
  unfold r
  nlinarith [sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), sqrt_nonneg 3]
lemma R_pos : 0 < R := by unfold R; positivity
lemma R_lt_one : R < 1 := by
  unfold R
  nlinarith [sq_sqrt (show (0:ℝ) ≤ 1/2 by norm_num)]
namespace Radial
variable {a b t : ℝ}
def changeRadius (a b t : ℝ) : ℝ :=
  if t ≤ a then t * b / a else b + (t - a) * (1 - b) / (1 - a)
lemma at_mark (ha : 0 < a) : changeRadius a b a = b := by
  rw [changeRadius, ite_eq_left le_rfl]
  field_simp
lemma at_zero (ha : 0 < a) : changeRadius a b 0 = 0 := by
  rw [changeRadius, ite_eq_left ha.le, zero_mul, zero_div]
lemma at_one (ha : a < 1) : changeRadius a b 1 = 1 := by
  rw [changeRadius, ite_eq_right ha.not_ge]
  have : 1 - a ≠ 0 := sub_ne_zero.mpr ha.ne'
  field_simp
  ring
lemma change_cont (ha : 0 < a) (b : ℝ) : Continuous (changeRadius a b) := by
  unfold changeRadius
  apply continuous_if_le continuous_id continuous_const
  · fun_prop
  · fun_prop
  · intro t ht
    change t = a at ht
    rw [ht, sub_self, zero_mul, zero_div, add_zero]
    field_simp
lemma low (ha : 0 < a) (hb : 0 < b) (ht : t ≤ a) : t * b / a ≤ b :=
  (div_le_iff₀ ha).mpr (by rw [mul_comm b]; exact mul_le_mul_of_nonneg_right ht hb.le)
lemma positive (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1) (ht : 0 < t) :
    0 < changeRadius a b t := by
  rw [changeRadius]
  split
  · positivity
  · rename_i h
    have := sub_pos.mpr (lt_of_not_ge h)
    have := sub_pos.mpr ha'
    have := sub_pos.mpr hb'
    positivity
lemma le_one (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1) (ht : t ≤ 1) :
    changeRadius a b t ≤ 1 := by
  rw [changeRadius]
  split
  · rename_i h
    exact (low ha hb h).trans hb'.le
  · rw [← le_sub_iff_add_le', div_le_iff₀ (sub_pos.mpr ha')]
    rw [mul_comm (1 - b)]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_right ht _) (sub_nonneg.mpr hb'.le)
lemma undo (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1) (t : ℝ) :
    changeRadius b a (changeRadius a b t) = t := by
  by_cases h : t ≤ a
  · rw [changeRadius, changeRadius, ite_eq_left h, ite_eq_left (low ha hb h)]
    field_simp
  · have hu := sub_pos.mpr (lt_of_not_ge h)
    have hv := sub_pos.mpr ha'
    have hw := sub_pos.mpr hb'
    have hl : b < b + (t - a) * (1 - b) / (1 - a) := by
      exact lt_add_of_pos_right _ (by positivity)
    rw [changeRadius, changeRadius, ite_eq_right h, ite_eq_right hl.not_ge, add_sub_cancel_left]
    field_simp
    ring
def turn (q : ℝ) (z : ℂ) := (z + q) / (1 + q * z)
variable {q : ℝ} {z : ℂ}
lemma denom (hq : |q| < 1) (hz : ‖z‖ = 1) : 1 + (q : ℂ) * z ≠ 0 := by
  intro h
  have e : (q : ℂ) * z = -1 := eq_neg_of_add_eq_zero_right h
  have hh := congrArg norm e
  rw [norm_mul, norm_real, norm_eq_abs, hz, mul_one, norm_neg, norm_one] at hh
  exact hq.ne hh
lemma turn_unit (hq : |q| < 1) (hz : ‖z‖ = 1) : ‖turn q z‖ = 1 := by
  have he : 1 + (q : ℂ) * z = z * conj (z + q) := by
    rw [map_add, conj_ofReal, mul_add, Complex.mul_conj', hz]
    simp [mul_comm]
  rw [turn, norm_div, div_eq_iff (norm_ne_zero_iff.mpr (denom hq hz)), one_mul, he,
    norm_mul, hz, one_mul, Complex.norm_conj]
lemma turn_undo (hq : |q| < 1) (hz : ‖z‖ = 1) : turn (-q) (turn q z) = z := by
  have hu := turn_unit hq hz
  have hq' : |-q| < 1 := by rwa [abs_neg]
  rw [turn, div_eq_iff (denom hq' hu), Complex.ofReal_neg]
  have h : turn q z * (1 + (q : ℂ) * z) = z + q :=
    div_mul_cancel₀ _ (denom hq hz)
  linear_combination h
def move (a b q : ℝ) (z : ℂ) : ℂ :=
  (changeRadius a b ‖z‖ : ℂ) * turn q (z / (‖z‖ : ℂ))
lemma move_zero (ha : 0 < a) (b q : ℝ) : move a b q 0 = 0 := by
  rw [move, norm_zero, at_zero ha, Complex.ofReal_zero, zero_mul]
lemma normalized (hz : z ≠ 0) : ‖z / (‖z‖ : ℂ)‖ = 1 := by
  rw [norm_div, norm_real, norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr hz)]
lemma move_norm (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1)
    (hq : |q| < 1) (z : ℂ) :
    ‖move a b q z‖ = changeRadius a b ‖z‖ := by
  by_cases hz : z = 0
  · subst z
    rw [move_zero ha, norm_zero, at_zero ha]
  have hl := positive ha ha' hb hb' (norm_pos_iff.mpr hz)
  rw [move, norm_mul, turn_unit hq (normalized hz), mul_one, norm_real,
    norm_of_nonneg hl.le]
lemma move_continuous (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1)
    (hq : |q| < 1) : Continuous (move a b q) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z = 0
  · subst z
    rw [ContinuousAt, move_zero ha, tendsto_zero_iff_norm_tendsto_zero]
    simp only [move_norm ha ha' hb hb' hq]
    simpa only [Function.comp_apply, norm_zero, at_zero ha] using!
      (((change_cont ha b).comp (continuous_norm (E := ℂ))).tendsto 0)
  · have hd : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    have hw := denom hq (normalized hz)
    have hc := change_cont ha b
    unfold move turn
    fun_prop
lemma move_undo (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1)
    (hq : |q| < 1) (z : ℂ) : move b a (-q) (move a b q z) = z := by
  by_cases hz : z = 0
  · subst z
    rw [move_zero ha, move_zero hb]
  have hl := positive ha ha' hb hb' (norm_pos_iff.mpr hz)
  have hc := ofReal_ne_zero.mpr hl.ne'
  rw [move, move_norm ha ha' hb hb' hq, undo ha ha' hb hb', move,
    mul_div_cancel_left₀ _ hc, turn_undo hq (normalized hz),
    mul_div_cancel₀ _ (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]
def disk (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1)
    (hq : |q| < 1) (z : D) : D := ⟨move a b q z.val, by
  rw [mem_closedBall_zero_iff, move_norm ha ha' hb hb' hq]
  exact le_one ha ha' hb hb' (mem_closedBall_zero_iff.mp z.prop)⟩
def homeo (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1)
    (hq : |q| < 1) : D ≃ₜ D where
  toFun := disk ha ha' hb hb' hq
  invFun := disk hb hb' ha ha' (show |-q| < 1 by rwa [abs_neg])
  left_inv z := Subtype.ext (move_undo ha ha' hb hb' hq z.val)
  right_inv z := Subtype.ext (by
    have e := move_undo hb hb' ha ha' (show |-q| < 1 by rwa [abs_neg]) z.val
    rw [neg_neg] at e
    exact e)
  continuous_toFun :=
    ((move_continuous ha ha' hb hb' hq).comp continuous_subtypeVal).subtype_mk _
  continuous_invFun :=
    ((move_continuous hb hb' ha ha' (show |-q| < 1 by rwa [abs_neg])).comp
      continuous_subtypeVal).subtype_mk _
end Radial
open Radial
lemma abs_r : |r| < 1 := by rw [abs_of_pos r_pos]; exact r_lt_one
lemma abs_neg_r : |-r| < 1 := by rw [abs_neg]; exact abs_r
lemma R_sq : R ^ 2 = 1/2 := sq_sqrt (by norm_num)
def adjust : D ≃ₜ D := homeo r_pos r_lt_one R_pos R_lt_one abs_neg_r
lemma adjust_norm (x : D) :
    ‖(adjust x).val‖ = changeRadius r R ‖x.val‖ :=
  move_norm r_pos r_lt_one R_pos R_lt_one abs_neg_r x.val
lemma adjust_boundary (x : D) :
    ‖(adjust x).val‖ = 1 ↔ ‖x.val‖ = 1 := by
  rw [adjust_norm]
  constructor
  · intro h
    rw [← undo r_pos r_lt_one R_pos R_lt_one ‖x.val‖, h, at_one R_lt_one]
  · intro h
    rw [h, at_one r_lt_one]
lemma adjust_one : adjust oneD = oneD := by
  apply Subtype.ext
  change move r R (-r) 1 = 1
  rw [move, norm_one, at_one r_lt_one, ofReal_one, div_one, one_mul, turn]
  exact (div_eq_iff (denom abs_neg_r norm_one)).mpr (by ring)
lemma adjust_on (x : D) (v : ℂ) (hv : ‖v‖ = 1)
    (hx : x.val = (r : ℂ) * ((v + r) / (1 + r * v))) :
    (adjust x).val = (R : ℂ) * v := by
  change x.val = (r : ℂ) * turn r v at hx
  have hw : ‖x.val‖ = r := by
    rw [hx, norm_mul, turn_unit abs_r hv, mul_one, norm_real,
      norm_of_nonneg r_pos.le]
  change move r R (-r) x.val = _
  rw [move, hw, at_mark r_pos, hx,
    mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr r_pos.ne'), turn_undo abs_r hv]
end TorusChart
end
noncomputable section
open LensTower Metric Set
namespace LensBranch
abbrev W := ℂ × ℂ
def weight (w : W) : ℝ := ‖w.1‖^2 + 4*‖w.2‖^9
abbrev Base := {w : W // weight w = 1}
def left (x : V) : ℂ := x 0
def right (x : V) : ℂ := conj (x 1)
def pair (s p : ℂ) : V := !₂[s,conj p]
@[simp] lemma left_pair (s p : ℂ) : left (pair s p) = s := rfl
@[simp] lemma right_pair (s p : ℂ) : right (pair s p) = p := by
  change conj (conj p) = p
  simp
lemma coord_ext {x y : V} (h : left x = left y) (h' : right x = right y) : x = y := by
  ext i
  fin_cases i
  · exact h
  · exact (starRingEnd ℂ).injective h'
def swap (x : V) : V := pair (right x) (left x)
@[simp] lemma left_swap (x : V) : left (swap x) = right x := rfl
@[simp] lemma right_swap (x : V) : right (swap x) = left x := right_pair _ _
@[simp] lemma norm_swap (x : V) : ‖swap x‖ = ‖x‖ := by
  have norm_formula (v : V) : ‖v‖ ^ 2 = ‖left v‖ ^ 2 + ‖right v‖ ^ 2 := by
    simp [norm_sq_eq, Fin.sum_univ_two,left,right]
  have h : ‖swap x‖^2 = ‖x‖^2 := by rw [norm_formula,norm_formula,left_swap,right_swap,add_comm]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
def exchange (x : S3) : S3 :=
  ⟨swap x.val,mem_sphere_zero_iff_norm.mpr ((norm_swap _).trans
    (mem_sphere_zero_iff_norm.mp x.prop))⟩
@[simp] lemma left_mul (z : ℂ) (x : V) : left (z • x) = z * left x := rfl
@[simp] lemma right_mul (z : ℂ) (x : V) : right (z • x) = conj z * right x :=
  map_mul (starRingEnd ℂ) z (x 1)
def raw (x : V) : W := (left x ^ 9 + right x ^ 9, left x * right x)
@[simp] lemma raw_swap (x : V) : raw (swap x) = raw x := by
  simp [raw,add_comm,mul_comm]
lemma root_pow (g : G) : (g.val : ℂ)^9 = 1 := by
  simpa using congrArg Units.val ((mem_rootsOfUnity 9 g.val).mp g.prop)
lemma root_cancel (g : G) : conj (g.val : ℂ) * g.val = 1 := by
  rw [Complex.conj_mul',Complex.norm_eq_one_of_mem_rootsOfUnity g.prop]
  simp
lemma raw_mul (g : G) (x : V) : raw ((g.val : ℂ) • x) = raw x := by
  simp only [raw,left_mul,right_mul,mul_pow,← map_pow,root_pow,map_one,one_mul]
  congr 1
  calc
    _ = (conj (g.val : ℂ) * g.val) * (left x * right x) := by ring
    _ = _ := by rw [root_cancel,one_mul]
lemma raw_scale (r : ℝ) (x : V) : raw ((r : ℂ) • x) =
    ((r : ℂ)^9 * (raw x).1, (r : ℂ)^2 * (raw x).2) := by
  simp only [raw,left_mul,right_mul,conj_ofReal]
  ext <;> ring
lemma weight_scale {r : ℝ} (hr : 0 < r) (x : V) :
    weight (raw ((r : ℂ) • x)) = r^18 * weight (raw x) := by
  rw [raw_scale]
  simp only [weight,norm_mul,norm_pow,norm_real,norm_of_nonneg hr.le]
  ring
lemma weight_pos {x : V} (hx : x ≠ 0) : 0 < weight (raw x) := by
  by_cases hz : left x * right x = 0
  · have h : left x ^ 9 + right x ^ 9 ≠ 0 := by
      intro he
      apply hx
      rcases mul_eq_zero.mp hz with h|h
      · simp [h] at he
        exact coord_ext h (he.trans (by simp [right]))
      · simp [h] at he
        exact coord_ext he (h.trans (by simp [right]))
    unfold weight raw
    dsimp
    positivity
  · unfold weight raw
    dsimp
    positivity
lemma raw_surj : Surjective raw := by
  rintro ⟨s,p⟩
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (s^2-4*p^9) (by decide : 0 < 2)
  let a := (s+d)/2
  let b := (s-d)/2
  have hab : a*b = p^9 := by dsimp [a,b]; linear_combination -hd/4
  have hs : a+b = s := by dsimp [a,b]; ring
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 9)
  have hv : ∃ v : ℂ, v^9 = b ∧ u*v = p := by
    by_cases h : u = 0
    · obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq b (by decide : 0 < 9)
      have hp : p^9 = 0 := by rw [← hab,←hu,h]; simp
      exact ⟨v,hv,by rw [h,zero_mul,eq_zero_of_pow_eq_zero hp]⟩
    · refine ⟨p/u,?_,by field_simp⟩
      rw [div_pow,div_eq_iff (pow_ne_zero 9 h),hu,mul_comm b,hab]
  obtain ⟨v,hv,hp⟩ := hv
  exact ⟨pair u v,by simp only [raw,left_pair,right_pair,hu,hv,hp,hs]⟩
lemma roots_eq {a b : ℂ} (h : a^9 = b^9) : ∃ g : G, a = (g.val : ℂ) * b := by
  by_cases hb : b = 0
  · rw [hb,zero_pow (by decide : 9 ≠ 0)] at h
    exact ⟨1,by rw [hb,mul_zero,eq_zero_of_pow_eq_zero h]⟩
  · have hd : (a/b)^9 = 1 := by rw [div_pow,h,div_self (pow_ne_zero _ hb)]
    exact ⟨rootsOfUnity.mkOfPowEq _ hd,(div_mul_cancel₀ a hb).symm⟩
lemma same_order {x y : V} (hl : left x ^ 9 = left y ^ 9)
    (hr : right x ^ 9 = right y ^ 9)
    (hp : left x * right x = left y * right y) :
    ∃ g : G, x = (g.val : ℂ) • y := by
  by_cases hy : left y = 0
  · have hx : left x = 0 := by simpa [hy] using hl
    have hr' := congrArg (starRingEnd ℂ) hr
    simp only [map_pow] at hr'
    obtain ⟨g,hg⟩ := roots_eq hr'
    refine ⟨g,coord_ext (by rw [left_mul,hx,hy,mul_zero]) ?_⟩
    simpa [right_mul,right] using congrArg (starRingEnd ℂ) hg
  obtain ⟨g,hg⟩ := roots_eq hl
  refine ⟨g,coord_ext (by rw [left_mul,hg]) ?_⟩
  rw [right_mul]
  rw [hg] at hp
  apply mul_left_cancel₀ (mul_ne_zero (Units.ne_zero g.val) hy)
  rw [hp]
  calc
    _ = (conj (g.val : ℂ)*g.val) * (left y * right y) := by rw [root_cancel,one_mul]
    _ = _ := by ring
lemma raw_fibers {x y : V} (h : raw x = raw y) :
    (∃ g : G, x = (g.val : ℂ) • y) ∨ (∃ g : G, x = (g.val : ℂ) • swap y) := by
  have hs : left x ^ 9 + right x ^ 9 = left y ^ 9 + right y ^ 9 := congrArg Prod.fst h
  have hp : left x * right x = left y * right y := congrArg Prod.snd h
  have hq := congrArg (fun t : ℂ => t^9) hp
  simp only [mul_pow] at hq
  have hz : (left x ^ 9 - left y ^ 9)*(left x ^ 9 - right y ^ 9) = 0 := by
    linear_combination (left x ^ 9)*hs - hq
  rcases mul_eq_zero.mp hz with h₁|h₁
  · exact Or.inl (same_order (sub_eq_zero.mp h₁) (by linear_combination hs-h₁) hp)
  · right
    apply same_order
    · rw [left_swap]
      exact sub_eq_zero.mp h₁
    · rw [right_swap]
      linear_combination hs-h₁
    · rw [left_swap,right_swap,mul_comm (right y)]
      exact hp
def radius (x : S3) : ℝ := (weight (raw x.val))⁻¹ ^ (((18 : ℕ) : ℝ)⁻¹)
lemma radius_pos (x : S3) : 0 < radius x :=
  Real.rpow_pos_of_pos (inv_pos.mpr (weight_pos (DiskCaps.vne x))) _
lemma radius_pow (x : S3) : radius x ^ 18 = (weight (raw x.val))⁻¹ :=
  Real.rpow_inv_natCast_pow (inv_pos.mpr (weight_pos (DiskCaps.vne x))).le (by decide)
def raised (x : S3) : V := (radius x : ℂ) • x.val
def onSphere (x : S3) : Base := ⟨raw (raised x), by
  rw [raised,weight_scale (radius_pos x),radius_pow,inv_mul_cancel₀ (weight_pos (DiskCaps.vne x)).ne']⟩
lemma onSphere_smul (g : G) (x : S3) : onSphere (g • x) = onSphere x := by
  have hr : radius (g • x) = radius x := by
    change (weight (raw ((g.val : ℂ) • x.val)))⁻¹ ^ _ = _
    rw [raw_mul]
    rfl
  apply Subtype.ext
  change raw (raised (g • x)) = raw (raised x)
  simp only [raised,hr]
  change raw ((radius x : ℂ) • (g.val : ℂ) • x.val) = _
  rw [smul_comm,raw_mul]
def branchMap : L9 → Base := Quotient.lift onSphere (by
  intro x y h
  obtain ⟨g,rfl⟩ := (show ∃ g : G, g • y = x from h)
  exact onSphere_smul g y)
@[simp] lemma branchMap_q9 (x : S3) : branchMap (q9 x) = onSphere x := rfl
lemma cont_raw : Continuous raw := by
  unfold raw left right
  fun_prop
lemma cont_weight : Continuous weight := by
  unfold weight
  fun_prop
lemma cont_radius : Continuous radius := by
  have hc := cont_weight.comp (cont_raw.comp
    (continuous_subtypeVal (p := fun v : V => v ∈ sphere 0 1)))
  exact (hc.inv₀ (fun x => (weight_pos (DiskCaps.vne x)).ne')).rpow_const
    (fun x => Or.inl (inv_ne_zero (weight_pos (DiskCaps.vne x)).ne'))
lemma cont_onSphere : Continuous onSphere :=
  (cont_raw.comp ((continuous_ofReal.comp cont_radius).smul
    continuous_subtypeVal)).subtype_mk _
lemma cont_branchMap : Continuous branchMap :=
  covering9.toIsQuotientMap.continuous_iff.mpr cont_onSphere
lemma branchMap_surj : Surjective branchMap := by
  intro w
  obtain ⟨v,hv⟩ := raw_surj w.val
  have h₀ : weight (raw v) = 1 := hv ▸ w.prop
  have hn : 0 < ‖v‖ := by
    apply norm_pos_iff.mpr
    intro he
    simp [he,raw,weight,left,right] at h₀
  let x : S3 := ⟨((‖v‖⁻¹ : ℝ) : ℂ) • v,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,norm_real,norm_of_nonneg (inv_pos.mpr hn).le,
      inv_mul_cancel₀ hn.ne'])⟩
  have hw : weight (raw x.val) = (‖v‖⁻¹)^18 := by
    exact (weight_scale (inv_pos.mpr hn) v).trans (by rw [h₀,mul_one])
  have hr : radius x = ‖v‖ := by
    apply (pow_left_inj₀ (radius_pos x).le hn.le (by decide : 18 ≠ 0)).mp
    rw [radius_pow,hw,inv_pow,inv_inv]
  have hra : raised x = v := by
    change (radius x : ℂ) • ((‖v‖⁻¹ : ℝ) : ℂ) • v = v
    rw [hr,ofReal_inv,smul_inv_smul₀ (ofReal_ne_zero.mpr hn.ne')]
  refine ⟨q9 x,Subtype.ext ?_⟩
  change raw (raised x) = w.val
  rwa [hra]
lemma branch_quot : IsQuotientMap branchMap :=
  .of_surjective_continuous branchMap_surj cont_branchMap
lemma raised_exchange (x : S3) : raised (exchange x) = swap (raised x) := by
  have hr : radius (exchange x) = radius x := by
    unfold radius
    change (weight (raw (swap x.val)))⁻¹ ^ _ = _
    rw [raw_swap]
  change (radius (exchange x) : ℂ) • swap x.val = swap ((radius x : ℂ) • x.val)
  rw [hr]
  apply coord_ext <;> simp only [left_mul, right_mul, left_swap, right_swap, conj_ofReal]
lemma onSphere_exchange (x : S3) : onSphere (exchange x) = onSphere x := by
  apply Subtype.ext
  change raw (raised (exchange x)) = raw (raised x)
  rw [raised_exchange,raw_swap]
lemma raised_norm (x : S3) : ‖raised x‖ = radius x := by
  rw [raised,norm_smul,norm_real,norm_of_nonneg (radius_pos x).le,
    mem_sphere_zero_iff_norm.mp x.prop,mul_one]
lemma raised_orbit {x y : S3} (g : G) (hg : raised x = (g.val : ℂ) • raised y) :
    q9 x = q9 y := by
  have he := congrArg norm hg
  rw [raised_norm,norm_smul,Complex.norm_eq_one_of_mem_rootsOfUnity g.prop,one_mul,
    raised_norm] at he
  apply covering9.apply_eq_iff_mem_orbit.mpr
  refine ⟨g,Subtype.ext ?_⟩
  change (g.val : ℂ) • y.val = x.val
  rw [raised,raised,he,smul_comm (g.val : ℂ)] at hg
  exact (smul_right_injective V (ofReal_ne_zero.mpr (radius_pos y).ne') hg).symm
lemma branch_fiber (x : S3) :
    branchMap ⁻¹' {onSphere x} = {q9 x,q9 (exchange x)} := by
  ext z
  obtain ⟨y,rfl⟩ := covering9.toIsQuotientMap.surjective z
  change onSphere y = onSphere x ↔ q9 y = q9 x ∨ q9 y = q9 (exchange x)
  constructor
  · intro h
    have he := congrArg Subtype.val h
    rcases raw_fibers he with ⟨g,hg⟩|⟨g,hg⟩
    · exact Or.inl (raised_orbit g hg)
    · rw [← raised_exchange] at hg
      exact Or.inr (raised_orbit g hg)
  · intro h
    change branchMap (q9 y) = _
    rcases h with h|h
    · rw [h,branchMap_q9]
    · rw [h,branchMap_q9,onSphere_exchange]
def branch : Set Base := {w | w.val.1^2 = 4*w.val.2^9}
lemma branch_iff (x : S3) : onSphere x ∈ branch ↔ q9 x = q9 (exchange x) := by
  have he : onSphere x ∈ branch ↔ left (raised x)^9 = right (raised x)^9 := by
    change (left (raised x)^9+right (raised x)^9)^2 =
      4*(left (raised x)*right (raised x))^9 ↔ _
    rw [mul_pow]
    constructor
    · intro h
      apply sub_eq_zero.mp
      apply eq_zero_of_pow_eq_zero (n := 2)
      linear_combination h
    · intro h
      rw [h]
      ring
  rw [he]
  constructor
  · intro heq
    have ho : ∃ g : G, raised x = (g.val : ℂ) • raised (exchange x) := by
      rw [raised_exchange]
      exact same_order (by rw [left_swap,heq]) (by rw [right_swap,heq])
        (by rw [left_swap,right_swap,mul_comm])
    obtain ⟨g,hg⟩ := ho
    exact raised_orbit g hg
  · intro h
    obtain ⟨g,hg⟩ := covering9.apply_eq_iff_mem_orbit.mp h
    have hx : (g.val : ℂ) • swap x.val = x.val := congrArg Subtype.val hg
    have hl := congrArg left hx
    rw [left_mul,left_swap] at hl
    rw [raised,left_mul,right_mul,conj_ofReal,← hl,
      mul_pow,mul_pow,mul_pow,root_pow,one_mul]
def phase (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)
@[simp] lemma norm_phase (t : ℝ) : ‖phase t‖ = 1 := Complex.norm_exp_ofReal_mul_I t
lemma circle_mem {z w : ℂ} (h : ‖z‖^2 + ‖w‖^2 = 1) : (!₂[z,w] : V) ∈ sphere 0 1 := by
  rw [mem_sphere_zero_iff_norm,← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    norm_sq_eq,Fin.sum_univ_two,one_pow]
  exact h
lemma phase_pow (t : ℝ) (n : ℕ) :
    phase t ^ n = Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I) := by
  rw [phase, ← Complex.exp_natCast_mul, mul_assoc]
def standard (t : ℝ) : S3 :=
  ⟨!₂[(sqrt (1/2) : ℂ) * Complex.exp (9 * (t : ℂ) * Complex.I),
      (sqrt (1/2) : ℂ) * Complex.exp (2 * (t : ℂ) * Complex.I)], by
    apply circle_mem
    have h9 := phase_pow t 9
    have h2 := phase_pow t 2
    norm_num at h9 h2
    rw [← h9,← h2,norm_mul,norm_mul,norm_pow,norm_pow,norm_phase,
      Complex.norm_of_nonneg (sqrt_nonneg _)]
    norm_num [sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]⟩
lemma standard_zero (t : ℝ) : (standard t).val 0 =
    (sqrt (1/2) : ℂ) * Complex.exp (9 * (t : ℂ) * Complex.I) := rfl
lemma standard_one (t : ℝ) : (standard t).val 1 =
    (sqrt (1/2) : ℂ) * Complex.exp (2 * (t : ℂ) * Complex.I) := rfl
def factor (r : ℝ) : ℝ := 2*(sqrt r)^7
lemma factor_nn (r : ℝ) : 0 ≤ factor r := by unfold factor; positivity
lemma factor_pos {r : ℝ} (hr : 0 < r) : 0 < factor r := by unfold factor; positivity
lemma factor_sq {r : ℝ} (hr : 0 ≤ r) : (factor r * r)^2 = 4*r^9 := by
  unfold factor
  rw [mul_pow,mul_pow,← pow_mul,(show 7 * 2 = 2 * 7 by decide),pow_mul,sq_sqrt hr]
  ring
def radial (p : ℂ) : ℂ := (factor ‖p‖ : ℂ) * p
lemma norm_radial (p : ℂ) : ‖radial p‖ = factor ‖p‖ * ‖p‖ := by
  rw [radial,norm_mul,Complex.norm_of_nonneg (factor_nn _)]
lemma norm_radial_sq (p : ℂ) : ‖radial p‖^2 = 4*‖p‖^9 := by
  rw [norm_radial,factor_sq (norm_nonneg _)]
lemma radial_inj : Injective radial := by
  intro p q h
  have he := congrArg (fun z : ℂ => ‖z‖^2) h
  simp only [norm_radial_sq] at he
  have hn := (pow_left_inj₀ (norm_nonneg p) (norm_nonneg q) (by decide : 9 ≠ 0)).mp
    (mul_left_cancel₀ (by norm_num : (4 : ℝ) ≠ 0) he)
  by_cases hq : q = 0
  · rw [hq,norm_zero] at hn
    exact (norm_eq_zero.mp hn).trans hq.symm
  · rw [radial,radial,hn] at h
    exact mul_left_cancel₀ (ofReal_ne_zero.mpr (factor_pos (norm_pos_iff.mpr hq)).ne') h
lemma radial_surj : Surjective radial := by
  intro w
  by_cases hw : w = 0
  · exact ⟨0,by simp [radial,hw]⟩
  let r := (‖w‖^2 / 4)^(((9 : ℕ) : ℝ)⁻¹)
  have hr : 0 < r := Real.rpow_pos_of_pos (by positivity) _
  have hpow : r^9 = ‖w‖^2 / 4 := Real.rpow_inv_natCast_pow (by positivity) (by decide)
  have hn : factor r * r = ‖w‖ := by
    apply (sq_eq_sq₀ (mul_nonneg (factor_nn r) hr.le) (norm_nonneg _)).mp
    rw [factor_sq hr.le,hpow]
    ring
  have hf := factor_pos hr
  have he : ‖w / (factor r : ℂ)‖ = r := by
    rw [norm_div,Complex.norm_of_nonneg hf.le,← hn,mul_div_cancel_left₀ _ hf.ne']
  exact ⟨w / (factor r : ℂ),by rw [radial,he,mul_div_cancel₀ _
    (ofReal_ne_zero.mpr hf.ne')]⟩
def toSphere (w : Base) : S3 := ⟨!₂[w.val.1, radial w.val.2],
  circle_mem (by rw [norm_radial_sq]; exact w.prop)⟩
lemma cont_toSphere : Continuous toSphere := by
  apply subtype_mk
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
  apply continuous_pi
  intro i
  have hr : Continuous radial := by unfold radial factor; fun_prop
  fin_cases i
  · exact continuous_subtypeVal.fst
  · exact hr.comp continuous_subtypeVal.snd
lemma toSphere_bij : Bijective toSphere := by
  constructor
  · intro v w h
    exact Subtype.ext (Prod.ext (congrArg (fun x : S3 => x.val 0) h)
      (radial_inj (congrArg (fun x : S3 => x.val 1) h)))
  · intro x
    obtain ⟨p,hp⟩ := radial_surj (x.val 1)
    have he : weight (x.val 0,p) = 1 := by
      change ‖x.val 0‖^2 + 4*‖p‖^9 = 1
      rw [← norm_radial_sq,hp,← Fin.sum_univ_two (fun i => ‖x.val i‖^2),
        ← norm_sq_eq,mem_sphere_zero_iff_norm.mp x.prop,one_pow]
    refine ⟨⟨(x.val 0,p),he⟩,Subtype.ext ?_⟩
    ext i
    fin_cases i
    · rfl
    · exact hp
def sphereHomeo : Base ≃ₜ S3 := by
  letI : CompactSpace Base := ⟨by
    rw [← branchMap_surj.range_eq]
    exact isCompact_range cont_branchMap⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective toSphere toSphere_bij)
    cont_toSphere
lemma sphere_zero (w : Base) : (sphereHomeo w).val 0 = w.val.1 := rfl
lemma sphere_one (w : Base) : (sphereHomeo w).val 1 = radial w.val.2 := rfl
lemma branch_norm {w : Base} (h : w ∈ branch) :
    ‖w.val.1‖ = sqrt (1/2) ∧ factor ‖w.val.2‖ * ‖w.val.2‖ = sqrt (1/2) := by
  change w.val.1^2 = 4*w.val.2^9 at h
  have hn := congrArg norm h
  rw [norm_pow,norm_mul,norm_pow] at hn
  norm_num at hn
  have hw : ‖w.val.1‖^2 + 4*‖w.val.2‖^9 = 1 := w.prop
  constructor
  · rw [← sq_eq_sq₀ (norm_nonneg _) (sqrt_nonneg _),sq_sqrt (by norm_num)]
    linarith
  · rw [← sq_eq_sq₀ (mul_nonneg (factor_nn _) (norm_nonneg _)) (sqrt_nonneg _),
      factor_sq (norm_nonneg _), sq_sqrt (by norm_num)]
    linarith
def c : ℝ := sqrt (1/2)
def d : ℝ := (1/8 : ℝ)^(((9 : ℕ) : ℝ)⁻¹)
lemma c_pos : 0 < c := by unfold c; positivity
lemma d_pos : 0 < d := by unfold d; positivity
lemma c_sq : c^2 = 1/2 := sq_sqrt (by norm_num)
lemma d_pow : d^9 = 1/8 := Real.rpow_inv_natCast_pow (by norm_num) (by decide)
lemma c_d : (c : ℂ)^2 = 4*(d : ℂ)^9 := by
  rw [← ofReal_pow, ← ofReal_pow, c_sq,d_pow]
  norm_num
def knotPoint (t : ℝ) : Base :=
  ⟨((c : ℂ)*phase t^9, (d : ℂ)*phase t^2), by
    simp only [weight,norm_mul,norm_pow,norm_phase,Complex.norm_of_nonneg c_pos.le,
      Complex.norm_of_nonneg d_pos.le,one_pow,mul_one,c_sq,d_pow]
    norm_num⟩
lemma knotPoint_mem (t : ℝ) : knotPoint t ∈ branch := by
  change ((c : ℂ)*phase t^9)^2 = 4*((d : ℂ)*phase t^2)^9
  rw [mul_pow,mul_pow,c_d]
  ring
lemma sphere_knotPoint (t : ℝ) : sphereHomeo (knotPoint t) = standard t := by
  apply Subtype.ext
  ext i
  fin_cases i
  · rw [Fin.zero_eta,sphere_zero,standard_zero]
    change (c : ℂ)*phase t^9 = (c : ℂ)*_
    norm_num [phase_pow]
  · change (sphereHomeo (knotPoint t)).val 1 = (standard t).val 1
    rw [sphere_one,standard_one]
    have h := (branch_norm (knotPoint_mem t)).2
    have hd : ‖(knotPoint t).val.2‖ = d := by
      change ‖(d : ℂ)*phase t^2‖ = d
      rw [norm_mul,norm_pow,norm_phase,Complex.norm_of_nonneg d_pos.le,one_pow,mul_one]
    rw [hd] at h
    rw [radial,hd]
    change (factor d : ℂ)*((d : ℂ)*phase t^2) = _
    rw [← mul_assoc,← ofReal_mul,h]
    norm_num [phase_pow]
lemma phase_exists {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (he : a^2 = b^9) :
    ∃ t : ℝ, phase t ^ 9 = a ∧ phase t ^ 2 = b := by
  let z := a/b^4
  have hb₀ : b ≠ 0 := norm_ne_zero_iff.mp (hb.symm ▸ one_ne_zero)
  have hz : ‖z‖ = 1 := by rw [show z = _ from rfl,norm_div,norm_pow,ha,hb,one_pow,div_one]
  have hz₂ : z^2 = b := by
    rw [show z = a/b^4 from rfl,div_pow,he,div_eq_iff (by positivity)]
    ring
  have hz₉ : z^9 = a := by
    calc
      _ = z * (z^2)^4 := by ring
      _ = a := by rw [hz₂]; exact div_mul_cancel₀ _ (pow_ne_zero _ hb₀)
  have hez : phase (Complex.arg z) = z := by
    simpa [phase,hz] using Complex.norm_mul_exp_arg_mul_I z
  exact ⟨Complex.arg z,by rw [hez,hz₉],by rw [hez,hz₂]⟩
lemma branch_param : branch = range knotPoint := by
  apply Subset.antisymm
  · intro w hw
    have hc : ‖w.val.1‖ = c := (branch_norm hw).1
    have hd : ‖w.val.2‖ = d := by
      apply (pow_left_inj₀ (norm_nonneg _) d_pos.le (by decide : 9 ≠ 0)).mp
      have h : ‖w.val.1‖^2 + 4*‖w.val.2‖^9 = 1 := w.prop
      rw [hc,c_sq] at h
      rw [d_pow]
      linarith
    have hc' := ofReal_ne_zero.mpr c_pos.ne'
    have hd' := ofReal_ne_zero.mpr d_pos.ne'
    change w.val.1^2 = 4*w.val.2^9 at hw
    have ha : ‖w.val.1 / (c : ℂ)‖ = 1 := by
      rw [norm_div,hc,Complex.norm_of_nonneg c_pos.le,div_self c_pos.ne']
    have hb : ‖w.val.2 / (d : ℂ)‖ = 1 := by
      rw [norm_div,hd,Complex.norm_of_nonneg d_pos.le,div_self d_pos.ne']
    obtain ⟨t,ht,ht'⟩ := phase_exists ha hb (by
      rw [div_pow,div_pow,c_d,hw,mul_div_mul_left _ _ (by norm_num : (4 : ℂ) ≠ 0)])
    exact ⟨t,Subtype.ext (Prod.ext
      (show (c : ℂ)*phase t^9 = w.val.1 by rw [ht,mul_div_cancel₀ _ hc'])
      (show (d : ℂ)*phase t^2 = w.val.2 by rw [ht',mul_div_cancel₀ _ hd']))⟩
  · rintro _ ⟨t,rfl⟩
    exact knotPoint_mem t
lemma sphere_branch : sphereHomeo '' branch = range standard := by
  rw [branch_param, ← range_comp]
  exact congrArg range (funext sphere_knotPoint)
end LensBranch
end
noncomputable section
namespace TorusChart
open ChiralBand LensBranch
def exactAdjust : Adjust := ⟨adjust,adjust_one,adjust_boundary⟩
lemma phase_trig (u : ℝ) :
    LensBranch.phase u = (Real.cos u : ℂ) + Real.sin u * Complex.I := by
  rw [LensBranch.phase, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
lemma torus_xy (m : ℤ) (t : ℝ) :
    xy (torusKnotPoint m t) =
      ((2 + Real.cos (m * t) : ℝ) : ℂ) * LensBranch.phase (2 * t) := by
  change (((2 + Real.cos (m * t)) * Real.cos (2 * t) : ℝ) : ℂ) +
    (((2 + Real.cos (m * t)) * Real.sin (2 * t) : ℝ) : ℂ) * Complex.I = _
  rw [phase_trig, ofReal_mul, ofReal_mul, mul_add, mul_assoc]
lemma torus_radius_pos (u : ℝ) : 0 < 2 + Real.cos u := by
  linarith [Real.neg_one_le_cos u]
lemma torus_radius (m : ℤ) (t : ℝ) :
    ‖xy (torusKnotPoint m t)‖ = 2 + Real.cos (m * t) := by
  rw [torus_xy, norm_mul, norm_phase, mul_one, Complex.norm_of_nonneg
    (torus_radius_pos _).le]
lemma torus_w (m : ℤ) (t : ℝ) : w (torusKnotPoint m t) = 2 + LensBranch.phase (m * t) := by
  rw [w, torus_radius, phase_trig, ofReal_add, Complex.ofReal_ofNat, add_assoc]
  rfl
lemma r_cay : (r : ℂ) * (2 + a) = 1 := by
  have h : r * (2 + a) = 1 := by
    change (2 - a) * (2 + a) = 1
    nlinarith [asq]
  exact_mod_cast h
lemma torus_raw (m : ℤ) (t : ℝ) :
    (raw (torusKnotPoint m t)).val = (r : ℂ) *
      ((LensBranch.phase (m * t) + r) / (1 + r * LensBranch.phase (m * t))) := by
  let z := LensBranch.phase (m * t)
  have d := den (w (torusKnotPoint m t)) (by rw [wre]; positivity)
  have e : 1 + (r : ℂ) * z ≠ 0 := Radial.denom abs_r (norm_phase _)
  change cay (w (torusKnotPoint m t)) = _
  rw [cay, div_eq_iff d, torus_w]
  change 2 + z - a = (r : ℂ) * ((z + r) / (1 + r * z)) * (2 + z + a)
  have h : (r : ℂ) = 2 - a := by exact_mod_cast (show r = 2 - a from rfl)
  calc
    _ = z + (r : ℂ) := by rw [h]; ring
    _ = (z + r) / (1 + r * z) * (1 + r * z) := (div_mul_cancel₀ _ e).symm
    _ = (z + r) / (1 + r * z) * (r * (2 + z + a)) := by
      congr 1
      linear_combination -r_cay
    _ = _ := by ring
lemma first_on (m : ℤ) (t : ℝ) :
    first exactAdjust (torusKnotPoint m t) = (R : ℂ) * LensBranch.phase (m*t) :=
  adjust_on _ _ (norm_phase _) (torus_raw m t)
lemma second_on (m : ℤ) (t : ℝ) :
    second exactAdjust (torusKnotPoint m t) = (R : ℂ) * LensBranch.phase (2*t) := by
  have he : sqrt (1 - R ^ 2) = R := by
    rw [R_sq, show (1:ℝ) - 1/2 = 1/2 by norm_num]
    rfl
  rw [second, first_on, norm_mul, norm_phase, mul_one, Complex.norm_of_nonneg R_pos.le,
    he, torus_radius, torus_xy, mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr
      (torus_radius_pos _).ne')]
lemma exact_param (t : ℝ) :
    first exactAdjust (torusKnotPoint 9 t) = (LensBranch.standard t).val 0 ∧
    second exactAdjust (torusKnotPoint 9 t) = (LensBranch.standard t).val 1 := by
  rw [first_on, second_on, standard_zero, standard_one]
  norm_num [LensBranch.phase, R]
end TorusChart
end
noncomputable section
open LensTower Metric Set
namespace LensBranch
lemma branch_degree (w : Base) (hw : w ∈ branch) : card (branchMap ⁻¹' {w}) = 1 := by
  obtain ⟨z,rfl⟩ := branchMap_surj w
  obtain ⟨x,rfl⟩ := covering9.toIsQuotientMap.surjective z
  rw [branchMap_q9] at hw ⊢
  rw [branch_fiber, (branch_iff x).mp hw,Nat.card_coe_set_eq]
  simp
lemma regular_degree (w : Base) (hw : w ∉ branch) : card (branchMap ⁻¹' {w}) = 2 := by
  obtain ⟨z,rfl⟩ := branchMap_surj w
  obtain ⟨x,rfl⟩ := covering9.toIsQuotientMap.surjective z
  rw [branchMap_q9] at hw ⊢
  rw [branch_fiber,Nat.card_coe_set_eq]
  exact ncard_pair (fun h => hw ((branch_iff x).mpr h))
lemma cont_exchange : Continuous exchange := by
  apply subtype_mk
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun x : S3 => conj (x.val 1))
    fun_prop
  · change Continuous (fun x : S3 => conj (x.val 0))
    fun_prop
lemma open_branch : IsOpenMap branchMap := by
  intro U hU
  apply branch_quot.isCoinducing.isOpen_preimage.mp
  apply covering9.toIsQuotientMap.isCoinducing.isOpen_preimage.mp
  have he : q9 ⁻¹' (branchMap ⁻¹' (branchMap '' U)) =
      q9 ⁻¹' U ∪ exchange ⁻¹' (q9 ⁻¹' U) := by
    ext x
    change (∃ y ∈ U,branchMap y = onSphere x) ↔ q9 x ∈ U ∨ q9 (exchange x) ∈ U
    constructor
    · rintro ⟨y,hy,h⟩
      have hm : y ∈ branchMap ⁻¹' {onSphere x} := h
      rw [branch_fiber] at hm
      simp only [mem_insert_iff,mem_singleton_iff] at hm
      rcases hm with rfl|rfl
      · exact Or.inl hy
      · exact Or.inr hy
    · rintro (h|h)
      · exact ⟨_,h,rfl⟩
      · exact ⟨_,h,onSphere_exchange x⟩
  rw [he]
  have ho := hU.preimage covering9.toIsQuotientMap.continuous
  exact ho.union (ho.preimage cont_exchange)
lemma regular_local : IsLocalHomeomorphOn branchMap (branchMap ⁻¹' branchᶜ) := by
  intro z hz
  obtain ⟨x,rfl⟩ := covering9.toIsQuotientMap.surjective z
  have hn : q9 x ≠ q9 (exchange x) := fun h => hz ((branch_iff x).mpr h)
  obtain ⟨U,V,hU,hV,hx,he,hdis⟩ := t2_separation hn
  let D := q9 ⁻¹' U ∩ exchange ⁻¹' (q9 ⁻¹' V)
  have hc := covering9.toIsQuotientMap.continuous
  have ho := (hU.preimage hc).inter ((hV.preimage hc).preimage cont_exchange)
  have hW := covering9.isCoveringMap.isOpenMap _ ho
  have hi : InjOn branchMap (q9 '' D) := by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ hab
    have h : q9 a ∈ branchMap ⁻¹' {onSphere b} := hab
    rw [branch_fiber] at h
    simp only [mem_insert_iff,mem_singleton_iff] at h
    rcases h with h|h
    · exact h
    · have h' : q9 a ∈ V := h.symm ▸ (show q9 (exchange b) ∈ V from hb.2)
      exact False.elim (disjoint_left.mp hdis ha.1 h')
  exact ⟨OpenPartialHomeomorph.ofContinuousOpen (hi.toPartialEquiv branchMap (q9 '' D))
    cont_branchMap.continuousOn open_branch hW,⟨x,⟨hx,he⟩,rfl⟩,rfl⟩
lemma regular_cover : IsCoveringMapOn branchMap branchᶜ := by
  apply cont_branchMap.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn _ regular_local
  intro w _
  obtain ⟨z,rfl⟩ := branchMap_surj w
  obtain ⟨x,rfl⟩ := covering9.toIsQuotientMap.surjective z
  rw [branchMap_q9,branch_fiber]
  exact (finite_singleton _).insert _
def projection : L9 → S3 := sphereHomeo ∘ branchMap
lemma cont_projection : Continuous projection :=
  sphereHomeo.continuous.comp cont_branchMap
lemma projection_surj : Surjective projection :=
  sphereHomeo.surjective.comp branchMap_surj
lemma open_projection : IsOpenMap projection :=
  sphereHomeo.isOpenMap.comp open_branch
lemma projection_cover : IsCoveringMapOn projection (range standard)ᶜ := by
  rw [← sphere_branch,Homeomorph.image_eq_preimage_symm,← preimage_compl]
  exact regular_cover.homeomorph_comp sphereHomeo
lemma projection_fiber (x : S3) :
    projection ⁻¹' {x} = branchMap ⁻¹' {sphereHomeo.symm x} := by
  ext y
  exact sphereHomeo.eq_symm_apply.symm
lemma projection_branch_iff (x : S3) : x ∈ range standard ↔ sphereHomeo.symm x ∈ branch := by
  rw [← sphere_branch,Homeomorph.image_eq_preimage_symm]
  exact Iff.rfl
lemma projection_branch_degree (x : S3) (hx : x ∈ range standard) :
    card (projection ⁻¹' {x}) = 1 := by
  rw [projection_fiber]
  exact branch_degree _ ((projection_branch_iff x).mp hx)
lemma projection_regular_degree (x : S3) (hx : x ∉ range standard) :
    card (projection ⁻¹' {x}) = 2 := by
  rw [projection_fiber]
  exact regular_degree _ (fun h => hx ((projection_branch_iff x).mpr h))
section Transport
variable {E : Type*} [TopologicalSpace E] (e : E ≃ₜ S3) {A : Set E}
def transport : L9 → E := e.symm ∘ projection
lemma cont_transport : Continuous (transport e) :=
  e.symm.continuous.comp cont_projection
lemma open_transport : IsOpenMap (transport e) :=
  e.symm.isOpenMap.comp open_projection
lemma transport_surj : Surjective (transport e) :=
  e.symm.surjective.comp projection_surj
lemma quot_transport : IsQuotientMap (transport e) :=
  (open_transport e).isQuotientMap (cont_transport e) (transport_surj e)
lemma transport_fiber (x : E) :
    transport e ⁻¹' {x} = projection ⁻¹' {e x} := by
  ext y
  exact e.symm_apply_eq
lemma transport_cover (h : e '' A = range standard) :
    IsCoveringMapOn (transport e) Aᶜ := by
  have hc := projection_cover.homeomorph_comp e.symm
  rw [← h,Homeomorph.symm_symm,preimage_compl,preimage_image_eq _ e.injective] at hc
  exact hc
lemma transport_branch_degree (h : e '' A = range standard) (x : E) (hx : x ∈ A) :
    card (transport e ⁻¹' {x}) = 1 := by
  rw [transport_fiber]
  exact projection_branch_degree (e x) (by rw [← h]; exact mem_image_of_mem _ hx)
lemma transport_regular_degree (h : e '' A = range standard) (x : E) (hx : x ∉ A) :
    card (transport e ⁻¹' {x}) = 2 := by
  rw [transport_fiber]
  apply projection_regular_degree
  rw [← h]
  rintro ⟨y,hy,he⟩
  exact hx (e.injective he ▸ hy)
end Transport
end LensBranch
namespace LensBranch.Local
open LensBranch
def difference (x : S3) := left (raised x)^9 - right (raised x)^9
def signed : L9 → ℂ := Quotient.lift difference (by
  intro x y h
  obtain ⟨g,rfl⟩ := (show ∃ g : G, g • y = x from h)
  have hr : radius (g • y) = radius y := by
    change (weight (raw ((g.val : ℂ) • y.val)))⁻¹ ^ _ = _
    rw [raw_mul]
    rfl
  have he : raised (g • y) = (g.val : ℂ) • raised y := by
    rw [raised,raised,hr,smul_comm]
    rfl
  simp only [difference,he,left_mul,right_mul,mul_pow,← map_pow,root_pow,map_one,one_mul])
lemma cont_signed : Continuous signed := by
  apply covering9.toIsQuotientMap.continuous_iff.mpr
  change Continuous difference
  have hc : Continuous raised := (continuous_ofReal.comp cont_radius).smul
    continuous_subtypeVal
  have h₀ : Continuous left := by unfold left; fun_prop
  have h₁ : Continuous right := by unfold right; fun_prop
  exact ((h₀.comp hc).pow 9).sub ((h₁.comp hc).pow 9)
def disc (w : Base) := w.val.1^2 - 4*w.val.2^9
lemma signed_sq (z : L9) : signed z ^ 2 = disc (branchMap z) := by
  obtain ⟨x,rfl⟩ := covering9.toIsQuotientMap.surjective z
  change difference x ^ 2 = (raw (raised x)).1^2 - 4*(raw (raised x)).2^9
  simp only [difference, raw, mul_pow]
  ring
def length (t : ℂ) : ℝ := sqrt (1 / (1+‖1-t‖))
lemma length_pos (t : ℂ) : 0 < length t := by unfold length; positivity
lemma root_chart {p : ℂ} (hp : p ≠ 0) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, (e : ℂ → ℂ) = (fun z => z^9) ∧ p ∈ e.source := by
  have hd := (hasStrictDerivAt_pow 9 p).hasStrictFDerivAt_equiv
    (mul_ne_zero (by norm_num) (pow_ne_zero _ hp))
  exact ⟨hd.toOpenPartialHomeomorph _, rfl, hd.mem_toOpenPartialHomeomorph_source⟩
private lemma disc_coordinate {w : Base} (hw : w ∈ branch) :
    ∃ u : ℂ → ℂ, Continuous u ∧ u 0 = w.val.1 ∧
      (∀ t, u t ≠ 0) ∧ ∀ t p, p^9 = (1-t)*u t^2/4 → weight (u t,p) = 1 := by
  have hn : ‖w.val.1‖ = c := (branch_norm hw).1
  let u (t : ℂ) := w.val.1 / (c : ℂ) * ↑(length t)
  have hu (t) : ‖u t‖ = length t := by
    unfold u
    rw [norm_mul,norm_div,hn,Complex.norm_of_nonneg c_pos.le,
      div_self c_pos.ne',one_mul,Complex.norm_of_nonneg (length_pos _).le]
  have hu0 : u 0 = w.val.1 := by
    have h : length 0 = c := by norm_num [length,c]
    unfold u
    rw [h,div_mul_cancel₀ _ (ofReal_ne_zero.mpr c_pos.ne')]
  have cu : Continuous u := by unfold u length; fun_prop (disch := intros; positivity)
  refine ⟨u,cu,hu0,fun t => norm_ne_zero_iff.mp ((hu t).trans_ne (length_pos _).ne'),?_⟩
  intro t p hp
  have h := congrArg norm hp
  simp only [norm_div,norm_mul,norm_pow] at h
  norm_num at h
  change ‖u t‖^2 + 4*‖p‖^9 = 1
  rw [h,hu,length,sq_sqrt (by positivity)]
  have : 0 < 1 + ‖1-t‖ := by positivity
  field_simp
lemma transversal {w : Base} (hw : w ∈ branch) :
    ∃ (D : Set ℂ) (f : ℂ → Base) (u : ℂ → ℂ), D ∈ 𝓝 0 ∧
      f 0 = w ∧ ContinuousOn f D ∧ Continuous u ∧
      (∀ t, u t ≠ 0) ∧ ∀ t ∈ D, disc (f t) = t * u t^2 := by
  obtain ⟨u,cu,hu0,un,hwt⟩ := disc_coordinate hw
  have hn : ‖w.val.1‖ = c := (branch_norm hw).1
  have hs := norm_ne_zero_iff.mp (hn.trans_ne c_pos.ne')
  change w.val.1^2 = 4*w.val.2^9 at hw
  have hp : w.val.2 ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : 9 ≠ 0),mul_zero] at hw
    exact pow_ne_zero 2 hs hw
  obtain ⟨e,he,hp'⟩ := root_chart hp
  let v (t : ℂ) := (1-t)*u t^2/4
  have hv0 : v 0 = e w.val.2 := by
    unfold v
    rw [hu0,hw,he]
    ring
  have cv : Continuous v := by unfold v; fun_prop
  let D := v ⁻¹' e.target
  let g (t : ℂ) := (u t, e.symm (v t))
  let f (t : ℂ) : Base := if h : weight (g t) = 1 then ⟨_,h⟩ else w
  have dm : D ∈ 𝓝 0 := by
    apply cv.continuousAt.preimage_mem_nhds
    rw [hv0]
    exact e.open_target.mem_nhds (e.map_source hp')
  have ninth (t) (ht : t ∈ D) : e.symm (v t)^9 = v t := by
    have h := e.right_inv ht
    rwa [he] at h
  have hf (t) (ht : t ∈ D) : (f t).val = g t := by
    unfold f
    rw [dite_eq_left (hwt t _ (ninth t ht))]
  refine ⟨D,f,u,dm,?_,?_,cu,un,?_⟩
  · apply Subtype.ext
    rw [hf 0 (mem_of_mem_nhds dm)]
    unfold g
    rw [hu0,hv0,e.left_inv hp']
  · apply (Topology.IsInducing.subtypeVal (t := {w : W | weight w = 1})).continuousOn_iff.mpr
    exact (cu.continuousOn.prodMk (e.continuousOn_symm.comp cv.continuousOn
      (fun _ h => h))).congr hf
  · intro t ht
    rw [disc,hf _ ht]
    change u t ^ 2 - 4 * e.symm (v t)^9 = _
    rw [ninth t ht]
    unfold v
    ring
end LensBranch.Local
end
noncomputable section
open ChiralBand
open Filter Set
open SphereBand LensTower TorusChart LensBranch BandCharts
namespace Chiral
lemma chart_eq (t : ℝ) : chart exactAdjust (↑(torusKnotPoint 9 t)) = standard t := by
  apply Subtype.ext
  ext i
  fin_cases i
  · exact (exact_param t).1
  · exact (exact_param t).2
lemma chart_image : chart exactAdjust '' includeSet (torusKnot 9) = range standard := by
  unfold includeSet torusKnot
  rw [image_image, ← range_comp]
  exact congrArg range (funext chart_eq)
def IsDouble (A : Set Space) (p : L9 → Space) : Prop :=
  IsQuotientMap p ∧ IsOpenMap p ∧ IsCoveringMapOn p Aᶜ ∧
    (∀ x ∈ A, card (p ⁻¹' {x}) = 1) ∧ (∀ x ∉ A, card (p ⁻¹' {x}) = 2) ∧
    ∃ e : Space ≃ₜ S3, e '' A = range standard ∧ p = transport e
lemma over_curve (e : Space ≃ₜ S3) {A : Set Space} (h : e '' A = range standard) :
    IsDouble A (transport e) :=
  ⟨quot_transport e, open_transport e, transport_cover e h,
    transport_branch_degree e h, transport_regular_degree e h,e,h,rfl⟩
lemma trans_image {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (e : X ≃ₜ Y) (f : Y ≃ₜ Z) (s : Set X) : (e.trans f) '' s = f '' (e '' s) :=
  (Set.image_image f e s).symm
lemma symm_im (e : Space ≃ₜ Space) (s : Set Space) : e.symm '' (e '' s) = s := by
  rw [Set.image_image]
  simp
structure SmoothData where
  K : Set E3
  J : Set E3
  b : B → E3
  a : ℝ
  ha : 0 < a
  e : OpenPartialHomeomorph A E3
  source : box a ⊆ e.source
  model : ∀ p ∈ square, e ((widen ha).symm (p,0)) = b p
  k_in : e '' box a ∩ K = b '' attachingEdges
  j_in : e '' box a ∩ J = b '' freeEdges
  outside : ∀ p ∉ interior (e '' box a), p ∈ K ↔ p ∈ J
  f : Space ≃ₜ Space
  g : Space ≃ₜ Space
  f_id : Homotopic (idMap Space) ⟨f,f.continuous⟩
  g_id : Homotopic (idMap Space) ⟨g,g.continuous⟩
  before : IsDouble (includeSet K) (transport (f.symm.trans (chart exactAdjust)))
  after : IsDouble (includeSet J)
    (transport ((g.trans mirror.onePointCongr.symm).trans (chart exactAdjust)))
  smooth : IsSmoothKnot K
end Chiral
end
