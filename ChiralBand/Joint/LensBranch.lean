module

public import ChiralBand.Joint.LensTower

@[expose] public section

-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045

noncomputable section
open LensTower Metric Topology Set
open scoped ComplexConjugate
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
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,left,right]
  have h : ‖swap x‖^2 = ‖x‖^2 := by rw [norm_formula,norm_formula,left_swap,right_swap,add_comm]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

def exchange (x : S3) : S3 :=
  ⟨swap x.val,mem_sphere_zero_iff_norm.mpr ((norm_swap _).trans
    (mem_sphere_zero_iff_norm.mp x.prop))⟩

@[simp] lemma left_mul (z : ℂ) (x : V) : left (z • x) = z * left x := rfl
@[simp] lemma right_mul (z : ℂ) (x : V) : right (z • x) = conj z * right x :=
  map_mul (starRingEnd ℂ) z (x 1)

/-- Coordinates on the quotient by the diagonal ninth roots followed by exchange. -/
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
  simp only [raw,left_mul,right_mul,Complex.conj_ofReal]
  ext <;> ring

lemma weight_scale {r : ℝ} (hr : 0 < r) (x : V) :
    weight (raw ((r : ℂ) • x)) = r^18 * weight (raw x) := by
  rw [raw_scale]
  simp only [weight,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr.le]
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

lemma raw_surjective : Function.Surjective raw := by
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

lemma nonzero (x : S3) : x.val ≠ 0 :=
  norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp x.prop).symm ▸ one_ne_zero)

def radius (x : S3) : ℝ := (weight (raw x.val))⁻¹ ^ (((18 : ℕ) : ℝ)⁻¹)

lemma radius_pos (x : S3) : 0 < radius x :=
  Real.rpow_pos_of_pos (inv_pos.mpr (weight_pos (nonzero x))) _

lemma radius_pow (x : S3) : radius x ^ 18 = (weight (raw x.val))⁻¹ :=
  Real.rpow_inv_natCast_pow (inv_pos.mpr (weight_pos (nonzero x))).le (by decide)

def raised (x : S3) : V := (radius x : ℂ) • x.val

def onSphere (x : S3) : Base := ⟨raw (raised x), by
  rw [raised,weight_scale (radius_pos x),radius_pow,inv_mul_cancel₀ (weight_pos (nonzero x)).ne']⟩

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

lemma continuous_raw : Continuous raw := by
  unfold raw left right
  fun_prop

lemma continuous_weight : Continuous weight := by
  unfold weight
  fun_prop

lemma continuous_radius : Continuous radius := by
  have hc := continuous_weight.comp (continuous_raw.comp
    (continuous_subtypeVal (p := fun v : V => v ∈ sphere 0 1)))
  exact (hc.inv₀ (fun x => (weight_pos (nonzero x)).ne')).rpow_const
    (fun x => Or.inl (inv_ne_zero (weight_pos (nonzero x)).ne'))

lemma continuous_onSphere : Continuous onSphere :=
  (continuous_raw.comp ((Complex.continuous_ofReal.comp continuous_radius).smul
    continuous_subtypeVal)).subtype_mk _

lemma continuous_branchMap : Continuous branchMap :=
  covering9.toIsQuotientMap.continuous_iff.mpr continuous_onSphere

theorem branchMap_surjective : Function.Surjective branchMap := by
  intro w
  obtain ⟨v,hv⟩ := raw_surjective w.val
  have h₀ : weight (raw v) = 1 := hv ▸ w.prop
  have hn : 0 < ‖v‖ := by
    apply norm_pos_iff.mpr
    intro he
    simp [he,raw,weight,left,right] at h₀
  let x : S3 := ⟨((‖v‖⁻¹ : ℝ) : ℂ) • v,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_pos.mpr hn).le,
      inv_mul_cancel₀ hn.ne'])⟩
  have hw : weight (raw x.val) = (‖v‖⁻¹)^18 := by
    exact (weight_scale (inv_pos.mpr hn) v).trans (by rw [h₀,mul_one])
  have hr : radius x = ‖v‖ := by
    apply (pow_left_inj₀ (radius_pos x).le hn.le (by decide : 18 ≠ 0)).mp
    rw [radius_pow,hw,inv_pow,inv_inv]
  have hra : raised x = v := by
    change (radius x : ℂ) • ((‖v‖⁻¹ : ℝ) : ℂ) • v = v
    rw [hr,Complex.ofReal_inv,smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hn.ne')]
  refine ⟨q9 x,Subtype.ext ?_⟩
  change raw (raised x) = w.val
  rwa [hra]

theorem branch_quotient : IsQuotientMap branchMap :=
  .of_surjective_continuous branchMap_surjective continuous_branchMap

lemma raised_exchange (x : S3) : raised (exchange x) = swap (raised x) := by
  have hr : radius (exchange x) = radius x := by
    unfold radius
    change (weight (raw (swap x.val)))⁻¹ ^ _ = _
    rw [raw_swap]
  change (radius (exchange x) : ℂ) • swap x.val = swap ((radius x : ℂ) • x.val)
  rw [hr]
  apply coord_ext <;> simp only [left_mul, right_mul, left_swap, right_swap, Complex.conj_ofReal]

lemma onSphere_exchange (x : S3) : onSphere (exchange x) = onSphere x := by
  apply Subtype.ext
  change raw (raised (exchange x)) = raw (raised x)
  rw [raised_exchange,raw_swap]

lemma raised_norm (x : S3) : ‖raised x‖ = radius x := by
  rw [raised,norm_smul,Complex.norm_real,Real.norm_of_nonneg (radius_pos x).le,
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
  exact (smul_right_injective V (Complex.ofReal_ne_zero.mpr (radius_pos y).ne') hg).symm

theorem branch_fiber (x : S3) :
    branchMap ⁻¹' {onSphere x} = {q9 x,q9 (exchange x)} := by
  ext z
  obtain ⟨y,rfl⟩ := covering9.toIsQuotientMap.surjective z
  change onSphere y = onSphere x ↔ q9 y = q9 x ∨ q9 y = q9 (exchange x)
  constructor
  · intro h
    have he : raw (raised y) = raw (raised x) := congrArg Subtype.val h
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

theorem branch_iff (x : S3) : onSphere x ∈ branch ↔ q9 x = q9 (exchange x) := by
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
    rw [raised,left_mul,right_mul,Complex.conj_ofReal,← hl,
      mul_pow,mul_pow,mul_pow,root_pow,one_mul]

end LensBranch
