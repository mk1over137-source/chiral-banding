module

public import ChiralBand.Trace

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
open CapHomology (S1)
namespace FreePlug.Power
open CapHomology
open LensTower Chiral.Relative Chiral.Orient Detect
def cut (w : ℂ) : ℝ := min 1 (max 0 (2 + 4*w.re))
def blend (t : I) (w : ℂ) : ℂ := w + (t.val * cut w : ℝ) * (1-w)
lemma blend_cont : Continuous (fun p : I × ℂ => blend p.1 p.2) := by
  unfold blend cut
  fun_prop
lemma blend_start (w : ℂ) : blend 0 w = w := by simp [blend]
lemma blend_end (w : ℂ) (h : 0 < 2 + 4*w.re - 1) : blend 1 w = 1 := by
  have hc : cut w = 1 := min_eq_left ((show 1 ≤ 2 + 4*w.re by linarith).trans (le_max_right _ _))
  simp [blend,hc]
lemma blend_ne (t : I) (w : ℂ) (h : ‖w‖ = 1) : blend t w ≠ 0 := by
  intro he
  let r := t.val * cut w
  change w + (r:ℂ) * (1-w) = 0 at he
  have hr : r ≠ 1 := by
    intro e
    simp [e] at he
  have hw : w.im = 0 := by
    have e := congrArg Complex.im he
    simp at e
    apply (mul_eq_zero.mp (show (r-1)*w.im = 0 by linarith)).resolve_left (sub_ne_zero.mpr hr)
  have m : w = 1 ∨ w = -1 := by
    have g := Complex.sq_norm w
    rw [h,Complex.normSq_apply,hw] at g
    have d : (w.re - 1) * (w.re + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp d with e|e
    · exact Or.inl (Complex.ext (by simp; linarith) (by simp [hw]))
    · exact Or.inr (Complex.ext (by simp; linarith) (by simp [hw]))
  rcases m with rfl|rfl
  · simp at he
  · norm_num [r,cut] at he
def pair (s : Bool) (x y : ℂ) : LensTower.V := if s then !₂[y,x] else !₂[x,y]
lemma pair_cont (s : Bool) : Continuous (fun p : ℂ × ℂ => pair s p.1 p.2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
  apply continuous_pi
  intro i
  cases s <;> fin_cases i <;> first | exact continuous_fst | exact continuous_snd
def radial (s : Bool) (x y : ℂ) (e : y = 0 → x ≠ 0) : S3 :=
  back ⟨pair s x y,by
    intro h
    have z (j : Fin 2) : pair s x y j = 0 := congrArg (fun w : LensTower.V => w j) h
    cases s
    · exact e (z 1) (z 0)
    · exact e (z 0) (z 1)⟩
lemma radial_congr {s : Bool} {x y x' y' : ℂ} {h : y = 0 → x ≠ 0} {h' : y' = 0 → x' ≠ 0}
    (e : x = x') (d : y = y') : radial s x y h = radial s x' y' h' := by
  subst x'; subst y'; rfl
lemma radial_cont {X : Type} [TopologicalSpace X] (s : Bool)
    (x y : X → ℂ) (h : ∀ w, y w = 0 → x w ≠ 0) (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun w => radial s (x w) (y w) (h w)) :=
  back.continuous.comp (subtype_mk ((pair_cont s).comp (hx.prodMk hy)) _)
def wrap (s : Bool) (x y : C(S3,ℂ)) (h : ∀ w, y w = 0 → x w ≠ 0) : C(S3,S3) :=
  ⟨fun w => radial s (x w) (y w) (h w),radial_cont s x y h x.continuous y.continuous⟩
lemma vary (s : Bool) (x y : C(S3,ℂ)) (h : ∀ w, y w = 0 → x w ≠ 0)
    (x' : C(S3,ℂ)) (h' : ∀ w, y w = 0 → x' w ≠ 0)
    (F : I × S3 → ℂ) (c : Continuous F) (n : ∀ t w, y w = 0 → F (t,w) ≠ 0)
    (a : ∀ w, F (0,w) = x w) (b : ∀ w, F (1,w) = x' w) :
    pushAt 3 (wrap s x y h) = pushAt 3 (wrap s x' y h') := by
  have e : (wrap s x y h).Homotopic (wrap s x' y h') :=
    ⟨{ toFun := fun p => radial s (F p) (y p.2) (n p.1 p.2)
       continuous_toFun := radial_cont s F _ (fun p => n p.1 p.2) c
         (y.continuous.comp continuous_snd)
       map_zero_left := fun w => radial_congr (h' := h w) (a w) rfl
       map_one_left := fun w => radial_congr (h' := h' w) (b w) rfl }⟩
  exact congrArg ModuleCat.Hom.hom (maps_homotopic e)
section
variable (s : Bool) (x y : C(S3,ℂ))
lemma trivial : pushAt 3 (wrap s 1 y (fun _ _ => one_ne_zero)) = 0 := by
  let k : C(ℂ,S3) := ⟨fun w => radial s 1 w (fun _ => one_ne_zero),
    radial_cont s _ _ _ continuous_const continuous_id⟩
  have z : pushAt 3 y = 0 := congrArg ModuleCat.Hom.hom
    ((contractibleHomol Q ℂ 3 (by decide)).eq_of_tgt (homologyMap (inc y) 3) 0)
  apply LinearMap.ext
  intro v
  change pushAt 3 (k.comp y) v = 0
  rw [← pushAt_comp,z,LinearMap.zero_apply,map_zero]
lemma wrap_eq {u v : C(S3,ℂ)} {hu : ∀ w, y w = 0 → u w ≠ 0}
    {hv : ∀ w, y w = 0 → v w ≠ 0} {w : S3} (e : u w = v w) :
    wrap s u y hu w = wrap s v y hv w :=
  radial_congr (h := hu w) (h' := hv w) e rfl
lemma separate (u v : C(S3,ℂ))
    (hu : ∀ w, y w = 0 → u w ≠ 0) (hv : ∀ w, y w = 0 → v w ≠ 0)
    (a : ∀ w, 0 < 2 + 4*(x w).re - 1 → u w = 1)
    (b : ∀ w, 0 < 2 + 4*(-x w).re - 1 → v w = 1) :
    pushAt 3 (wrap s (u*v) y (fun w e => mul_ne_zero (hu w e) (hv w e))) =
      pushAt 3 (wrap s u y hu) + pushAt 3 (wrap s v y hv) := by
  let U := {w | 0 < 2 + 4*(-x w).re - 1}
  let T := {w | 0 < 2 + 4*(x w).re - 1}
  have cover : U ∪ T = Set.univ := by
    apply Set.eq_univ_of_forall
    intro w
    change 0 < 2 + 4*(-x w).re - 1 ∨ 0 < 2 + 4*(x w).re - 1
    rw [Complex.neg_re]
    by_contra! z
    linarith
  have e := sum_push U T (isOpen_lt continuous_const (by fun_prop))
    (isOpen_lt continuous_const (by fun_prop)) cover
    (wrap s (u*v) y (fun w e => mul_ne_zero (hu w e) (hv w e)))
    (wrap s 1 y (fun _ _ => one_ne_zero)) (wrap s u y hu) (wrap s v y hv)
    (by intro w h; constructor <;> apply wrap_eq
        · simp [b w h]
        · exact (b w h).symm)
    (by intro w h; constructor <;> apply wrap_eq
        · simp [a w h]
        · exact (a w h).symm)
  have t := congrArg ModuleCat.Hom.hom e
  rw [ModuleCat.hom_add,ModuleCat.hom_add] at t
  exact (add_zero _).symm.trans (by rw [← trivial s y]; exact t)
end
section
def flat (x : C(S3,ℂ)) : C(S3,ℂ) :=
  ⟨fun w => blend 1 (x w),by
    have a : Continuous (fun w : S3 => ((1 : I), x w)) :=
      continuous_const.prodMk x.continuous
    have b := blend_cont.comp a
    exact b⟩
variable (s : Bool) (x y : C(S3,ℂ))
lemma flat_ne (h : ∀ w, y w = 0 → ‖x w‖ = 1) : ∀ w, y w = 0 → flat x w ≠ 0 :=
  fun w e => blend_ne 1 _ (h w e)
lemma to_flat (n : ℕ) {a : ∀ w, y w = 0 → (x^n) w ≠ 0}
    {b : ∀ w, y w = 0 → (flat x^n) w ≠ 0} (p : ∀ w, y w = 0 → ‖x w‖ = 1) :
    pushAt 3 (wrap s (x^n) y a) = pushAt 3 (wrap s (flat x^n) y b) := by
  apply vary _ _ _ _ _ _ (fun q => (blend q.1 (x q.2))^n)
    ((blend_cont.comp (continuous_fst.prodMk (x.continuous.comp continuous_snd))).pow n)
  · exact fun t w e => pow_ne_zero _ (blend_ne _ _ (p w e))
  · intro w; simp [blend_start]
  · intro w; rfl
lemma to_neg {a : ∀ w, y w = 0 → x w ≠ 0}
    {b : ∀ w, y w = 0 → (-x) w ≠ 0} :
    pushAt 3 (wrap s x y a) = pushAt 3 (wrap s (-x) y b) := by
  let p := somePath (1 : Circle) (-1)
  apply vary _ _ _ _ _ _ (fun q => (p q.1 : ℂ) * x q.2) (by fun_prop)
  · exact fun t w e => mul_ne_zero (Circle.coe_ne_zero _) (a _ e)
  · intro w; simp
  · intro w; simp
lemma step (n : ℕ) (p : ∀ w, y w = 0 → ‖x w‖ = 1)
    {a : ∀ w, y w = 0 → (-(x^(n+1))) w ≠ 0}
    {b : ∀ w, y w = 0 → (flat x ^ n * flat (-x)) w ≠ 0} :
    pushAt 3 (wrap s (-(x^(n+1))) y a) =
      pushAt 3 (wrap s (flat x ^ n * flat (-x)) y b) := by
  have h : Continuous (fun q : I × S3 => (q.1, x q.2)) := continuous_fst.prodMk (x.continuous.comp continuous_snd)
  have k : Continuous (fun q : I × S3 => (q.1, -x q.2)) := continuous_fst.prodMk (x.continuous.comp continuous_snd).neg
  have hh := ((blend_cont.comp h).pow n).mul (blend_cont.comp k)
  apply vary _ _ _ _ _ _ (fun q => (blend q.1 (x q.2))^n * blend q.1 (-x q.2)) hh
  · exact fun t w e => mul_ne_zero (pow_ne_zero _ (blend_ne _ _ (p w e)))
      (blend_ne _ _ (by rw [norm_neg,p w e]))
  · intro w; simp [blend_start,pow_succ]
  · intro w; rfl
end
section
variable (s : Bool) (x y : C(S3,ℂ)) (p : ∀ w, y w = 0 → ‖x w‖ = 1)
lemma negate {a : ∀ w, y w = 0 → (-x) w ≠ 0}
    {b : ∀ w, y w = 0 → flat (-x) w ≠ 0} (e : ∀ w, y w = 0 → ‖x w‖ = 1) :
    pushAt 3 (wrap s (-x) y a) = pushAt 3 (wrap s (flat (-x)) y b) := by
  have h (w : S3) (q : y w = 0) : ‖(-x) w‖ = 1 := by simp [e w q]
  simpa only [pow_one] using (to_flat s (-x) y 1 (a := by simpa only [pow_one] using a)
    (b := by simpa only [pow_one] using b) h)
include p in
lemma power (n : ℕ) (hx : ∀ w, y w = 0 → x w ≠ 0) (hn : ∀ w, y w = 0 → (x^n) w ≠ 0) :
    pushAt 3 (wrap s (x^n) y hn) = n • pushAt 3 (wrap s x y hx) := by
  induction n with
  | zero => simpa using trivial s y
  | succ n ih =>
    have u (w : S3) (e : y w = 0) : (x^n) w ≠ 0 := pow_ne_zero _ (hx w e)
    have v (w : S3) (e : y w = 0) : (flat x^n) w ≠ 0 := pow_ne_zero _ (flat_ne x y p w e)
    have k (w : S3) (e : y w = 0) : ‖(-x) w‖ = 1 := by simp [p w e]
    have b := flat_ne (-x) y k
    have h := separate s x y _ _ v b
      (fun w e => by rw [pow_apply,show flat x w = 1 from blend_end (x w) e,one_pow])
      (fun w e => blend_end _ e)
    have hn' (w : S3) (e : y w = 0) : (-(x^(n+1))) w ≠ 0 := neg_ne_zero.mpr (hn w e)
    have a (w : S3) (e : y w = 0) : (-x) w ≠ 0 := neg_ne_zero.mpr (hx w e)
    rw [← to_flat s x y n (a := u) p,← negate s x y (a := a) p,← to_neg s x y (a := hx),
      ← step s x y n p (a := hn'),← to_neg s (x^(n+1)) y (a := hn),ih u] at h
    exact h.trans (succ_nsmul _ _).symm
end
end FreePlug.Power
namespace FreePlug.Van
open LensTower
lemma pair_ne (x : S3) : ((co x 0)^2,conj (co x 1)) ≠ (0 : ℂ × ℂ) := by
  intro e
  have k : co x 0 = 0 := by simpa using (congrArg Prod.fst e : (co x 0)^2 = 0)
  have l : co x 1 = 0 := by simpa using (congrArg Prod.snd e : conj (co x 1) = 0)
  have h := sextic_co x
  simp [sextic,k,l] at h
def rawDouble : C(S3,A2.P) :=
  ⟨fun x => ⟨!₂[(co x 0)^2,conj (co x 1)],fun e => pair_ne x
    (Prod.ext (congrArg (fun v : V => v 0) e) (congrArg (fun v : V => v 1) e))⟩,by
    apply subtype_mk
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun x : S3 => co x 0 ^ 2)
      exact (coord_cont 0).pow 2
    · change Continuous (fun x : S3 => conj (co x 1))
      exact (coord_cont 1).star⟩
def doubleMap : C(S3,S3) := Detect.back.comp rawDouble
end FreePlug.Van
namespace FreePlug.Power
open CapHomology
open LensTower Chiral.Relative Chiral.Orient Detect
def a : C(S3,ℂ) := ⟨fun w => co w 0,coord_cont 0⟩
def b : C(S3,ℂ) := ⟨fun w => conj (co w 1),(coord_cont 1).star⟩
lemma relation (w : S3) : ‖a w‖ ^ 6 + ‖b w‖ ^ 6 = 1 := by
  unfold a b
  simp only [coe_mk,Complex.norm_conj]
  exact sextic_co w
lemma a_norm (w : S3) (e : b w = 0) : ‖a w‖ = 1 := by
  have k := relation w
  rw [e,norm_zero,zero_pow (by decide),add_zero] at k
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 6 ≠ 0)).mp
    (k.trans (one_pow _).symm)
lemma b_norm (w : S3) (e : (a^3) w = 0) : ‖b w‖ = 1 := by
  have k := relation w
  have h : a w = 0 := by simpa using e
  rw [h,norm_zero,zero_pow (by decide),zero_add] at k
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 6 ≠ 0)).mp
    (k.trans (one_pow _).symm)
lemma nz (n : ℕ) (w : S3) (e : b w = 0) : (a^n) w ≠ 0 :=
  pow_ne_zero _ (norm_ne_zero_iff.mp ((a_norm w e).trans_ne one_ne_zero))
lemma nz' (n : ℕ) (w : S3) (e : (a^3) w = 0) : (b^n) w ≠ 0 :=
  pow_ne_zero _ (norm_ne_zero_iff.mp ((b_norm w e).trans_ne one_ne_zero))
def mirror := wrap false a b (fun w e => norm_ne_zero_iff.mp ((a_norm w e).trans_ne one_ne_zero))
lemma mirror_coord (w : S3) : (mirror w).val 0 = w.val 0 ∧ (mirror w).val 1 = conj (w.val 1) := by
  let v : LensTower.V := !₂[a w,b w]
  have hv : ‖v‖ = ‖co w‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [v,norm_sq_eq,Fin.sum_univ_two,a,b]
  change (‖v‖⁻¹ • v) 0 = w.val 0 ∧ (‖v‖⁻¹ • v) 1 = _
  rw [hv,norm_co]
  have h : (factor w : ℂ) ≠ 0 := by exact_mod_cast (factor_pos w).ne'
  change (factor w)⁻¹ • a w = w.val 0 ∧ (factor w)⁻¹ • b w = conj (w.val 1)
  simp only [a,b,coe_mk,co_coord,Complex.real_smul,ofReal_inv,map_mul,
    conj_ofReal,inv_mul_cancel_left₀ h,and_self]
lemma mirror_twice (x : H3 S3) : pushAt 3 mirror (pushAt 3 mirror x) = x := by
  have k : mirror.comp mirror = idMap S3 := by
    apply map_ext
    intro w
    exact Subtype.ext (A2.veq ((mirror_coord (mirror w)).1.trans (mirror_coord w).1)
      ((mirror_coord (mirror w)).2.trans (by rw [(mirror_coord w).2,starRingEnd_self_apply]; rfl)))
  rw [pushAt_comp,k]
  have e : ofHom (idMap S3) = 𝟙 (TopCat.of S3) := rfl
  unfold pushAt Chiral.Relative.inc
  rw [e,singular.map_id,homologyMap_id]
  rfl
lemma double_degree : pushAt 3 Van.doubleMap = (2:ℕ) • pushAt 3 mirror := by
  exact power false a b a_norm 2 (fun w e => norm_ne_zero_iff.mp
    ((a_norm w e).trans_ne one_ne_zero)) (nz 2)
def third : C(S3,S3) := ⟨cubicPair,cubicPair_cont⟩
lemma cubic_eq : third = wrap true (b^3) (a^3) (nz' 3) := by
  apply map_ext
  intro w
  apply Subtype.ext
  change (cubicPair w).val = ‖(cubicPair w).val‖⁻¹ • (cubicPair w).val
  rw [mem_sphere_zero_iff_norm.mp (cubicPair w).prop,inv_one,one_smul]
lemma cubic_degree : pushAt 3 third = (9:ℕ) • pushAt 3 mirror := by
  have h1 := power false a b a_norm 3 (fun w e => norm_ne_zero_iff.mp
    ((a_norm w e).trans_ne one_ne_zero)) (nz 3)
  rw [cubic_eq,power true b (a^3) b_norm 3 (fun w e => norm_ne_zero_iff.mp
    ((b_norm w e).trans_ne one_ne_zero)) (nz' 3)]
  change (3:ℕ) • pushAt 3 (wrap false (a^3) b (nz 3)) = _
  rw [h1,smul_smul]
  rfl
end FreePlug.Power
