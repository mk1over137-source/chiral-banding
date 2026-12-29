module

public import ChiralBand.Degrees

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
namespace Chiral.Attach
open CapHomology Relative
variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
lemma eval_push (f : C(A,B)) (t : Q ⟶ (chainOf A).X 4)
    (ht : t ≫ (chainOf A).d 4 3 = 0) :
    classExt B 4 ((inc f).f 4 (t (1 : ℚ))) = push4 f (class4 t ht) := by
  rw [push4_class4]
  exact congr_hom (classExt_cycle 3 _ (push_cycle t ht f)) (1 : ℚ)
end Chiral.Attach
namespace Chiral.ShellRep
open Module
variable {V : Type} [AddCommGroup V] [Module ℚ V] (T : V →ₗ[ℚ] V)
def spanPair (y : V) : (ℚ × ℚ) →ₗ[ℚ] V :=
  (LinearMap.fst ℚ ℚ ℚ).smulRight y + (LinearMap.snd ℚ ℚ ℚ).smulRight (T y)
lemma pair_inj {y : V} (hy : y ≠ 0) (rel : T (T y) = -(y + T y)) :
    Injective (spanPair T y) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨a,b⟩ e
  change a • y + b • T y = 0 at e
  have f := congrArg T e
  rw [map_add,map_smul,map_smul,rel,map_zero] at f
  have k : (a^2 - a*b + b^2) • y = 0 := by
    calc
      _ = (a-b) • (a • y + b • T y) - b • (a • T y + b • -(y + T y)) := by module
      _ = 0 := by rw [e,f,smul_zero,smul_zero,sub_zero]
  have z := (smul_eq_zero.mp k).resolve_right hy
  have a0 : a = 0 := by nlinarith [sq_nonneg (a-b),sq_nonneg b]
  have b0 : b = 0 := by rw [a0] at z; nlinarith
  exact Prod.ext a0 b0
lemma cyclotomic [Module.Finite ℚ V] (small : finrank ℚ V ≤ 2)
    (period : ∀ x, T (T (T x)) = x) (moves : ∃ x, T x ≠ x) :
    finrank ℚ V = 2 ∧ ∀ z, z + T z + T (T z) = 0 := by
  obtain ⟨x,hx⟩ := moves
  let y := T x - x
  have hy := sub_ne_zero.mpr hx
  have rel : T (T y) = -(y + T y) := by
    unfold y
    rw [map_sub,map_sub,period]
    abel
  have hi := pair_inj T hy rel
  have eq : finrank ℚ (ℚ × ℚ) = finrank ℚ V := by
    have hl := LinearMap.finrank_le_finrank_of_injective hi
    simp only [finrank_prod,finrank_self] at hl ⊢
    omega
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp hi
  refine ⟨by rw [← eq,finrank_prod,finrank_self],?_⟩
  intro z
  obtain ⟨⟨a,b⟩,rfl⟩ := onto z
  change a • y + b • T y + T (a • y + b • T y) + T (T (a • y + b • T y)) = 0
  simp only [map_add,map_smul,rel,map_neg]
  module
end Chiral.ShellRep
namespace FreePlug.Detect
open LensTower
open CapHomology Chiral.Orient Chiral.Relative Chiral.Pinch
lemma fixed_outer (h : H) (x : H3 L3) :
    pushAt 3 (sheet h) (pushAt 3 outer x) = pushAt 3 outer x := by
  obtain ⟨v,hv⟩ := outer_res h
  have e : (sheet h).comp outer = outer.comp v := map_ext hv
  have cube : (v.comp v).comp v = idMap L3 := by
    apply map_ext
    intro y
    apply outer_inj
    change outer (v (v (v y))) = outer y
    rw [← hv,← hv,← hv,sheet_cube]
  have period (y : H3 L3) :
      pushAt 3 v (pushAt 3 v (pushAt 3 v y)) = y := by
    rw [pushAt_comp,pushAt_comp,cube]
    change (homologyMap (singular.map (𝟙 (TopCat.of L3))) 3).hom y = y
    rw [singular.map_id,homologyMap_id]
    rfl
  have := lens_three.finite
  have r := lens_three.rank
  have f : pushAt 3 v x = x := by
    by_contra ne
    have k := (Chiral.ShellRep.cyclotomic (pushAt 3 v)
      (r.trans (by decide)) period ⟨x,ne⟩).1
    exact (by decide : ¬ (2:ℕ) ≤ 1) (k.symm.trans_le r)
  rw [pushAt_comp,e,← pushAt_comp,f]
private lemma perm_inner (h : H) (k : Fin 3) :
    (sheet h).comp (inner k) = inner (label.symm (h * label k)) := by
  apply map_ext
  intro y
  refine Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_))
  change root h * root (label k) = root (label (label.symm (h * label k)))
  rw [label.apply_symm_apply,root_mul]
lemma equal_reads (x : H3 L3) (i j : Fin 3) :
    (run i).hom (pushAt 3 outer x) = (run j).hom (pushAt 3 outer x) := by
  let h := label j * (label i)⁻¹
  have t : label.symm (h * label i) = j := by
    rw [show h * label i = label j from inv_mul_cancel_right _ _,label.symm_apply_apply]
  have hne (k : Fin 3) (ne : k ≠ i) : label.symm (h * label k) ≠ j := by
    rw [← t]
    exact label.symm.injective.ne (mt mul_left_cancel (label.injective.ne ne))
  symm
  calc
    _ = (run j).hom (pushAt 3 (sheet h) (pushAt 3 outer x)) := by rw [fixed_outer]
    _ = _ := by
      conv_lhs => rw [resolution (pushAt 3 outer x)]
      rw [map_sum,map_sum,Finset.sum_eq_single i]
      · rw [pushAt_comp (inner i) (sheet h),perm_inner,t]
        exact congr_hom ((pick j j).trans (ite_eq_left rfl)) _
      · intro k _ ne
        rw [pushAt_comp (inner k) (sheet h),perm_inner]
        exact congr_hom ((pick j _).trans (ite_eq_right (hne k ne))) _
      · simp
lemma outer_sum (x : H3 L3) :
    ∃ z : H3 S3, pushAt 3 outer x = ∑ i, pushAt 3 (inner i) z := by
  refine ⟨(run 0).hom (pushAt 3 outer x),(resolution _).trans ?_⟩
  exact Finset.sum_congr rfl fun i _ => congrArg (pushAt 3 (inner i)) (equal_reads x i 0)
end FreePlug.Detect
namespace FreePlug.Projective
open CapHomology
open PlanePatch LensTower Chiral.Orient
def perm (x : Frame) : Frame :=
  ⟨fun j => x.val (j - 1), (frame_iff _).mpr (by
    obtain ⟨h,e⟩ := (frame_iff x.val).mp x.prop
    refine ⟨fun j => h _,?_⟩
    rw [Fin.sum_univ_three] at e ⊢
    change ‖x.val 2‖ ^ 2 + ‖x.val 0‖ ^ 2 + ‖x.val 1‖ ^ 2 = 5
    linarith)⟩
def cycle : C(Plane,Plane) where
  toFun := Quotient.lift (fun v => q (perm v)) (by
    intro x y e
    obtain ⟨a,rfl⟩ := (qeq x y).mp (Quotient.sound e)
    exact (qeq _ _).mpr ⟨a,rfl⟩)
  continuous_toFun := by
    apply FreePlug.quotient.continuous_iff.mpr
    apply FreePlug.quotient.continuous.comp (f := perm)
    apply subtype_mk
    apply continuous_pi
    intro i
    exact (continuous_apply (i-1)).comp continuous_subtypeVal
lemma cycle_cube (x : Plane) : cycle (cycle (cycle x)) = x := by
  obtain ⟨v,rfl⟩ := FreePlug.quotient.surjective x
  apply congrArg q (show perm (perm (perm v)) = v from ?_)
  apply Subtype.ext
  funext j
  fin_cases j <;> rfl
lemma cycle_face (i : Fin 3) : cycle.comp (face i) = face (i+1) := by
  apply map_ext
  intro x
  apply congrArg q (show perm (faceRep i x) = faceRep (i+1) x from ?_)
  apply Subtype.ext
  funext j
  fin_cases i <;> fin_cases j <;> rfl
def action : H3 Plane ⟶ H3 Plane := homologyMap (singular.map (ofHom cycle)) 3
def edge (i : Fin 3) : H3 S3 ⟶ H3 Plane := homologyMap (singular.map (ofHom (face i))) 3
lemma step (i : Fin 3) : edge i ≫ action = edge (i+1) := by
  unfold edge action
  rw [← homologyMap_comp,← singular.map_comp]
  change homologyMap (singular.map (ofHom (cycle.comp (face i)))) 3 = _
  rw [cycle_face]
lemma period (x : H3 Plane) : action (action (action x)) = x := by
  change (action ≫ action ≫ action) x = x
  unfold action
  rw [← homologyMap_comp,← homologyMap_comp,← singular.map_comp,← singular.map_comp]
  have e : ofHom cycle ≫ ofHom cycle ≫ ofHom cycle = 𝟙 _ :=
    TopCat.hom_ext (map_ext cycle_cube)
  rw [e,singular.map_id,homologyMap_id]
  rfl
abbrev part (b : Bool) := chainOf ↥(patch b)
def joinMap : part false ⊞ part true ⟶ chainOf Plane :=
  biprod.desc (singular.map (OpenCover.into (patch false)))
    (singular.map (OpenCover.into (patch true)))
lemma join_iso : IsIso (homologyMap joinMap 3) := by
  let U := patch false
  let W := patch true
  let i := singular.map (OpenCover.left U W)
  let j := singular.map (OpenCover.right U W)
  let G := biprod.desc (pushout.inl i j) (pushout.inr i j)
  have s := glueExact i j
  have z₂ := (circle_high 1 one_ne_zero).of_iso (homologyIso PlanePatch.overlapEquiv 2)
  have z₃ := (circle_high 2 (by decide)).of_iso (homologyIso PlanePatch.overlapEquiv 3)
  have : Mono (homologyMap G 3) := (s.homology_exact₂ 3).mono_g (z₃.eq_of_src _ _)
  have : Epi (homologyMap G 3) := (s.homology_exact₃ 3 2 rfl).epi_f (z₂.eq_of_tgt _ _)
  have := isIso_of_mono_of_epi (homologyMap G 3)
  have := OpenCover.quasi_cmp U W (patch_open _) (patch_open _) patch_cover
  have : IsIso (homologyMap (OpenCover.comparison U W) 3) :=
    (isoOfQuasiIsoAt _ 3).isIso_hom
  have h : G ≫ OpenCover.comparison U W = joinMap := by
    apply biprod.hom_ext'
    · unfold G joinMap
      rw [← assoc,biprod.inl_desc,biprod.inl_desc]
      exact pushout.inl_desc _ _ _
    · unfold G joinMap
      rw [← assoc,biprod.inr_desc,biprod.inr_desc]
      exact pushout.inr_desc _ _ _
  rw [← h,homologyMap_comp]
  infer_instance
lemma rank_bound : AtMost (H3 Plane) 2 := by
  have := preservesBinaryBiproducts_of_preservesBiproducts (homologyFunctor CapHomology.V (.down ℕ) 3)
  let e := (homologyFunctor CapHomology.V (.down ℕ) 3).mapBiprod (part false) (part true)
  have a (i) := sphere_three.transport (homologyIso (patchEquiv i) 3)
  have := join_iso
  exact (((a false).sum (a true)).transport e).transport (asIso (homologyMap joinMap 3)).symm
lemma patch_face (b : Bool) (x : S3) : face (lead b) x ∈ patch b := by
  rw [show face (lead b) x = q (faceRep (lead b) x) from rfl,mag_sq]
  have t := (Puncture.sphere_iff _).mp x.prop
  cases b <;> norm_num [lead,faceRep] <;>
    nlinarith [sq_nonneg ‖x.val 0‖,sq_nonneg ‖x.val 1‖]
def localFace (b : Bool) : C(S3,↥(patch b)) :=
  ⟨fun x => ⟨face (lead b) x,patch_face b x⟩,(face _).continuous.subtype_mk _⟩
def left : chainOf S3 ⟶ part false ⊞ part true :=
  singular.map (ofHom (localFace false)) ≫ biprod.inl
def right : chainOf S3 ⟶ part false ⊞ part true :=
  singular.map (ofHom (localFace true)) ≫ biprod.inr
lemma left_edge : homologyMap left 3 ≫ homologyMap joinMap 3 = edge 1 := by
  rw [← homologyMap_comp,left,joinMap,assoc,biprod.inl_desc,← singular.map_comp]
  rfl
lemma right_edge : homologyMap right 3 ≫ homologyMap joinMap 3 = edge 2 := by
  rw [← homologyMap_comp,right,joinMap,assoc,biprod.inr_desc,← singular.map_comp]
  rfl
lemma separate (x y : H3 S3) (h : edge 1 x = edge 2 y) : edge 1 x = 0 := by
  have hi := join_iso
  have k : homologyMap left 3 x = homologyMap right 3 y := by
    apply (ModuleCat.mono_iff_injective (homologyMap joinMap 3)).mp (by infer_instance)
    rw [← left_edge,← right_edge] at h
    exact h
  let l : part false ⊞ part true ⟶ part false ⊞ part true := biprod.fst ≫ biprod.inl
  have el : left ≫ l = left := by simp [l,left]
  have er : right ≫ l = 0 := by simp [l,right]
  have k' : (homologyMap left 3 ≫ homologyMap l 3) x =
      (homologyMap right 3 ≫ homologyMap l 3) y :=
    congrArg (homologyMap l 3).hom k
  rw [← homologyMap_comp,← homologyMap_comp,el,er,homologyMap_zero] at k'
  change homologyMap left 3 x = 0 at k'
  rw [← left_edge]
  exact (congrArg (homologyMap joinMap 3).hom k').trans (map_zero _)
lemma sum_zero (x : H3 S3) : edge 0 x + edge 1 x + edge 2 x = 0 := by
  have e₁ : action (edge 1 x) = edge 2 x := congrArg (fun f => f.hom x) (step 1)
  have e₂ : action (edge 2 x) = edge 0 x := congrArg (fun f => f.hom x) (step 2)
  by_cases h : edge 1 x = edge 2 x
  · have z := separate x x h
    rw [← e₂,← h,z]
    simp
  have := rank_bound.finite
  have hm : ∃ y, action.hom y ≠ y := ⟨edge 1 x,fun k => h (k.symm.trans e₁)⟩
  have t := (Chiral.ShellRep.cyclotomic action.hom rank_bound.rank period hm).2 (edge 1 x)
  change edge 1 x + action (edge 1 x) + action (action (edge 1 x)) = 0 at t
  rw [e₁,e₂] at t
  rw [add_assoc,add_comm]
  exact t
end FreePlug.Projective
namespace Chiral.Orient
open CapHomology Relative Cap FreePlug LensTower
lemma seam_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (z : Cn X 3) (hz : bd z = 0) (he : bd (send f z) = 0) :
    seamClass (send f z) he = seamClass z hz ≫ homologyMap (inc f) 3 := by
  rw [seam_eq,seam_map _ z hz]
end Chiral.Orient
namespace Chiral.LocalLift
open CapHomology Pinch Relative Orient DoubleCyl
section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
def ev (X : Type) [TopologicalSpace X] : Cn X 4 →+ H4 X where
  toFun v := (v ≫ classExt X 4).hom (1 : ℚ)
  map_zero' := by rw [zero_comp]; rfl
  map_add' x y := by rw [add_comp]; rfl
lemma ev_cycle (x : Cn X 4) (h : bd x = 0) : ev X x = class4 x h := by
  exact (class4_eq x h).symm
lemma ev_push (g : C(X,Y)) (x : Cn X 4) (h : bd x = 0) :
    ev Y (send g x) = push4 g (ev X x) := by
  rw [ev_cycle x h]
  exact Attach.eval_push g x h
def along (q : C(X,Y)) : C(X × I,Y × I) :=
  ⟨fun w => (q w.1,w.2),(q.continuous.comp continuous_fst).prodMk continuous_snd⟩
lemma bd_along (q : C(X,Y)) (z : Cn X 3) (hz : bd z = 0) :
    bd (send (along q) (collar z) - collar (send q z)) = 0 := by
  have he : bd (send q z) = 0 := by rw [bd_send,hz]; simp [send]
  have h (t : I) : (along q).comp (slice X t) = (slice Y t).comp q := rfl
  rw [bd_sub,bd_send,bd_collar _ hz,bd_collar _ he,send_sub]
  simp only [send_comp,h,sub_self]
lemma radial_zero (g : C(X,Y)) (v : H4 (X × I)) : push4 (radial g) v = 0 := by
  let a : C(X × I, Cone g) := constMap _ (vertex g)
  let h : TopCat.Homotopy (ofHom a) (ofHom (radial g)) :=
    { toFun := fun x => radial g (x.2.1,x.1 * x.2.2)
      continuous_toFun := (radial g).continuous.comp (by fun_prop)
      map_zero_left := by
        rintro ⟨l,t⟩
        change radial g (l,0*t) = vertex g
        rw [zero_mul,radial,coe_mk,delay_zero,mid_zero]; rfl
      map_one_left := by
        rintro ⟨l,t⟩
        change radial g (l,1*t) = _
        rw [one_mul]; rfl }
  exact (congr_hom
    (TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor h Q 4) v).symm.trans
      (push4_const _ _)
end
section
variable {L L' : Type} [TopologicalSpace L] [TopologicalSpace L']
lemma pushed_closed (q : C(L',L)) (z : Cn L' 3) (hz : bd z = 0) : bd (send q z) = 0 := by
  rw [bd_send,hz]
  simp [send]
end
end Chiral.LocalLift
namespace FreePlug.Van
section
open Chiral Chiral.LocalLift
open CapHomology Pinch Relative Orient DoubleCyl
variable {L L' A A' : Type} [TopologicalSpace L] [TopologicalSpace L']
  [TopologicalSpace A] [TopologicalSpace A'] {g : C(L,A)} {g' : C(L',A')}
  {q : C(L',L)} {r : C(A',A)} (k : g.comp q = r.comp g')
  (z : Cn L' 3) (hz : bd z = 0) (t : Cn A' 4) (ht : bd t = send g' z)
include k ht in
lemma change_boundary : bd (send r t) = send g (send q z) := by
  rw [bd_send,ht,send_comp,send_comp,k]
lemma collar_change :
    send (inducedCone k) (sector g' z t) - sector g (send q z) (send r t) =
      send (radial g) (send (along q) (collar z) - collar (send q z)) -
      send (constMap (L × I) (vertex g))
        (send (along q) (collar z) - collar (send q z)) := by
  have h : (inducedCone k).comp (radial g') = (radial g).comp (along q) := by
    apply map_ext
    rintro ⟨l,t⟩
    exact inducedCone_mid k l (delay t)
  have i : (inducedCone k).comp (includeCap g') = (includeCap g).comp r := rfl
  have a : (inducedCone k).comp (constMap A' (vertex g')) =
      (constMap A (vertex g)).comp r := rfl
  have b : (inducedCone k).comp (constMap (L' × I) (vertex g')) =
      (constMap (L × I) (vertex g)).comp (along q) := rfl
  simp only [sector,send_add,send_sub,send_comp,h,i,a,b]
  abel
lemma natural :
    push4 (inducedCone k) (closedSector g' z hz t ht) =
      closedSector g (send q z) (pushed_closed q z hz) (send r t) (change_boundary k z t ht) := by
  unfold closedSector
  rw [← ev_cycle,← ev_cycle,← ev_push _ _ (bd_sector _ _ hz _ ht),← sub_eq_zero,
    ← map_sub,collar_change,map_sub,ev_push _ _ (bd_along q z hz),ev_push _ _ (bd_along q z hz),
    radial_zero,push4_const,sub_zero]
end
section
open LensTower
open Detect
def scale (p : Shell) := A2.cbrt (1 - c p)
def diff (p : Shell) := z p - scale p
def quad (p : Shell) := z p ^ 2 + scale p * z p + scale p ^ 2
def second (p : Shell) := (c p : ℂ) * v p
lemma cubic (p : Shell) : scale p ^ 3 = 1 - (c p : ℂ) := by
  rw [scale,A2.cbrt_pow (sub_nonneg.mpr (cutoff_bounds _).2),ofReal_sub,
    ofReal_one]
lemma compatible (p : Shell) : u p * second p = quad p * diff p := by
  have e : z p ^ 3 = 1 - (c p : ℂ) + c p * (u p * v p) := p.prop
  unfold second quad diff
  linear_combination cubic p - e
lemma cover (p : Shell) :
    (u p,diff p) ≠ (0 : ℂ × ℂ) ∨ (quad p,second p) ≠ (0 : ℂ × ℂ) := by
  by_cases h : (u p,diff p) = (0 : ℂ × ℂ)
  · right
    have hu : u p = 0 := congrArg Prod.fst h
    have hz : z p = scale p := sub_eq_zero.mp (congrArg Prod.snd h)
    intro e
    have hq : quad p = 0 := congrArg Prod.fst e
    have hv : (c p : ℂ) * v p = 0 := congrArg Prod.snd e
    have k : 3 * scale p ^ 2 = 0 := by
      unfold quad at hq
      rw [hz] at hq
      linear_combination hq
    have l : scale p = 0 := by simpa using k
    have hc : (c p : ℂ) = 1 := by
      have j := cubic p
      rw [l,zero_pow (by decide)] at j
      exact (sub_eq_zero.mp j.symm).symm
    rw [hc,one_mul] at hv
    have unit : ‖u p‖ ^ 2 + ‖v p‖ ^ 2 = 1 := (Puncture.sphere_iff _).mp p.val.1.prop
    simp [hu,hv] at unit
  exact .inl h
lemma diff_cont : Continuous diff := by unfold diff z scale c; (have := FreePlug.cutoff_cont; have := FreePlug.A2.cbrt_cont; fun_prop)
lemma quad_cont : Continuous quad := by unfold quad z scale c; (have := FreePlug.cutoff_cont; have := FreePlug.A2.cbrt_cont; fun_prop)
lemma second_cont : Continuous second := by unfold second c v; (have := FreePlug.cutoff_cont; fun_prop)
end
end FreePlug.Van
namespace Chiral.Pinch.Proj
section
open FreePlug FreePlug.Surfaces PlanePatch
open CapHomology
def line : Set Plane := {x | ∃ v : Frame, q v = x ∧ ∑ k, v.val k = 0}
lemma mem_line (v : Frame) : q v ∈ line ↔ ∑ k, v.val k = 0 := by
  refine ⟨?_,fun h => ⟨v,rfl,h⟩⟩
  rintro ⟨w,e,hw⟩
  obtain ⟨a,rfl⟩ := (qeq v w).mp e.symm
  simp only [phase,← Finset.mul_sum,hw,mul_zero]
def first : C(↥line,Plane) := ⟨Subtype.val,continuous_subtypeVal⟩
end
section
open FreePlug PlanePatch
def amount (z : Pair) : ℝ := ‖z.1-1‖^2 + ‖z.2‖^2 + 1
lemma amount_pos (z : Pair) : 0 < amount z := by unfold amount; positivity
def scale (z : Pair) := sqrt (5 / amount z)
lemma scale_pos (z : Pair) : 0 < scale z :=
  sqrt_pos.mpr (div_pos (by norm_num) (amount_pos z))
def raw (z : Pair) : F := ![(scale z : ℂ)*(z.1-1),(scale z : ℂ)*z.2,(scale z : ℂ)]
lemma length_raw (z : Pair) : ∑ i, ‖raw z i‖ ^ 2 = 5 := by
  have e : (scale z)^2 = 5 / amount z :=
    sq_sqrt (div_pos (by norm_num) (amount_pos z)).le
  calc
    _ = (scale z)^2 * amount z := by
      simp [raw,Fin.sum_univ_three,norm_real,
        norm_of_nonneg (scale_pos z).le,amount]
      ring
    _ = 5 := by rw [e,div_mul_cancel₀ _ (amount_pos z).ne']
lemma cont_raw : Continuous raw := by
  have h : Continuous scale := Real.continuous_sqrt.comp
    (continuous_const.div (show Continuous amount by unfold amount; fun_prop)
      (fun z => (amount_pos z).ne'))
  apply continuous_pi
  intro i
  fin_cases i <;> simp only [raw] <;> fun_prop
end
section
open FreePlug FreePlug.Surfaces PlanePatch
def side (b : Bool) : Fin 3 := if b then 0 else 2
def left (b : Bool) : Set ↥line := {x | entry (side b) (side b) x.val ≠ 0}
lemma left_open (b : Bool) : IsOpen (left b) :=
  isOpen_ne_fun ((entry_cont _ _).comp continuous_subtypeVal) continuous_const
lemma window (b : Bool) (v : Frame) (h : q v ∈ line) :
    (⟨q v,h⟩ : ↥line) ∈ left b ↔ v.val (side b) ≠ 0 := by
  change conj (v.val (side b)) * v.val (side b) ≠ 0 ↔ _
  simp
lemma windows : left false ∪ left true = Set.univ := by
  apply Set.eq_univ_of_forall
  rintro ⟨x,hx⟩
  obtain ⟨v,rfl⟩ := FreePlug.quotient.surjective x
  rw [Set.mem_union,window,window]
  change v.val 2 ≠ 0 ∨ v.val 0 ≠ 0
  by_contra! h
  have k := (mem_line v).mp hx
  rw [Fin.sum_univ_three,h.1,h.2,zero_add,add_zero] at k
  apply frame_ne_zero v
  funext i
  fin_cases i <;> first | exact h.1 | exact h.2 | exact k
def linearLift (b : Bool) (z : ℂ) : F :=
  let r := raw (z+1,-(z+1))
  if b then ![r 2,r 1,r 0] else r
lemma linear_sum (b : Bool) (z : ℂ) : ∑ j, linearLift b z j = 0 := by
  cases b <;> simp [linearLift,raw,Fin.sum_univ_three] <;> ring
lemma linear_len (b : Bool) (z : ℂ) : ∑ j, ‖linearLift b z j‖^2 = 5 := by
  have h := length_raw (z+1,-(z+1))
  cases b
  · exact h
  · rw [Fin.sum_univ_three] at h ⊢
    change ‖raw (z+1,-(z+1)) 2‖^2 + ‖raw (z+1,-(z+1)) 1‖^2 +
      ‖raw (z+1,-(z+1)) 0‖^2 = 5
    linarith
def affineFrame (b : Bool) (z : ℂ) : Frame :=
  lineRep (linearLift b z) (linear_sum b z) (linear_len b z)
lemma affine_cont (b : Bool) : Continuous (affineFrame b) := by
  have c := cont_raw.comp (show Continuous (fun z : ℂ => (z+1,-(z+1))) by fun_prop)
  change Continuous (fun z => (⟨linearLift b z,_⟩ : Frame))
  apply subtype_mk
  cases b
  · exact c
  · have d (k : Fin 3) : Continuous (fun z : ℂ => raw (z+1,-(z+1)) k) :=
      (continuous_apply k).comp c
    apply continuous_pi
    intro j
    fin_cases j
    · exact d 2
    · exact d 1
    · exact d 0
lemma primary (b : Bool) (z : ℂ) :
    (affineFrame b z).val (side b) = scale (z+1,-(z+1)) := by cases b <;> rfl
lemma secondary (b : Bool) (z : ℂ) :
    (affineFrame b z).val (side (!b)) = ↑(scale (z+1,-(z+1))) * z := by
  cases b <;> simp [affineFrame,lineRep,side,linearLift,raw]
lemma primary_ne (b : Bool) (z : ℂ) : (affineFrame b z).val (side b) ≠ 0 :=
  (primary b z).trans_ne (ofReal_ne_zero.mpr (scale_pos _).ne')
def put (b : Bool) (z : ℂ) : ↥(left b) :=
  ⟨⟨q (affineFrame b z),(mem_line _).mpr (linear_sum b z)⟩,
    (window b _ _).mpr (primary_ne b z)⟩
def get (b : Bool) (x : ↥(left b)) : ℂ :=
  entry (side b) (side (!b)) x.val.val / entry (side b) (side b) x.val.val
lemma get_q (b : Bool) (x : ↥(left b)) (v : Frame) (hv : q v = x.val.val) :
    get b x = v.val (side (!b)) / v.val (side b) := by
  have h : entry (side b) (side b) x.val.val ≠ 0 := x.prop
  unfold get
  rw [← hv] at h ⊢
  change conj (v.val (side b)) * v.val (side (!b)) /
    (conj (v.val (side b)) * v.val (side b)) = _
  exact mul_div_mul_left _ _ (left_ne_zero_of_mul h)
lemma get_put (b : Bool) (z : ℂ) : get b (put b z) = z := by
  rw [get_q b _ (affineFrame b z) rfl,primary,secondary,
    mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr (scale_pos _).ne')]
lemma get_inj (b : Bool) : Injective (get b) := by
  intro x y e
  obtain ⟨v,hv⟩ := FreePlug.quotient.surjective x.val.val
  obtain ⟨w,hw⟩ := FreePlug.quotient.surjective y.val.val
  have ax : entry (side b) (side b) x.val.val ≠ 0 := x.prop
  have ay : entry (side b) (side b) y.val.val ≠ 0 := y.prop
  rw [← hv] at ax
  rw [← hw] at ay
  have hn := right_ne_zero_of_mul ax
  have hk := right_ne_zero_of_mul ay
  rw [get_q _ _ _ hv,get_q _ _ _ hw] at e
  replace e := (div_eq_div_iff hn hk).mp e
  have s := (mem_line v).mp (hv.symm ▸ x.val.prop)
  have t := (mem_line w).mp (hw.symm ▸ y.val.prop)
  rw [Fin.sum_univ_three] at s t
  apply Subtype.ext
  apply Subtype.ext
  rw [← hv,← hw]
  apply planeIn_inj
  apply (Projectivization.mk_eq_mk_iff' ℂ v.val w.val (frame_ne_zero v)
    (frame_ne_zero w)).mpr
  refine ⟨v.val (side b) / w.val (side b),?_⟩
  funext i
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [div_mul_eq_mul_div,div_eq_iff hk,mul_comm]
  cases b <;> fin_cases i <;> simp [side] at e ⊢
  all_goals try first | exact e.symm | exact mul_comm _ _
  · linear_combination v.val 2 * t - w.val 2 * s + e
  · linear_combination v.val 0 * t - w.val 0 * s + e
def affine (b : Bool) : ℂ ≃ₜ ↥(left b) where
  toFun := put b
  invFun := get b
  left_inv := get_put b
  right_inv x := get_inj b (get_put b _)
  continuous_toFun := ((FreePlug.quotient.continuous.comp (affine_cont b)).subtype_mk _).subtype_mk _
  continuous_invFun := by
    unfold get
    apply Continuous.div _ _ (fun x => x.prop)
    · exact (entry_cont _ _).comp (continuous_subtypeVal.comp continuous_subtypeVal)
    · exact (entry_cont _ _).comp (continuous_subtypeVal.comp continuous_subtypeVal)
section
open CapHomology
def flat (v : Frame) : F := ![v.val 0,v.val 1,-(v.val 0+v.val 1)]
def mass (v : Frame) := ∑ i, ‖flat v i‖^2
lemma mass_pos (v : Frame) : 0 < mass v := by
  obtain ⟨h,k⟩ := (frame_iff _).mp v.prop
  rw [Fin.sum_univ_three] at k
  rw [mass,Fin.sum_univ_three]
  change 0 < ‖v.val 0‖^2 + ‖v.val 1‖^2 + ‖flat v 2‖^2
  nlinarith [h 2,norm_nonneg (v.val 2),sq_nonneg ‖flat v 2‖]
def spread (v : Frame) := sqrt (5 / mass v)
def flattened (v : Frame) : Frame :=
  lineRep ((spread v : ℂ) • flat v) (by
    simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
    simp [flat,Fin.sum_univ_three]) (by
      have e : spread v ^ 2 = 5 / mass v :=
        sq_sqrt (div_pos (by norm_num) (mass_pos v)).le
      simp only [Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,← Finset.mul_sum,
        norm_real,norm_of_nonneg (show 0 ≤ spread v from sqrt_nonneg _),e]
      exact div_mul_cancel₀ _ (mass_pos v).ne')
lemma flat_cont : Continuous flat := by
  apply continuous_pi
  intro i
  have h (k : Fin 3) : Continuous (fun x : Frame => x.val k) :=
    (continuous_apply k).comp continuous_subtypeVal
  fin_cases i
  · exact h 0
  · exact h 1
  · exact ((h 0).add (h 1)).neg
lemma flattened_cont : Continuous flattened := by
  have h : Continuous mass := by
    unfold mass
    apply continuous_finsetSum
    intro i _
    exact (((continuous_apply i).comp flat_cont).norm).pow _
  have hs : Continuous spread :=
    Real.continuous_sqrt.comp (continuous_const.div h fun v => (mass_pos v).ne')
  exact ((continuous_ofReal.comp hs).smul flat_cont).subtype_mk _
lemma flat_phase (a : Circle) (v : Frame) :
    flat (phase a v) = (a : ℂ) • flat v := by
  funext i
  fin_cases i <;> simp [flat,phase,mul_add]
lemma flattened_phase (a : Circle) (v : Frame) :
    flattened (phase a v) = phase a (flattened v) := by
  have h : spread (phase a v) = spread v := by
    simp [spread,mass,flat_phase,a.norm_coe]
  apply Subtype.ext
  change (spread (phase a v) : ℂ) • flat (phase a v) =
      (a : ℂ) • ((spread v : ℂ) • flat v)
  rw [h,flat_phase,smul_comm]
lemma flattened_mem (v : Frame) : q (flattened v) ∈ line := by
  rw [mem_line]
  change ∑ i, ((spread v : ℂ) • flat v) i = 0
  simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
  simp [flat,Fin.sum_univ_three]
def retract : C(Plane,↥line) := by
  let f : Plane → ↥line := Quotient.lift (fun v => ⟨q (flattened v),flattened_mem v⟩) (by
    intro x y e
    obtain ⟨a,rfl⟩ := (qeq x y).mp (Quotient.sound e)
    exact Subtype.ext ((qeq _ _).mpr ⟨a,(flattened_phase a y).symm⟩))
  exact ⟨f,FreePlug.quotient.continuous_iff.mpr
    ((FreePlug.quotient.continuous.comp flattened_cont).subtype_mk _)⟩
lemma retract_first (x : ↥line) : retract (first x) = x := by
  obtain ⟨v,hv⟩ := FreePlug.quotient.surjective x.val
  have h := (mem_line v).mp (hv.symm ▸ x.prop)
  rw [Fin.sum_univ_three] at h
  have he : flat v = v.val := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact (eq_neg_of_add_eq_zero_right h).symm
  have hk : mass v = 5 := by
    rw [mass,he]
    exact ((frame_iff _).mp v.prop).2
  have hf : flattened v = v := by
    apply Subtype.ext
    change (spread v : ℂ) • flat v = v.val
    norm_num [spread,hk,he]
  apply Subtype.ext
  change (retract x.val).val = x.val
  rw [← hv]
  exact congrArg q hf
end
end
end Chiral.Pinch.Proj
namespace FreePlug.A2
open CapHomology
open Chiral Chiral.Calibration Chiral.Pinch DoubleCyl LensTower
lemma pair_rank {W : Type} [TopologicalSpace W] {s t : Set W}
    (hs : IsOpen s) (ht : IsOpen t) (hc : s ∪ t = Set.univ)
    (a : EndVanishing (chainOf ↥s))
    (b : EndVanishing (chainOf ↥t)) :
    finrank ℚ (H2 W) =
      finrank ℚ (homologyOf ↥(s ∩ t) 1) := by
  let p := glueExact (singular.map (OpenCover.left s t)) (singular.map (OpenCover.right s t))
  have := OpenCover.quasi_cmp s t hs ht hc
  have hi := p.isIso_δ 2 1 rfl (sumZero 2 a.h₂ b.h₂) (sumZero 1 a.h₁ b.h₁)
  exact ((isoOfQuasiIsoAt (OpenCover.comparison s t) 2).symm.toLinearEquiv.finrank_eq).trans
    (asIso (p.δ 2 1 rfl)).toLinearEquiv.finrank_eq
lemma common_rank :
    finrank ℚ (homologyOf ↥common 1) = 1 := by
  exact (homologyIso commonCircle 1).toLinearEquiv.finrank_eq.trans Mesh.circle_rank
lemma two_charts {r s : H} (ne : r ≠ s) :
    finrank ℚ (H2 ↥(panel r ∪ panel s)) = 1 := by
  let f := (Subtype.val : ↥(panel r ∪ panel s) → X)
  have h : f ⁻¹' panel r ∪ f ⁻¹' panel s = Set.univ := Set.eq_univ_of_forall (fun x => x.prop)
  rw [pair_rank ((panel_open r).preimage continuous_subtypeVal)
    ((panel_open s).preimage continuous_subtypeVal) h
    (HandleCover.ofEquiv (inside Set.subset_union_left).toHomotopyEquiv (panelVanishing r))
    (HandleCover.ofEquiv (inside Set.subset_union_right).toHomotopyEquiv (panelVanishing s))]
  let e := inside (Set.inter_subset_left.trans
    (show panel r ⊆ panel r ∪ panel s from Set.subset_union_left) :
      panel r ∩ panel s ⊆ panel r ∪ panel s)
  refine (homologyIso e.toHomotopyEquiv 1).toLinearEquiv.finrank_eq.trans ?_
  rw [intersection ne]
  exact common_rank
end FreePlug.A2
namespace Chiral.Pinch.Proj
open FreePlug PlanePatch CapHomology DoubleCyl
lemma overlap_test (z : ℂ) :
    z ≠ 0 ↔ (affine false z).val ∈ left true := by
  change z ≠ 0 ↔ (put false z).val ∈ left true
  unfold put
  rw [window]
  change z ≠ 0 ↔ (affineFrame false z).val (side (!false)) ≠ 0
  rw [secondary,mul_ne_zero_iff]
  exact (and_iff_right (ofReal_ne_zero.mpr (scale_pos _).ne')).symm
def overlap : A2.U ≃ₜ ↥(left false ∩ left true) :=
  ((affine false).subtype (p := fun z => z ∈ ({(0 : ℂ)}ᶜ : Set ℂ))
    (q := fun x : ↥(left false) => x.val ∈ left true) (fun z => overlap_test z)).trans
    ⟨⟨fun x => ⟨x.val.val,x.val.prop,x.prop⟩,
      fun x => ⟨⟨x.val,x.prop.1⟩,x.prop.2⟩,fun _ => rfl,fun _ => rfl⟩,
      by fun_prop,by fun_prop⟩
lemma left_vanishing (b : Bool) : EndVanishing (chainOf ↥(left b)) :=
  HandleCover.ofEquiv (affine b).symm.toHomotopyEquiv
    ⟨contractibleHomol Q ℂ 1 one_ne_zero,contractibleHomol Q ℂ 2 (by decide)⟩
lemma line_rank : finrank ℚ (H2 ↥line) = 1 := by
  rw [A2.pair_rank (left_open false) (left_open true) windows
    (left_vanishing false) (left_vanishing true)]
  let e := overlap.symm.toHomotopyEquiv.trans
    (A2.punctureC.toHomotopyEquiv.trans (A2.sphereP _))
  exact (homologyIso e 1).toLinearEquiv.finrank_eq.trans CapHomology.Mesh.circle_rank
end Chiral.Pinch.Proj
namespace Chiral.Pinch.Hopf
open FreePlug FreePlug.Surfaces LensTower Proj
def vec (x y : ℂ) : F := ![x,y,-(x+y)]
def mag (x y : ℂ) := ∑ i, ‖vec x y i‖ ^ 2
lemma mag_pos {x y : ℂ} (h : (x,y) ≠ (0 : ℂ × ℂ)) : 0 < mag x y := by
  rw [mag,Fin.sum_univ_three]
  change 0 < ‖x‖^2 + ‖y‖^2 + ‖vec x y 2‖^2
  by_cases e : x = 0
  · have b := norm_pos_iff.mpr (show y ≠ 0 from fun k => h (Prod.ext e k))
    positivity
  · have b := norm_pos_iff.mpr e
    positivity
def size (x y : ℂ) := sqrt (5 / mag x y)
def frame (x y : ℂ) (h : (x,y) ≠ (0 : ℂ × ℂ)) : Frame :=
  lineRep ((size x y : ℂ) • vec x y) (by
    simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
    simp [vec,Fin.sum_univ_three]) (by
      have e : size x y ^ 2 = 5 / mag x y :=
        sq_sqrt (div_pos (by norm_num) (mag_pos h)).le
      simp only [Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,← Finset.mul_sum,
        norm_real,norm_of_nonneg (show 0 ≤ size x y from sqrt_nonneg _),e]
      exact div_mul_cancel₀ _ (mag_pos h).ne')
def point (x y : ℂ) (h : (x,y) ≠ (0 : ℂ × ℂ)) : ↥line :=
  ⟨q (frame x y h),(mem_line _).mpr (by
    change ∑ i, (size x y : ℂ) * vec x y i = 0
    simp only [← Finset.mul_sum]
    simp [vec,Fin.sum_univ_three])⟩
lemma point_cont {X : Type} [TopologicalSpace X] {x y : X → ℂ}
    (hx : Continuous x) (hy : Continuous y) (h : ∀ t, (x t,y t) ≠ (0 : ℂ × ℂ)) :
    Continuous (fun t => point (x t) (y t) (h t)) := by
  have c : Continuous (fun t => vec (x t) (y t)) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [vec] <;> fun_prop
  have m : Continuous (fun t => mag (x t) (y t)) := by
    apply continuous_finsetSum
    intro i _
    exact (((continuous_apply _).comp c).norm).pow _
  have s : Continuous (fun t => size (x t) (y t)) :=
    Real.continuous_sqrt.comp (continuous_const.div m fun t => (mag_pos (h t)).ne')
  exact (FreePlug.quotient.continuous.comp
    (((continuous_ofReal.comp s).smul c).subtype_mk _)).subtype_mk _
lemma unit_ne (u : S3) : (u.val 0,u.val 1) ≠ (0 : ℂ × ℂ) := by
  intro e
  exact (Detect.unitIn u).prop (A2.veq (congrArg Prod.fst e) (congrArg Prod.snd e))
def hopf : C(S3,↥line) :=
  ⟨fun x => point (x.val 0) (x.val 1) (unit_ne x),
    point_cont (by fun_prop) (by fun_prop) unit_ne⟩
lemma vec_ne {x y : ℂ} (h : (x,y) ≠ (0 : ℂ × ℂ)) : vec x y ≠ 0 := by
  intro e
  exact h (Prod.ext (congrFun e 0) (congrFun e 1))
lemma stripped (x y : ℂ) (h : (x,y) ≠ (0 : ℂ × ℂ)) :
    planeIn (point x y h).val = project ⟨vec x y,vec_ne h⟩ :=
  (Projectivization.mk_eq_mk_iff' ℂ _ _ (frame_ne_zero (frame x y h))
    (vec_ne h)).mpr ⟨(size x y : ℂ),rfl⟩
lemma point_eq_iff {x y z w : ℂ} {h : (x,y) ≠ (0 : ℂ × ℂ)} {k : (z,w) ≠ (0 : ℂ × ℂ)} :
    point x y h = point z w k ↔ x*w = z*y := by
  rw [Subtype.ext_iff,← planeIn_inj.eq_iff,stripped,stripped]
  change Projectivization.mk ℂ (vec x y) (vec_ne h) =
    Projectivization.mk ℂ (vec z w) (vec_ne k) ↔ _
  rw [Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨c,hc⟩
    have a : c*z = x := congrFun hc 0
    have b : c*w = y := congrFun hc 1
    rw [← a,← b]; ring
  intro e
  obtain ⟨c,a,b⟩ : ∃ c : ℂ, c*z = x ∧ c*w = y := by
    by_cases hz : z = 0
    · have hw : w ≠ 0 := fun h0 => k (Prod.ext hz h0)
      refine ⟨y/w,?_,div_mul_cancel₀ _ hw⟩
      rw [hz,mul_zero]
      rw [hz,zero_mul] at e
      exact ((mul_eq_zero.mp e).resolve_right hw).symm
    refine ⟨x/z,div_mul_cancel₀ _ hz,?_⟩
    rw [div_mul_eq_mul_div,e,mul_comm z, mul_div_cancel_right₀ _ hz]
  refine ⟨c,?_⟩
  funext i
  fin_cases i <;> simp [vec,mul_add,a,b]
end Chiral.Pinch.Hopf
namespace FreePlug.Van
open LensTower
open Detect Chiral.Pinch Chiral.Pinch.Hopf
open Classical in
def image (p : Shell) : ↥Proj.line :=
  if h : (u p,diff p) ≠ (0 : ℂ × ℂ) then point (u p) (diff p) h
  else point (quad p) (second p) ((cover p).resolve_left h)
lemma image_first (p : Shell) (h : (u p,diff p) ≠ (0 : ℂ × ℂ)) :
    image p = point (u p) (diff p) h := by rw [image,dite_eq_left h]
lemma image_last (p : Shell) (h : (quad p,second p) ≠ (0 : ℂ × ℂ)) :
    image p = point (quad p) (second p) h := by
  unfold image
  split_ifs
  · exact point_eq_iff.mpr (compatible p)
  · rfl
lemma near {x y : Shell → ℂ} (hx : Continuous x) (hy : Continuous y)
    (e : ∀ p, ∀ h : (x p,y p) ≠ (0 : ℂ × ℂ), image p = point (x p) (y p) h)
    (p : Shell) (h : (x p,y p) ≠ (0 : ℂ × ℂ)) : ContinuousAt image p := by
  let s : Set Shell := {t | (x t,y t) ≠ (0 : ℂ × ℂ)}
  have op : IsOpen s := isOpen_ne_fun (hx.prodMk hy) continuous_const
  have hc : ContinuousOn image s := by
    rw [continuousOn_iff_continuous_domRestrict]
    have a : Continuous (fun t : ↥s => x t.val) := hx.comp continuous_subtypeVal
    have b : Continuous (fun t : ↥s => y t.val) := hy.comp continuous_subtypeVal
    exact (point_cont a b (fun t => t.prop)).congr (fun t => (e _ t.prop).symm)
  exact hc.continuousAt (op.mem_nhds h)
def ruling : C(Shell,↥Proj.line) :=
  ⟨image,continuous_iff_continuousAt.mpr (fun p => (cover p).elim
    (near (by unfold u; fun_prop) diff_cont image_first p)
    (near quad_cont second_cont image_last p))⟩
def pole : ↥Proj.line := point 1 0 (by simp)
lemma scale_inner (i : Fin 3) (x : S3) : scale (inner i x) = 1 := by
  simp [scale,c,inner,A2.cbrt]
lemma central {i : Fin 3} (h : root (label i) = 1) (x : S3) : ruling (inner i x) = pole := by
  have hq : quad (inner i x) = 3 := by
    rw [quad,scale_inner,show z (inner i x) = root (label i) from rfl,h]
    norm_num
  have hv : second (inner i x) = 0 := by simp [second,c,inner]
  have k : (quad (inner i x),second (inner i x)) ≠ (0 : ℂ × ℂ) := by
    rw [hq,hv]
    norm_num
  exact (image_last _ k).trans (point_eq_iff.mpr (by rw [hv]; ring))
def leftCoord (t : I) (x : S3) := 1 - (t.val : ℂ) + (t.val : ℂ) * x.val 0
def rightCoord (i : Fin 3) (t : I) := (t.val : ℂ) * (root (label i) - 1)
lemma valid {i : Fin 3} (h : root (label i) ≠ 1) (t : I) (x : S3) :
    (leftCoord t x,rightCoord i t) ≠ (0 : ℂ × ℂ) := by
  intro e
  have b := congrArg Prod.snd e
  have k := (mul_eq_zero.mp b).resolve_right (sub_ne_zero.mpr h)
  have a := congrArg Prod.fst e
  simp [leftCoord,k] at a
def contraction (i : Fin 3) :
    (constMap S3 pole).Homotopy (ruling.comp (inner i)) := by
  by_cases h : root (label i) = 1
  · exact { toFun := fun _ => pole
            continuous_toFun := continuous_const
            map_zero_left := fun _ => rfl
            map_one_left := fun x => (central h x).symm }
  refine { toFun := fun y => point _ _ (valid h y.1 y.2)
           continuous_toFun := ?_
           map_zero_left := ?_
           map_one_left := ?_ }
  · exact point_cont (x := fun y : I × S3 => leftCoord y.1 y.2)
      (y := fun y => rightCoord i y.1) (by unfold leftCoord; fun_prop)
      (by unfold rightCoord; fun_prop) (fun y => valid h y.1 y.2)
  · intro x
    exact point_eq_iff.mpr (by simp [leftCoord,rightCoord])
  · intro x
    have d : diff (inner i x) = root (label i) - 1 := by rw [diff,scale_inner]; rfl
    have k : (u (inner i x),diff (inner i x)) ≠ (0 : ℂ × ℂ) :=
      fun e => sub_ne_zero.mpr h (d.symm.trans (congrArg Prod.snd e))
    refine Eq.trans ?_ (image_first _ k).symm
    apply point_eq_iff.mpr
    rw [d,show u (inner i x) = x.val 0 from rfl]
    simp [leftCoord,rightCoord]
end FreePlug.Van
namespace Chiral.Pinch.Hopf
open FreePlug FreePlug.Surfaces LensTower Proj
lemma pair_ne (x : A2.P) : (x.val 0,x.val 1) ≠ (0 : ℂ × ℂ) :=
  fun e => x.prop (A2.veq (congrArg Prod.fst e) (congrArg Prod.snd e))
lemma hopf_back (x : A2.P) :
    hopf (Detect.back x) = point (x.val 0) (x.val 1) (pair_ne x) := by
  apply point_eq_iff.mpr
  change (‖x.val‖⁻¹ • x.val 0) * x.val 1 = x.val 0 * (‖x.val‖⁻¹ • x.val 1)
  rw [smul_mul_assoc,mul_smul_comm]
lemma face_ne (j : Fin 3) (x : S3) : (faceVec j x 0,faceVec j x 1) ≠ (0 : ℂ × ℂ) := by
  intro e
  fin_cases j
  · have h : (2:ℂ) = 0 := congrArg Prod.fst e
    norm_num at h
  · have h : (2:ℂ) = 0 := congrArg Prod.snd e
    norm_num at h
  · exact unit_ne x e
def facePair (j : Fin 3) : C(S3,A2.P) :=
  ⟨fun x => ⟨!₂[faceVec j x 0,faceVec j x 1],by
    intro e
    exact face_ne j x (Prod.ext (congrArg (fun v : V => v 0) e) (congrArg (fun v : V => v 1) e))⟩,by
    apply subtype_mk
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop⟩
def bound : C(Seams,S3) :=
  ⟨fun z => Detect.back (facePair z.1 z.2),
    continuous_prod_of_discrete_left.mpr fun i => Detect.back.continuous.comp
      (facePair i).continuous⟩
lemma square (x : Seams) : retract (seams face x) = hopf (bound x) := by
  change retract (face x.1 x.2) = hopf (Detect.back (facePair x.1 x.2))
  rw [hopf_back]
  rfl
lemma bound_two (x : S3) : bound (2,x) = x := by
  have e : facePair 2 x = Detect.unitIn x := Subtype.ext (A2.veq rfl rfl)
  change Detect.back (facePair 2 x) = x
  rw [e]
  exact Subtype.ext (show ‖x.val‖⁻¹ • x.val = x.val by
    rw [mem_sphere_zero_iff_norm.mp x.prop,inv_one,one_smul])
end Chiral.Pinch.Hopf
namespace FreePlug.Van
open LensTower
section
open Detect Chiral.Pinch Chiral.Pinch.Hopf
lemma scale_outer (x : S3) : scale (rawOuter x) = 0 := by
  have h := cubic (rawOuter x)
  simpa [c,rawOuter] using h
lemma ruling_outer (x : S3) : ruling (outer (q3 x)) = hopf (doubleMap x) := by
  rw [outer_q3]
  change image (rawOuter x) = hopf (Detect.back (rawDouble x))
  rw [hopf_back]
  rcases cover (rawOuter x) with h | h
  · rw [image_first _ h,point_eq_iff,diff,scale_outer,sub_zero]
    change co x 0 ^ 3 * conj (co x 1) = co x 0 ^ 2 * (co x 0 * conj (co x 1))
    ring
  · rw [image_last _ h,point_eq_iff,quad,scale_outer,second,
      show c (rawOuter x) = 1 from cutoff_one,ofReal_one]
    change ((co x 0 * conj (co x 1)) ^ 2 + 0 * (co x 0 * conj (co x 1)) + 0 ^ 2) *
      conj (co x 1) = co x 0 ^ 2 * (1 * conj (co x 1) ^ 3)
    ring
end
section
open DoubleCyl Chiral.Pinch Chiral.Pinch.Hopf
def sweep : C(Seams × I,↥Proj.line) :=
  ⟨fun x => contraction x.1.1 (x.2,x.1.2),by
    have h : Continuous (fun y : Fin 3 × (I × S3) => contraction y.1 y.2) :=
      continuous_prod_of_discrete_left.mpr fun i => (contraction i).continuous
    exact h.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))⟩
def coned : C(Cone (seams inner),↥Proj.line) :=
  desc (pt Seams) (seams inner) (constMap _ pole) ruling sweep
    (fun x => (contraction x.1).map_zero_left x.2)
    (fun x => (contraction x.1).map_one_left x.2)
lemma coned_outer (x : S3) : coned (shellOuter (q3 x)) = hopf (doubleMap x) :=
  ruling_outer x
end
end FreePlug.Van
namespace Chiral.Pinch.Hopf
open FreePlug FreePlug.Surfaces LensTower Proj
open DoubleCyl LocalForm Relative
def collapse : C(PlaneCone,Cone hopf) :=
  desc (pt Seams) (seams face) (constMap _ (vertex hopf))
    ((includeCap hopf).comp retract)
    ⟨fun z => mid (pt S3) hopf (bound z.1,z.2),
      (mid_cont _ _).comp ((bound.continuous.comp continuous_fst).prodMk continuous_snd)⟩
    (by intro z; rw [coe_mk,mid_zero]; rfl)
    (by intro z; rw [coe_mk,mid_one,ContinuousMap.comp_apply,square]; rfl)
end Chiral.Pinch.Hopf
namespace FreePlug.Van
open LensTower CapHomology Chiral Chiral.Pinch Chiral.Pinch.Hopf
open Calibration Relative Orient LocalForm DoubleCyl LocalLift
def quotient3 : C(S3,L3) := ⟨q3,covering3.toIsQuotientMap.continuous⟩
abbrev rim3 := shellOuter.comp quotient3
lemma down : shellOuter.comp quotient3 = (idMap _).comp rim3 := rfl
lemma across : hopf.comp doubleMap = coned.comp rim3 :=
  map_ext fun x => (coned_outer x).symm
lemma down_bijective : Bijective (pushAt 2 (inducedCone down)) := by
  have e : ⇑(pushAt 2 (inducedCone down)) ∘ pushAt 2 (includeCap rim3) =
      pushAt 2 (includeCap shellOuter) := by
    funext x
    rw [Function.comp_apply,pushAt_comp]
    rfl
  have q : Bijective (⇑(pushAt 2 (inducedCone down)) ∘ pushAt 2 (includeCap rim3)) := by
    rw [e]
    exact includeCap_bij _ Mesh.lens_three
  refine ⟨?_,Surjective.of_comp q.surjective⟩
  intro x y h
  have onto := (includeCap_bij rim3 PlanePatch.sphere_bounds.1).surjective
  obtain ⟨a,rfl⟩ := onto x
  obtain ⟨b,rfl⟩ := onto y
  exact congrArg _ (q.injective h)
def downIso : H2 (Cone rim3) ≃ₗ[ℚ] H2 ShellCone :=
  LinearEquiv.ofBijective _ down_bijective
def shell (a : Dual (Cone hopf)) : Dual ShellCone :=
  (pull (inducedCone across) a).comp downIso.symm.toLinearMap
lemma shell_pull (a : Dual (Cone hopf)) :
    pull (inducedCone down) (shell a) = pull (inducedCone across) a :=
  LinearMap.ext fun x => congrArg (pull (inducedCone across) a) (downIso.symm_apply_apply x)
lemma compare (a : Dual (Cone hopf)) (v : H4 (Cone rim3)) :
    sqr (push4 (inducedCone down) v) (shell a) = sqr (push4 (inducedCone across) v) a := by
  rw [← pull_sqr,shell_pull,pull_sqr]
lemma send_identity {X : Type} [TopologicalSpace X] {n : ℕ} (t : Cn X n) :
    send (idMap X) t = t := by
  unfold send inc
  have eq : ofHom (idMap X) = 𝟙 (TopCat.of X) := rfl
  rw [eq,singular.map_id,id_f,Category.comp_id]
variable (z : Cn S3 3) (hz : bd z = 0) (t : Cn (Cone (seams inner)) 4)
  (ht : bd t = send shellOuter (send quotient3 z))
include ht in
lemma rim_bound : bd t = send rim3 z := by rw [ht,send_comp]
include ht in
lemma hopf_bound : bd (send coned t) = send hopf (send doubleMap z) :=
  change_boundary across z t (rim_bound z t ht)
lemma sector_compare (a : Dual (Cone hopf)) :
    sqr (closedSector shellOuter (send quotient3 z) (pushed_closed quotient3 z hz) t ht)
      (shell a) = sqr (closedSector hopf (send doubleMap z) (pushed_closed doubleMap z hz)
        (send coned t) (hopf_bound z t ht)) a := by
  have e := compare a (closedSector rim3 z hz t (rim_bound z t ht))
  rw [natural down z hz t (rim_bound z t ht),natural across z hz t (rim_bound z t ht)] at e
  simpa only [send_identity] using e
lemma left_triangle : shellOuter.comp (idMap L3) = turnLeft.comp rim := rfl
variable (u : Cn Upper 4) (hu : bd u = send rim (send quotient3 z))
include hu in
lemma left_bound : bd (send turnLeft u) = send shellOuter (send quotient3 z) := by
  rw [bd_send,hu,send_comp]
  rfl
lemma left_sector :
    push4 toShell (closedSector rim (send quotient3 z) (pushed_closed quotient3 z hz) u hu) =
      closedSector shellOuter (send quotient3 z) (pushed_closed quotient3 z hz)
        (send turnLeft u) (left_bound z u hu) := by
  have e := natural left_triangle (send quotient3 z) (pushed_closed quotient3 z hz) u hu
  rw [show inducedCone left_triangle = toShell from rfl] at e
  simpa only [send_identity] using e
lemma upper_compare (a : Dual (Cone hopf)) :
    sqr (push4 toShell (closedSector rim (send quotient3 z) (pushed_closed quotient3 z hz)
      u hu)) (shell a) =
        sqr (closedSector hopf (send doubleMap z) (pushed_closed doubleMap z hz)
          (send coned (send turnLeft u))
          (hopf_bound z (send turnLeft u) (left_bound z u hu))) a := by
  rw [left_sector z hz u hu,sector_compare z hz]
end FreePlug.Van
namespace FreePlug.Power
open CapHomology
open LensTower Chiral.Relative Chiral.Orient Detect
def readBase : C(Shell,S3) := ⟨fun x => x.val.1,by fun_prop⟩
lemma actual (x : H3 S3) :
    pushAt 3 (outer.comp Van.quotient3) x =
      ∑ i : Fin 3, pushAt 3 (inner i) ((3:ℕ) • pushAt 3 mirror x) := by
  obtain ⟨y,hy⟩ := outer_sum (pushAt 3 Van.quotient3 x)
  rw [pushAt_comp] at hy
  have k := congrArg (pushAt 3 readBase) hy
  rw [map_sum,pushAt_comp,show readBase.comp (outer.comp Van.quotient3) = third from rfl,cubic_degree] at k
  have k' (i : Fin 3) : pushAt 3 readBase (pushAt 3 (inner i) y) = y := by
    rw [pushAt_comp,show readBase.comp (inner i) = idMap S3 from rfl]
    have e : ofHom (idMap S3) = 𝟙 _ := rfl
    unfold pushAt Chiral.Relative.inc
    rw [e,singular.map_id,homologyMap_id]
    rfl
  simp only [k',Finset.sum_const,Finset.card_univ,Fintype.card_fin,LinearMap.smul_apply] at k
  change (9 : ℕ) • pushAt 3 mirror x = (3:ℕ) • y at k
  rw [← Nat.cast_smul_eq_nsmul ℚ,← Nat.cast_smul_eq_nsmul ℚ] at k
  norm_num at k
  have e : y = (3:ℕ) • pushAt 3 mirror x := by
    calc
      y = (1/3:ℚ) • ((3:ℚ) • y) := by module
      _ = _ := by rw [← k,← Nat.cast_smul_eq_nsmul ℚ]; norm_num; module
  rw [hy,e]
end FreePlug.Power
namespace Chiral.LocalLift
open CapHomology Pinch Relative Orient DoubleCyl
section
variable {L A : Type} [TopologicalSpace L] [TopologicalSpace A] (g : C(L,A))
  (z : Cn L 3) (hz : bd z = 0) (t : Cn A 4) (ht : bd t = send g z)
def residual (z : Cn L 3) (w : Cn L 4) : Cn (L × I) 4 :=
  collar z + send (slice L 1) w - send (slice L 0) w
lemma residual_cycle (w : Cn L 4) (hw : bd w = z) : bd (residual z w) = 0 := by
  have hz : bd z = 0 := by
    rw [← hw,bd,bd,assoc,d_comp_d,comp_zero]
  rw [residual,bd_sub,bd_add,bd_collar z hz,bd_send,bd_send,hw]
  abel
lemma residual_sector (w : Cn L 4) :
    sector g z t =
      send (includeCap g) (t - send g w) -
      send (constMap A (vertex g)) (t - send g w) +
      send (radial g) (residual z w) -
      send (constMap (L × I) (vertex g)) (residual z w) := by
  have e (i : I) : (constMap (L × I) (vertex g)).comp (slice L i) =
      constMap L (vertex g) := rfl
  have d : (constMap A (vertex g)).comp g = constMap L (vertex g) := rfl
  simp only [sector,residual,send_sub,send_add,send_comp,radial_start,radial_end,e,d]
  abel
include ht in
lemma ev_zero (a : IsZero (H4 A)) (e : seamClass z hz = 0) :
    ev (Cone g) (sector g z t) = 0 := by
  obtain ⟨w,hw⟩ := (bounds_iff _ hz).mpr e
  have hc : bd (t - send g w) = 0 := by rw [bd_sub,ht,bd_send,hw,sub_self]
  have h : ev A (t - send g w) = 0 := by
    have m := a.eq_of_src (𝟙 (H4 A)) 0
    exact congr_hom m _
  have hr := residual_cycle z w hw
  rw [residual_sector g z t w,map_sub,map_add,map_sub,ev_push _ _ hc,ev_push _ _ hc,
    ev_push _ _ hr,ev_push _ _ hr,h,map_zero,map_zero,radial_zero,push4_const]
  abel
end
section
variable {L A : Type} [TopologicalSpace L] [TopologicalSpace A] (g : C(L,A))
  (z : Cn L 3) (hz : bd z = 0) (t : Cn A 4) (ht : bd t = send g z)
  (z' : Cn L 3) (hz' : bd z' = 0) (t' : Cn A 4) (ht' : bd t' = send g z')
lemma seam_sub (h : bd (z-z') = 0) :
    seamClass (z-z') h = seamClass z hz - seamClass z' hz' := by
  rw [seam_eq,seam_eq,seam_eq,sub_comp]
lemma sector_sub : sector g (z-z') (t-t') = sector g z t - sector g z' t' := by
  have e : collar (z-z') = collar z - collar z' := sub_comp _ _ _
  simp only [sector,e,send_sub]
  abel
lemma sector_eq (a : IsZero (H4 A)) (e : seamClass z hz = seamClass z' hz') :
    closedSector g z hz t ht = closedSector g z' hz' t' ht' := by
  have h : bd (z-z') = 0 := by rw [bd_sub,hz,hz',sub_self]
  have k : bd (t-t') = send g (z-z') := by rw [bd_sub,ht,ht',send_sub]
  have v := ev_zero g (z-z') h (t-t') k a (by rw [seam_sub z hz z' hz' h,e,sub_self])
  rw [sector_sub,map_sub,ev_cycle _ (bd_sector g z hz t ht),ev_cycle _ (bd_sector g z' hz' t' ht'),
    sub_eq_zero] at v
  exact v
lemma seam_scale (r : ℚ) (h : bd (r • z) = 0) :
    seamClass (r • z) h = r • seamClass z hz := by
  rw [seam_eq,seam_eq,smul_comp]
lemma sector_scale (r : ℚ) (h : bd (r • z) = 0)
    (k : bd (r • t) = send g (r • z)) :
    closedSector g (r • z) h (r • t) k = r • closedSector g z hz t ht := by
  have e : sector g (r • z) (r • t) = r • sector g z t := by
    simp only [sector,collar,send,smul_comp,smul_add,smul_sub]
  unfold closedSector
  erw [← class4_smul]
  congr 1
lemma sector_eq_smul (a : IsZero (H4 A)) (r : ℚ)
    (e : seamClass z hz = r • seamClass z' hz') :
    closedSector g z hz t ht = r • closedSector g z' hz' t' ht' := by
  have h : bd (r • z') = 0 := by simp only [bd,smul_comp]; rw [show z' ≫ _ = 0 from hz',smul_zero]
  have k : bd (r • t') = send g (r • z') := by
    unfold bd send
    rw [smul_comp,smul_comp]
    exact congrArg (r • ·) ht'
  rw [← sector_scale g z' hz' t' ht' r h k]
  exact sector_eq g z hz t ht _ h _ k a ((seam_scale z' hz' r h).symm ▸ e)
end
end Chiral.LocalLift
namespace Chiral.Pinch.Hopf
open FreePlug FreePlug.Surfaces LensTower Proj
open CapHomology
open Relative Orient Detect
def leg (i : Fin 3) : C(S3,Seams) :=
  ⟨fun x => (i,x),continuous_const.prodMk continuous_id⟩
def axis : C(ℂ,A2.P) :=
  ⟨fun z => ⟨!₂[2,z],fun h =>
    (by norm_num : (2 : ℂ) ≠ 0) (congrArg (fun v : LensTower.V => v 0) h)⟩,by
    apply subtype_mk
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop⟩
lemma leg_zero (x : H3 S3) (j : Fin 3) (ne : j ≠ 2) :
    pushAt 3 bound (pushAt 3 (leg j) x) = 0 := by
  have fact : ∃ (u : C(S3,ℂ)) (v : C(ℂ,A2.P)), bound.comp (leg j) =
      Detect.back.comp (v.comp u) := by
    fin_cases j
    · refine ⟨Detect.coord,axis,map_ext fun t => ?_⟩
      exact congrArg Detect.back (show facePair 0 t = axis (Detect.coord t)
        from Subtype.ext (A2.veq rfl rfl))
    · refine ⟨⟨fun y => y.val 1,by fun_prop⟩,Detect.line 2 (by norm_num),
        map_ext fun t => ?_⟩
      exact congrArg Detect.back (show facePair 1 t = Detect.line 2 (by norm_num) (t.val 1)
        from Subtype.ext (A2.veq rfl rfl))
    · exact (ne rfl).elim
  obtain ⟨u,v,h⟩ := fact
  rw [pushAt_comp,h,← pushAt_comp,← pushAt_comp]
  have e : pushAt 3 u x = 0 := by
    have h : homologyMap (inc u) 3 = 0 := (contractibleHomol Q ℂ 3 (by decide)).eq_of_tgt _ _
    rw [pushAt,h]
    rfl
  rw [e,map_zero,map_zero]
lemma sum_degree (x : H3 S3) :
    pushAt 3 bound (∑ i, pushAt 3 (leg i) x) = x := by
  rw [map_sum,Finset.sum_eq_single 2]
  · rw [pushAt_comp,show bound.comp (leg 2) = idMap S3 from
      map_ext bound_two]
    have e : ofHom (idMap S3) = 𝟙 _ := rfl
    unfold pushAt Chiral.Relative.inc
    rw [e,singular.map_id,homologyMap_id]
    rfl
  · exact fun j _ ne => leg_zero x j ne
  · simp
lemma line_high (n : ℕ) (hn : n ≠ 0) :
    IsZero (homologyOf ↥Proj.line (n+2)) := by
  have a (b : Bool) : IsZero (homologyOf ↥(Proj.left b) (n+2)) :=
    (contractibleHomol Q ℂ (n+2) (by omega)).of_iso
      (homologyIso (affine b).symm.toHomotopyEquiv _)
  let e := Proj.overlap.symm.toHomotopyEquiv.trans
    (A2.punctureC.toHomotopyEquiv.trans (A2.sphereP _))
  exact A2.zero_open_cover _ _ (left_open false) (left_open true) windows (n+1)
    (a false) (a true) ((circle_high n hn).of_iso (homologyIso e (n+1)))
lemma line_three : IsZero (H3 ↥Proj.line) := line_high 1 one_ne_zero
lemma line_four : IsZero (H4 ↥Proj.line) := line_high 2 (by decide)
lemma hopf_chain (z : Cn S3 3) (hz : bd z = 0) :
    ∃ t : Cn ↥Proj.line 4, bd t = send hopf z := by
  have he : bd (send hopf z) = 0 := by rw [bd_send,hz]; simp [send]
  exact (bounds_iff _ he).mpr (line_three.eq_of_tgt _ _)
end Chiral.Pinch.Hopf
namespace Chiral.LocalLift
open CapHomology Pinch Relative Orient DoubleCyl
open LensTower Pinch.Hopf
variable (z : Cn S3 3) (hz : bd z = 0) (t : Cn ↥Proj.line 4) (ht : bd t = send hopf z)
  (z' : Cn S3 3) (hz' : bd z' = 0) (t' : Cn ↥Proj.line 4) (ht' : bd t' = send hopf z')
lemma hopf_nsmul (n : ℕ) (e : seamClass z hz = n • seamClass z' hz') :
    closedSector hopf z hz t ht = n • closedSector hopf z' hz' t' ht' := by
  rw [← Nat.cast_smul_eq_nsmul ℚ] at e ⊢
  exact sector_eq_smul hopf z hz t ht z' hz' t' ht' line_four n e
end Chiral.LocalLift
namespace Chiral.Pinch.Hopf
open FreePlug FreePlug.Surfaces LensTower Proj
open CapHomology
open Relative Orient Detect LocalLift LocalForm
lemma attach_square : hopf.comp bound = retract.comp (seams face) :=
  map_ext fun x => (square x).symm
variable (z : Cn Seams 3) (hz : bd z = 0) (t : Cn Plane 4) (ht : bd t = send (seams face) z)
lemma collapse_sector :
    push4 collapse (closedSector (seams face) z hz t ht) =
      closedSector hopf (send bound z) (pushed_closed bound z hz)
        (send retract t) (Van.change_boundary attach_square z t ht) :=
  Van.natural attach_square z hz t ht
variable (w : Cn S3 3) (hw : bd w = 0) (s : Cn ↥Proj.line 4) (hs : bd s = send hopf w)
  (e : ∀ u : Q, (seamClass z hz).hom u = ∑ i, pushAt 3 (leg i) ((seamClass w hw).hom u))
end Chiral.Pinch.Hopf
namespace FreePlug.A2
open CapHomology
open Chiral Chiral.Calibration Chiral.Pinch DoubleCyl LensTower
def turn (h : H) : C(X,X) :=
  ⟨fun x => ⟨(x.val.1,root h * z x),x.prop.1,by
    change u x * v x = (root h * z x)^3 - 1
    rw [mul_pow,root_cube,one_mul]
    exact x.prop.2⟩,by unfold z; fun_prop⟩
lemma moves_panel (h r : H) (x : X) (hx : x ∈ panel r) :
    turn h x ∈ panel (h*r) := by
  rw [mem_panel] at hx ⊢
  exact hx.imp id (fun e => congrArg (root h * ·) e)
lemma cube (h : H) : h ^ 3 = 1 := by
  apply root_inj
  rw [pow_succ,sq,root_mul,root_mul,root_one,← sq,← pow_succ,root_cube]
lemma one_ne_sq {h : H} (ne : h ≠ 1) : 1 ≠ h^2 := by
  intro e
  apply ne
  have k := cube h
  rw [pow_succ,← e,one_mul] at k
  exact k
lemma all_roots {h : H} (ne : h ≠ 1) (r : H) : r = 1 ∨ r = h ∨ r = h^2 := by
  have van {k : H} (hk : k ≠ 1) : root k ^ 2 + root k + 1 = 0 := by
    have e := Q_factor 1 (root k)
    simp only [Q,root_one,one_mul,one_pow,root_cube,sub_self] at e
    exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr
      (by rw [← root_one]; exact root_inj.ne hk))
  by_cases e : r = 1
  · exact .inl e
  have k : (root r - root h) * (root r - root h ^ 2) = 0 := by
    linear_combination van e - root r * van ne + root_cube h
  right
  rcases mul_eq_zero.mp k with k|k
  · exact .inl (root_inj (sub_eq_zero.mp k))
  · apply Or.inr
    apply root_inj
    rw [sq,root_mul,← sq]
    exact sub_eq_zero.mp k
def firstPair (h : H) := panel 1 ∪ panel h
def nextPair (h : H) := panel h ∪ panel (h^2)
lemma meet {h : H} (ne : h ≠ 1) : firstPair h ∩ nextPair h = panel h := by
  ext x
  constructor
  · rintro ⟨a|a,b|b⟩
    · exact b
    · have e : x ∈ panel 1 ∩ panel (h^2) := ⟨a,b⟩
      rw [intersection (one_ne_sq ne)] at e
      exact (mem_panel h x).mpr (.inl e)
    · exact a
    · exact a
  · exact fun a => ⟨.inr a,.inl a⟩
lemma covers {h : H} (ne : h ≠ 1) : firstPair h ∪ nextPair h = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  have step (r : H) (e : x ∈ panel r) : x ∈ firstPair h ∪ nextPair h := by
    rcases all_roots ne r with rfl|rfl|rfl
    · exact .inl (.inl e)
    · exact .inl (.inr e)
    · exact .inr (.inr e)
  have e : x ∈ (panel (label 0) ∪ panel (label 1)) ∪ panel (label 2) := by
    rw [panels_cover]
    exact Set.mem_univ _
  rcases e with (e|e)|e <;> exact step _ e
def nextTurn (h : H) : C(↥(firstPair h),↥(nextPair h)) :=
  ⟨fun x => ⟨turn h x.val, x.prop.imp
    (fun e => by simpa only [mul_one] using moves_panel h 1 x.val e)
    (fun e => by simpa only [sq] using moves_panel h h x.val e)⟩,
      ((turn h).continuous.comp continuous_subtypeVal).subtype_mk _⟩
lemma independent_charts {h : H} (ne : h ≠ 1) :
    Injective (CapCover.raw (firstPair h) (nextPair h)) := by
  apply raw_inj
  · exact OpenCover.mono_all _ _ 2 ((panel_open _).union (panel_open _))
      ((panel_open _).union (panel_open _)) (covers ne)
  · rw [meet ne]
    exact (panelVanishing h).h₂
lemma turn_moves {h : H} (ne : h ≠ 1) :
    ∃ x : H2 X, pushAt 2 (turn h) x ≠ x := by
  have nn : Nontrivial (H2 ↥(firstPair h)) := Module.nontrivial_of_finrank_pos
    (show 0 < finrank ℚ (H2 ↥(firstPair h)) by rw [firstPair,two_charts ne.symm]; decide)
  obtain ⟨x,hx⟩ := exists_ne (0 : H2 ↥(firstPair h))
  let i := inclusion (firstPair h)
  let j := inclusion (nextPair h)
  refine ⟨pushAt 2 i x,fun e => hx ?_⟩
  have eq : pushAt 2 j (pushAt 2 (nextTurn h) x) = pushAt 2 i x := by
    rw [pushAt_comp]
    rw [pushAt_comp] at e
    exact e
  have he : CapCover.raw (firstPair h) (nextPair h) (x,0) =
      CapCover.raw (firstPair h) (nextPair h) (0,pushAt 2 (nextTurn h) x) := by
    change pushAt 2 i x + pushAt 2 j 0 = pushAt 2 i 0 + pushAt 2 j (pushAt 2 (nextTurn h) x)
    rw [map_zero,map_zero,add_zero,zero_add,eq]
  exact (Prod.mk.inj (independent_charts ne he)).1
lemma commute (h : H) : cptify.comp (turn h) = (sheet h).comp cptify := by
  apply map_ext
  intro x
  apply Subtype.ext
  refine Prod.ext rfl (Prod.ext rfl ?_)
  let k := cbrt (1 - (affineWeight x).val)
  change root h * z x * k = root h * (z x * k)
  ring
lemma orbit {h : H} (ne : h ≠ 1) (x : H2 X) :
    x + pushAt 2 (turn h) x + pushAt 2 (turn h) (pushAt 2 (turn h) x) = 0 := by
  have := affineBound.finite
  have period (y : H2 X) : pushAt 2 (turn h) (pushAt 2 (turn h) (pushAt 2 (turn h) y)) = y := by
    rw [pushAt_comp,pushAt_comp]
    have eq : ((turn h).comp (turn h)).comp (turn h) = idMap X := by
      apply map_ext
      intro u
      refine Subtype.ext (Prod.ext rfl ?_)
      change root h * (root h * (root h * z u)) = z u
      rw [← mul_assoc,← mul_assoc,← sq,← pow_succ,root_cube,one_mul]
    rw [eq]
    unfold pushAt Chiral.Relative.inc
    rw [show ofHom (idMap X) = 𝟙 _ from rfl,singular.map_id,homologyMap_id]
    rfl
  exact (ShellRep.cyclotomic (pushAt 2 (turn h)) affineBound.rank period (turn_moves ne)).2 x
lemma lift_commutes (h : H) (x : H2 X) :
    shellIso (pushAt 2 cptify (pushAt 2 (turn h) x)) =
      pushAt 2 (spinCone h) (shellIso (pushAt 2 cptify x)) := by
  have e (z : H2 Shell) : shellIso z = pushAt 2 sheetIn z :=
    pushAt_comp (includeCap (seams inner)) (includeCap shellOuter) z
  rw [e,e,pushAt_comp (turn h) cptify,commute,← pushAt_comp cptify (sheet h),
    pushAt_comp (sheet h) sheetIn,pushAt_comp sheetIn (spinCone h),
    show sheetIn.comp (sheet h) = (spinCone h).comp sheetIn from
      map_ext fun x => (spin_sheet h x).symm]
end FreePlug.A2
namespace Chiral.ShellRep
open CapHomology hiding Deck
open Pinch FreePlug LensTower Relative DoubleCyl LocalForm Calibration
lemma generator : ∃ h : H, h ≠ 1 := by
  by_contra! e
  exact label.injective.ne (by decide : (0:Fin 3) ≠ 1) ((e _).trans (e _).symm)
lemma orbit_zero {h : H} (ne : h ≠ 1) (a : Dual ShellCone) :
    a + spinDual h a + spinDual h (spinDual h a) = 0 := by
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := shellIso.surjective x
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective _).mp (A2.ontoShell 2) y
  let b := a.comp (shellIso.toLinearMap.comp (pushAt 2 A2.cptify))
  change b z + a (pushAt 2 (spinCone h) (shellIso (pushAt 2 A2.cptify z))) +
    a (pushAt 2 (spinCone h) (pushAt 2 (spinCone h) (shellIso (pushAt 2 A2.cptify z)))) = 0
  rw [← A2.lift_commutes,← A2.lift_commutes]
  simpa only [map_add,map_zero,b,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap] using congrArg b (A2.orbit ne z)
lemma inner_four : IsZero (H4 (Cone (seams inner))) := by
  obtain ⟨d,hd,e⟩ := boundary_mono (seams inner) A2.shell_four
  have : Mono (homologyMap (singular.map (ofHom (seams inner))) 3) := Detect.inner_mono
  exact IsZero.of_mono_eq_zero d (zero_of_comp_mono _ e)
lemma coneFour : AtMost (H4 ShellCone) 1 := by
  obtain ⟨d,hd,_⟩ := boundary_mono shellOuter inner_four
  have := Orient.lens_three.finite
  have hin := (ModuleCat.mono_iff_injective d).mp hd
  exact ⟨Module.Finite.of_injective d.hom hin,
    (LinearMap.finrank_le_finrank_of_injective hin).trans Orient.lens_three.rank⟩
lemma fixed (h : H) (x : H4 ShellCone) : push4 (spinCone h) x = x := by
  by_contra ne
  have hc (y : H4 ShellCone) :
      push4 (spinCone h) (push4 (spinCone h) (push4 (spinCone h) y)) = y := by
    rw [push4_comp,push4_comp]
    have e : ((spinCone h).comp (spinCone h)).comp (spinCone h) = idMap ShellCone :=
      map_ext (spinCone_cube h)
    rw [e]
    have eq : ofHom (idMap ShellCone) = 𝟙 _ := rfl
    unfold push4 inc
    rw [eq,singular.map_id,homologyMap_id]
    rfl
  have := coneFour.finite
  have k := (cyclotomic (push4 (spinCone h)) (coneFour.rank.trans (by decide)) hc ⟨x,ne⟩).1
  exact absurd (k ▸ coneFour.rank : 2 ≤ 1) (by decide)
end Chiral.ShellRep
namespace Chiral.Orient
section
open SphereBand Relative CapHomology ChiralBand Set
lemma local_chart (x : Space) : ∃ e : Space ≃ₜ Space, e OnePoint.infty = x := by
  let f : E3 → Space := fun y => ((SmoothData.puncture x).symm y).val
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp (SmoothData.puncture x).symm.isEmbedding
  have he : range f = {x}ᶜ := by
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      exact ((SmoothData.puncture x).symm z).property
    · intro hy
      exact ⟨SmoothData.puncture x ⟨y,hy⟩,congrArg Subtype.val ((SmoothData.puncture x).symm_apply_apply _)⟩
  exact ⟨OnePoint.equivOfIsEmbeddingOfRangeEq x f hf he,rfl⟩
lemma local_detector {X : Type} [TopologicalSpace X] (u : Space ≃ₜ X)
    {O : Set X} (h : IsOpen O) (ne : O.Nonempty) :
    ∃ c : C(X,Space), Mono (homologyMap (inc c) 3) ∧ ∀ x ∉ O, c x = (↑(0:E3) : Space) := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨a,ha⟩ := local_chart (u.symm x)
  let e := a.trans u
  have he : e OnePoint.infty = x := by simp [e,ha]
  let K := e ⁻¹' Oᶜ
  have hk := (h.isClosed_compl.preimage e.continuous).isCompact
  have hK : K ⊆ range ((↑) : E3 → Space) := by
    intro y hy
    induction y using OnePoint.rec with
    | coe y => exact ⟨y,rfl⟩
    | infty => exact ((show e OnePoint.infty ∉ O from hy) (he.symm ▸ hx)).elim
  have hc := (OnePoint.isOpenEmbedding_coe.isEmbedding.isCompact_preimage_iff hK).mpr hk
  obtain ⟨c,hm,hc⟩ := shrink hc
  rw [image_preimage_eq_of_subset hK] at hc
  let f : C(X,Space) := ⟨e.symm,e.symm.continuous⟩
  refine ⟨c.comp f,?_,?_⟩
  · rw [maps_homotopic (hm.comp (Homotopic.refl f))]
    have : IsIso (homologyMap (inc f) 3) := (homologyIso e.symm.toHomotopyEquiv 3).isIso_hom
    exact inferInstanceAs (Mono (homologyMap (inc f) 3))
  · intro y hy
    apply hc
    change e (e.symm y) ∉ O
    rwa [e.apply_symm_apply]
section
def north : Set Space := ((↑) : E3 → Space) '' {x | 0 < x 2}
lemma north_open : IsOpen north :=
  OnePoint.isOpen_image_coe.mpr (isOpen_lt continuous_const (by fun_prop))
lemma north_nonempty : north.Nonempty :=
  ⟨↑(!₂[0,0,1] : E3),_,show 0 < (!₂[0,0,1] : E3) 2 by simp,rfl⟩
lemma north_away {x : Space} (h : x ∈ north) : reflection x ∉ north := by
  obtain ⟨y,hy,rfl⟩ := h
  rintro ⟨z,hz,e⟩
  have h' : z = flipZ y := OnePoint.coe_injective e
  subst z
  have h₁ : 0 < y 2 := hy
  have h₂ : 0 < flipZ y 2 := hz
  simp [flipZ] at h₂
  linarith
lemma mirror_twice (x : Space) : reflection (reflection x) = x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe x => exact congrArg ((↑) : E3 → Space) (flipZ_invol x)
lemma fixed_equator {x : Space} (h : x ∉ north) (k : reflection x ∉ north) :
    x = reflection x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe x =>
    have a : ¬0 < x 2 := fun hx => h ⟨x,hx,rfl⟩
    have b : ¬0 < flipZ x 2 := fun hx => k ⟨flipZ x,hx,rfl⟩
    simp [flipZ] at b
    have hz : x 2 = 0 := by linarith
    have e : x = flipZ x := by
      ext i
      fin_cases i <;> simp [flipZ,hz]
    exact congrArg ((↑) : E3 → Space) e
open scoped Classical in
def fold : C(Space,Space) where
  toFun x := if x ∈ north then x else reflection x
  continuous_toFun := by
    apply Continuous.if _ continuous_id reflection.continuous
    intro x hx
    change x ∈ frontier north at hx
    have n : x ∉ north := by simpa [north_open.interior_eq] using hx.2
    apply fixed_equator n
    intro hx'
    obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp hx.1 _ (north_open.preimage reflection.continuous) hx'
    exact north_away hy' hy
lemma fold_zero : homologyMap (inc fold) 3 = 0 := by
  classical
  obtain ⟨x,hx⟩ := north_nonempty
  have miss (y : Space) : fold y ≠ reflection x := by
    change (if y ∈ north then y else reflection y) ≠ reflection x
    split
    · intro e
      exact north_away hx (e ▸ ‹y ∈ north›)
    · intro e
      have he := congrArg reflection e
      rw [mirror_twice,mirror_twice] at he
      exact ‹y ∉ north› (he.symm ▸ hx)
  let g : C(Space,Cuts.puncture (reflection x)) :=
    ⟨fun y => ⟨fold y,miss y⟩,fold.continuous.subtype_mk _⟩
  have := (SmoothData.puncture (reflection x)).contractibleSpace
  have h : homologyMap (inc g) 3 = 0 :=
    (contractibleHomol Q (Cuts.puncture (reflection x)) 3 (by decide)).eq_of_tgt _ _
  change homologyMap (singular.map (ofHom g ≫ Cuts.into (reflection x))) 3 = _
  rw [singular.map_comp,homologyMap_comp]
  exact (congrArg (fun f => f ≫ homologyMap (singular.map (Cuts.into (reflection x))) 3) h).trans
    zero_comp
end
end
section
open SphereBand Relative LensTower LocalForm Cap Set
open CapHomology hiding Deck
open ChiralBand
lemma folded_sum (O : Set Space) (hO : closure O ⊆ north) (c : C(Space,Space))
    (hc : ∀ x ∉ O, c x = (↑(0:E3) : Space)) :
    homologyMap (inc c) 3 + homologyMap (inc (c.comp reflection)) 3 =
      homologyMap (inc (c.comp fold)) 3 +
        homologyMap (inc (constMap Space (↑(0:E3) : Space))) 3 := by
  classical
  let U := reflection ⁻¹' (closure O)ᶜ
  let T := (closure O)ᶜ
  have cov : U ∪ T = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    by_cases h : x ∈ closure O
    · exact Or.inl fun e => north_away (hO h) (hO e)
    · exact Or.inr h
  refine sum_push U T (isClosed_closure.isOpen_compl.preimage reflection.continuous)
    isClosed_closure.isOpen_compl cov _ _ _ _ ?_ ?_
  · intro x hx
    have a := hc (reflection x) (fun e => hx (subset_closure e))
    refine ⟨?_,a⟩
    change c x = c (if x ∈ north then x else reflection x)
    split
    · rfl
    · exact (hc x (fun e => ‹x ∉ north› (hO (subset_closure e)))).trans a.symm
  · intro x hx
    have a := hc x (fun e => hx (subset_closure e))
    refine ⟨a,?_⟩
    change c (reflection x) = c (if x ∈ north then x else reflection x)
    split
    · exact (hc _ (fun e => north_away ‹x ∈ north› (hO (subset_closure e)))).trans a.symm
    · rfl
lemma const_null {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (v : Y) :
    homologyMap (inc (constMap X v)) 3 = 0 :=
  constant_zero _ _ 3 (by decide)
lemma reflection_sign : homologyMap (inc reflection) 3 = -𝟙 (H3 Space) := by
  obtain ⟨x,hx⟩ := north_nonempty
  obtain ⟨O,hO,ho,ho'⟩ := normal_exists_closure_subset isClosed_singleton north_open
    (singleton_subset_iff.mpr hx)
  obtain ⟨c,hc,hv⟩ := local_detector (.refl Space) hO ⟨x,ho rfl⟩
  have h := folded_sum O ho' c hv
  rw [const_null,add_zero] at h
  rw [← inc_comp,← inc_comp,fold_zero,zero_comp,add_comm,add_eq_zero_iff_eq_neg] at h
  rw [← cancel_mono (homologyMap (inc c) 3),neg_comp,Category.id_comp]
  exact h
end
end Chiral.Orient
namespace Chiral.Branch
open SphereBand LensTower Relative Orient
open CapHomology hiding Deck
open Set
section
open LensBranch Metric
def mix (u : Circle) (x : LensTower.V) : LensTower.V :=
  pair ((left x + right x + (u : ℂ) * (left x - right x)) / 2)
    ((left x + right x - (u : ℂ) * (left x - right x)) / 2)
lemma mix_norm (u : Circle) (x : LensTower.V) : ‖mix u x‖ = ‖x‖ := by
  have n (y : LensTower.V) :
      ‖left y + right y‖^2 + ‖left y - right y‖^2 = 2 * ‖y‖^2 := by
    rw [parallelogram_law_with_norm ℂ]
    simp [norm_sq_eq,Fin.sum_univ_two,left,right]
  have h := n (mix u x)
  have a : left (mix u x) + right (mix u x) = left x + right x := by
    rw [mix,left_pair,right_pair]
    ring
  have b : left (mix u x) - right (mix u x) = (u : ℂ) * (left x - right x) := by
    rw [mix,left_pair,right_pair]
    ring
  rw [a,b,norm_mul,Circle.norm_coe,one_mul,n] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
abbrev Index := Bool × G
def move (i : Index) : C(S3,S3) :=
  ⟨fun x => i.2 • (if i.1 then exchange x else x), by
    rcases i with ⟨b,g⟩
    cases b
    · exact continuous_const_smul g
    · exact (continuous_const_smul g).comp cont_exchange⟩
lemma move_path (i : Index) : (idMap S3).Homotopic (move i) := by
  obtain ⟨b,g⟩ := i
  let u : Circle := ⟨(g.val : ℂ),mem_sphere_zero_iff_norm.mpr
    (Complex.norm_eq_one_of_mem_rootsOfUnity g.prop)⟩
  let p := somePath (1 : Circle) u
  let q := somePath (1 : Circle) (if b then -1 else 1)
  let m (z : I × S3) := (p z.1 : ℂ) • mix (q z.1) z.2.val
  have hm : Continuous m := by
    apply (continuous_subtypeVal.comp (p.continuous.comp continuous_fst)).smul
    unfold mix LensBranch.pair left right
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
    apply continuous_pi
    intro j
    fin_cases j <;> simp <;> fun_prop
  have hs (z : I × S3) : m z ∈ sphere (0 : LensTower.V) 1 := by
    unfold m
    rw [mem_sphere_zero_iff_norm,norm_smul,Circle.norm_coe,one_mul,mix_norm]
    exact mem_sphere_zero_iff_norm.mp z.2.property
  refine ⟨⟨⟨fun z => ⟨m z,hs z⟩,hm.subtype_mk _⟩,?_,?_⟩⟩
  · intro x
    apply Subtype.ext
    change (p 0 : ℂ) • mix (q 0) x.val = x.val
    simp only [p.source,q.source,Circle.coe_one,one_smul]
    apply coord_ext <;> simp [mix]
  · intro x
    apply Subtype.ext
    change (p 1 : ℂ) • mix (q 1) x.val = (g.val : ℂ) • (if b then exchange x else x).val
    rw [p.target,q.target]
    apply congrArg ((g.val : ℂ) • ·)
    cases b <;> apply coord_ext <;> simp [mix,exchange] <;> ring
end
section
open LensBranch TorusChart Metric
def quotient : C(S3,L9) := ⟨q9,covering9.toIsQuotientMap.continuous⟩
def upstairs := Orient.projection.comp quotient
lemma upstairs_quot : IsQuotientMap upstairs :=
  (quot_transport (chart exactAdjust)).comp covering9.toIsQuotientMap
lemma fiber (x y : S3) : upstairs x = upstairs y ↔ ∃ i, move i y = x := by
  change (chart exactAdjust).symm (sphereHomeo (branchMap (q9 x))) =
    (chart exactAdjust).symm (sphereHomeo (branchMap (q9 y))) ↔ _
  rw [(chart exactAdjust).symm.injective.eq_iff,sphereHomeo.injective.eq_iff,branchMap_q9 y]
  change q9 x ∈ branchMap ⁻¹' {onSphere y} ↔ _
  rw [branch_fiber]
  change q9 x = q9 y ∨ q9 x = q9 (exchange y) ↔ _
  constructor
  · rintro (e|e)
    · obtain ⟨g,hg⟩ := covering9.apply_eq_iff_mem_orbit.mp e
      exact ⟨(false,g),hg⟩
    · obtain ⟨g,hg⟩ := covering9.apply_eq_iff_mem_orbit.mp e
      exact ⟨(true,g),hg⟩
  · rintro ⟨⟨b,g⟩,rfl⟩
    cases b
    · exact Or.inl (show q9 (g • y) = q9 y from covering9.map_smul g)
    · exact Or.inr (show q9 (g • exchange y) = q9 (exchange y) from covering9.map_smul g)
def pole : S3 := ⟨!₂[(1:ℂ),0],by
  rw [mem_sphere_zero_iff_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simp [norm_sq_eq,Fin.sum_univ_two]⟩
lemma no_double (g h : G) (x : S3) (a : g • x = pole) (b : h • exchange x = pole) :
    False := by
  have a' := congrArg (fun y : S3 => y.val 1) a
  change (g.val : ℂ) * x.val 1 = 0 at a'
  have h₁ := (mul_eq_zero.mp a').resolve_left g.val.ne_zero
  have b' := congrArg (fun y : S3 => y.val 0) b
  change (h.val : ℂ) * right x.val = 1 at b'
  simp [right,h₁] at b'
lemma ordinary (i j : Index) (x : S3) (a : move i x = pole) (b : move j x = pole) :
    i = j := by
  rcases i with ⟨u,g⟩
  rcases j with ⟨v,h⟩
  cases u <;> cases v
  · exact Prod.ext rfl (right_cancel g h x (a.trans b.symm))
  · exact (no_double g h x a b).elim
  · exact (no_double h g x b a).elim
  · exact Prod.ext rfl (right_cancel g h (exchange x) (a.trans b.symm))
end
section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
lemma join_two (U T : Set X) (hu : IsOpen U) (ht : IsOpen T) (cov : U ∪ T = univ)
    (v : Y) (f g : C(X,Y)) (hf : ∀ x ∈ T, f x = v) (hg : ∀ x ∈ U, g x = v) :
    ∃ h : C(X,Y), EqOn h f U ∧ EqOn h g T ∧
      homologyMap (inc h) 3 = homologyMap (inc f) 3 + homologyMap (inc g) 3 := by
  classical
  let h (x : X) := if x ∈ U then f x else g x
  have e : EqOn h f U := fun x hx => ite_eq_left hx
  have e' : EqOn h g T := by
    intro x hx
    unfold h
    split
    · exact (hf x hx).trans (hg x ‹x ∈ U›).symm
    · rfl
  have a := f.continuous.continuousOn.congr e
  have b := g.continuous.continuousOn.congr e'
  have c := a.union_of_isOpen b hu ht
  rw [cov,continuousOn_univ] at c
  let k : C(X,Y) := ⟨h,c⟩
  refine ⟨k,e,e',?_⟩
  have t := sum_push U T hu ht cov f g k (constMap X v)
    (fun x hx => ⟨(e hx).symm,hg x hx⟩) (fun x hx => ⟨hf x hx,(e' hx).symm⟩)
  rw [const_null,add_zero] at t
  exact t.symm
lemma assemble {J : Type} (K : J → Set X) (hc : ∀ i, IsClosed (K i))
    (hd : ∀ i j x, x ∈ K i → x ∈ K j → i = j) (v : Y) (f : J → C(X,Y))
    (hv : ∀ i x, x ∉ K i → f i x = v) (s : Finset J) :
    ∃ h : C(X,Y), (∀ i ∈ s, EqOn h (f i) (K i)) ∧
      (∀ x, (∀ i ∈ s, x ∉ K i) → h x = v) ∧
      homologyMap (inc h) 3 = ∑ i ∈ s, homologyMap (inc (f i)) 3 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨constMap X v,by simp,fun _ _ => rfl,by rw [const_null,Finset.sum_empty]⟩
  | @insert i s hi ih =>
    obtain ⟨g,he,hg,hs⟩ := ih
    let U := (⋃ j ∈ s, K j)ᶜ
    have hu := (s.finite_toSet.isClosed_biUnion (fun j _ => hc j)).isOpen_compl
    have hu' (x) : x ∈ U ↔ ∀ j ∈ s, x ∉ K j := by simp [U]
    have a (x) (hx : x ∈ K i) : x ∈ U :=
      (hu' x).mpr fun j hj h => hi ((hd j i x h hx) ▸ hj)
    have cov : U ∪ (K i)ᶜ = univ :=
      eq_univ_of_forall fun x => or_iff_not_imp_right.mpr fun h => a x (not_not.mp h)
    obtain ⟨k,ku,kt,ke⟩ := join_two U _ hu (hc i).isOpen_compl cov v (f i) g (hv i)
      (fun x hx => hg x ((hu' x).mp hx))
    refine ⟨k,?_,?_,by rw [ke,hs,Finset.sum_insert hi]⟩
    · intro j hj x hx
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact ku (a x hx)
      · exact (kt (fun h => hi ((hd j i x hx h) ▸ hj))).trans (he j hj hx)
    · intro x hx
      have ht := hx i (Finset.mem_insert_self _ _)
      exact (kt ht).trans (hg _ fun j hj => hx j (Finset.mem_insert_of_mem hj))
end
section
variable {J X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  (m : J → C(X,X))
lemma separated_zone [Finite J] [CompactSpace X] [T2Space X]
    (z : X) (hz : ∀ i j x, m i x = z → m j x = z → i = j) :
    ∃ O : Set X, IsOpen O ∧ z ∈ O ∧
      ∀ i j x, m i x ∈ closure O → m j x ∈ closure O → i = j := by
  let B := {d : J × J // d.1 ≠ d.2}
  let f (d : B) (x : X) := (m d.val.1 x,m d.val.2 x)
  let S := ⋃ d : B, range (f d)
  have cl : IsClosed S :=
    isClosed_iUnion_of_finite fun d => (isCompact_range
      ((m d.val.1).continuous.prodMk (m d.val.2).continuous)).isClosed
  have safe : (z,z) ∈ Sᶜ := by
    intro h
    obtain ⟨d,x,e⟩ := mem_iUnion.mp h
    exact d.property (hz _ _ x (congrArg Prod.fst e) (congrArg Prod.snd e))
  obtain ⟨U,T,hu,ht,uz,tz,h⟩ := isOpen_prod_iff.mp cl.isOpen_compl z z safe
  obtain ⟨O,hO,ho,ho'⟩ := normal_exists_closure_subset isClosed_singleton (hu.inter ht)
    (singleton_subset_iff.mpr ⟨uz,tz⟩)
  refine ⟨O,hO,ho rfl,fun i j x a b => ?_⟩
  by_contra e
  exact h (show (m i x,m j x) ∈ U ×ˢ T from ⟨(ho' a).1,(ho' b).2⟩)
    (mem_iUnion.mpr ⟨⟨(i,j),e⟩,x,rfl⟩)
variable (p : C(X,Y)) (c : C(X,Z)) (v : Z) (D : Set X)
  (fib : ∀ x y, p x = p y ↔ ∃ i, m i y = x)
  (hc : ∀ x, x ∉ D → c x = v)
include fib in
lemma constant_on_fibers (f : C(X,Z))
    (hf : ∀ i x, m i x ∈ D → f x = c (m i x))
    (ho : ∀ x, (∀ i, m i x ∉ D) → f x = v) : FactorsThrough f p := by
  have a (x y : X) (e : p x = p y) (h : f x ≠ v) : f x = f y := by
    obtain ⟨i,hi⟩ : ∃ i, m i x ∈ D := by
      by_contra! q
      exact h (ho x q)
    have hxy := ((fib (m i x) x).mpr ⟨i,rfl⟩).trans e
    obtain ⟨j,hj⟩ := (fib _ _).mp hxy
    rw [hf i x hi,hf j y (hj.symm ▸ hi),hj]
  intro x y e
  by_cases hx : f x = v
  · by_cases hy : f y = v
    · exact hx.trans hy.symm
    · exact (a y x e.symm hy).symm
  · exact a x y e hx
include fib hc in
lemma localized_degree [Fintype J] (hp : IsQuotientMap p) (cl : IsClosed D)
    (uniq : ∀ i j x, m i x ∈ D → m j x ∈ D → i = j)
    (paths : ∀ i, (idMap X).Homotopic (m i)) :
    ∃ q : C(Y,Z), homologyMap (inc p) 3 ≫ homologyMap (inc q) 3 =
      Fintype.card J • homologyMap (inc c) 3 := by
  let K (i) := m i ⁻¹' D
  obtain ⟨f,hf,ho,hs⟩ := assemble K (fun i => cl.preimage (m i).continuous)
    uniq v (fun i => c.comp (m i)) (fun i x hx => hc _ hx) Finset.univ
  have factor := constant_on_fibers m p c v D fib f
    (fun i _ hx => hf i (Finset.mem_univ i) hx) (fun x h => ho x (fun i _ => h i))
  let q := hp.lift f factor
  have eq : q.comp p = f := map_ext fun x =>
    RealHandle.lift_apply hp f factor x
  have e (i : J) : homologyMap (inc (c.comp (m i))) 3 = homologyMap (inc c) 3 :=
    (maps_homotopic ((Homotopic.refl c).comp (paths i))).symm
  refine ⟨q,?_⟩
  rw [inc_comp,eq,hs]
  simp only [e,Finset.sum_const,Finset.card_univ]
end
section
open TorusChart
lemma multiple_mono {A B : CapHomology.V} (t : A ⟶ B) (h : Mono t) (n : ℕ) (hn : n ≠ 0) :
    Mono (n • t) := by
  constructor
  intro Z f g he
  rw [Preadditive.comp_nsmul,Preadditive.comp_nsmul,← Nat.cast_smul_eq_nsmul ℚ,
    ← Nat.cast_smul_eq_nsmul ℚ] at he
  have z : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  exact (cancel_mono t).mp (smul_right_injective _ z he)
lemma upstairs_mono : Mono (homologyMap (inc upstairs) 3) := by
  let := Fintype.ofFinite Index
  obtain ⟨O,hO,ho,uniq⟩ := separated_zone move pole ordinary
  obtain ⟨c,hm,hc⟩ := local_detector (chart exactAdjust) hO ⟨pole,ho⟩
  obtain ⟨q,hq⟩ := localized_degree move upstairs c _ (closure O) fiber
    (fun x hx => hc x (fun h => hx (subset_closure h)))
    upstairs_quot isClosed_closure uniq move_path
  have : Mono (homologyMap (inc upstairs) 3 ≫ homologyMap (inc q) 3) := by
    rw [hq]
    exact multiple_mono _ hm _ Fintype.card_ne_zero
  exact mono_of_mono _ (homologyMap (inc q) 3)
lemma projection_mono : Mono (homologyMap (inc Orient.projection) 3) := by
  let p := homologyMap (inc quotient) 3
  let q := homologyMap (inc Orient.projection) 3
  have hm : Mono (p ≫ q) := by
    unfold p q
    rw [inc_comp]
    exact upstairs_mono
  have : Epi p := FreePlug.transfer_epi covering9 3
  have : Mono p := mono_of_mono p q
  have := isIso_of_mono_of_epi p
  have e := (IsIso.inv_hom_id_assoc p q).symm
  change Mono q
  rw [e]
  infer_instance
end
end Chiral.Branch
namespace Chiral.ShellRep
open Pinch Relative FreePlug LensTower LocalForm Calibration Cap Orient LocalLift
abbrev Triple := Calibration.V 3
def directions (h : H) (a : Dual ShellCone) (p : Dual PlaneCone) :
    Triple →ₗ[ℚ] Dual (Cone rim) :=
  (pull toShell).comp ((LinearMap.proj 0).smulRight a + (LinearMap.proj 1).smulRight (spinDual h a)) +
    (pull toPlane).comp ((LinearMap.proj 2).smulRight p)
lemma squares (h : H) (ne : h ≠ 1) (v : H4 (Cone rim)) (a : Dual ShellCone) (p : Dual PlaneCone)
    (ha : sqr (push4 toShell v) a = 2) (hp : sqr (push4 toPlane v) p = 3) (x : Triple) :
    sqr v (directions h a p x) = x 0 ^ 2 + x 1 ^ 2 + (x 0 - x 1) ^ 2 + 3 * x 2 ^ 2 := by
  let c := push4 toShell v
  have inv (b : Dual ShellCone) : sqr c (spinDual h b) = sqr c b :=
    (pull_sqr (spinCone h) c b).trans (by rw [fixed])
  have k : sqr c (a + spinDual h a) = sqr c a := by
    rw [eq_neg_of_add_eq_zero_left (orbit_zero ne a),← neg_one_smul ℚ,smul_sqr,inv,inv]
    ring
  change sqr v (pull toShell (x 0 • a + x 1 • spinDual h a) + pull toPlane (x 2 • p)) = _
  rw [separate,expand_two,smul_sqr,k,inv,hp,ha]
  ring
def LocalWitness : Prop :=
  ∃ (z : Cn L3 3) (hz : bd z = 0) (t : Cn Upper 4) (ht : bd t = send rim z)
    (a : Dual ShellCone) (p : Dual PlaneCone),
    sqr (push4 toShell (closedSector rim z hz t ht)) a = 2 ∧
    sqr (push4 toPlane (closedSector rim z hz t ht)) p = 3
lemma positive (w : LocalWitness) :
    ∃ (z : Cn L9 3) (hz : bd z = 0) (t : Cn Lower 4) (ht : bd t = send lowRim z)
      (f : Triple →ₗ[ℚ] Dual (Cone lowRim)), ∀ x, x ≠ 0 →
        0 < sqr (closedSector lowRim z hz t ht) (f x) := by
  obtain ⟨z,hz,t,ht,a,p,ha,hp⟩ := w
  obtain ⟨h,ne⟩ := generator
  refine ⟨send lens z,pushed_closed lens z hz,send FreePlug.π t,Van.change_boundary rim_comm z t ht,
    coneDescend.comp (directions h a p),fun x hx => ?_⟩
  rw [← Van.natural rim_comm z hz t ht,LinearMap.comp_apply]
  change 0 < sqr (push4 coneProjection _) (coneDescend _)
  rw [← pull_sqr,pull_coneDescend,squares h ne _ _ _ ha hp]
  by_contra! hn
  apply hx
  funext i
  fin_cases i <;> simp only [Pi.zero_apply,Fin.zero_eta,Fin.reduceFinMk] <;>
    nlinarith [sq_nonneg (x 0 - x 1),sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2)]
lemma oriented (R : SmoothData) (w : LocalWitness) :
    ∃ (u : H4 (Cap.Base R)) (F : Caps →ₗ[ℚ] Dual (Cap.Base R)),
      (∀ i, push4 (basePinch R i) u = push4 (basePinch R 0) u) ∧
      ∀ x, x ≠ 0 → 0 < sqr u (F x) := by
  obtain ⟨z,hz,t,ht,f,pos⟩ := positive w
  obtain ⟨u,e⟩ := glued (bottom R.surgery.trace) lowRim z hz t ht
    (opposite_of_degrees R Branch.projection_mono Orient.reflection_sign z hz)
  let g (i : Fin 2) := (pull (basePinch R i)).comp f
  refine ⟨u,(g 0).coprod (g 1),fun i => (e i).trans (e 0).symm,fun x hx => ?_⟩
  have good (i : Fin 2) (y : Triple) (hy : y ≠ 0) : 0 < sqr u (g i y) := by
    rw [show g i y = pull (basePinch R i) (f y) from rfl,pull_sqr]
    exact (e i).symm ▸ pos y hy
  rw [LinearMap.coprod_apply]
  by_cases a : x.1 = 0
  · rw [a,map_zero,zero_add]
    exact good 1 _ (fun b => hx (Prod.ext a b))
  by_cases b : x.2 = 0
  · rw [b,map_zero,add_zero]
    exact good 0 _ a
  have disj {i j : Fin 2} (hne : i ≠ j) :=
    separated (GlueCover.both (bottom R.surgery.trace)) lowRim hne
  rw [add_sqr u (g 0 x.1) (g 1 x.2) (disj (show (1:Fin 2) ≠ 0 by decide) u (f x.2) (f x.1))
    (disj (show (0:Fin 2) ≠ 1 by decide) u (f x.1) (f x.2))]
  exact add_pos (good 0 _ a) (good 1 _ b)
end Chiral.ShellRep
namespace Chiral.Join
open CapHomology
open FreePlug LensTower Pinch Relative Orient DoubleCyl LocalLift Detect
section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
def value (z : Cn X 3) (hz : bd z = 0) : H3 X := (seamClass z hz).hom 1
lemma rep (u : H3 X) : ∃ (z : Cn X 3) (hz : bd z = 0), value z hz = u := by
  obtain ⟨z,hz,e⟩ := classExt_surj 2 u
  refine ⟨z,hz,?_⟩
  exact (congr_hom (seam_eq (L := X) z hz) (1 : ℚ)).trans e
lemma by_one {e f : Q ⟶ H3 X} (h : e.hom 1 = f.hom 1) : e = f :=
  ModuleCat.hom_ext (LinearMap.ext_ring h)
lemma move (f : C(X,Y)) (z : Cn X 3) (hz : bd z = 0) (hf : bd (send f z) = 0) :
    value (send f z) hf = pushAt 3 f (value z hz) := by
  unfold value
  rw [seam_natural f z hz]
  rfl
lemma match_of (u v : Cn X 3) (hu : bd u = 0) (hv : bd v = 0)
    (e : value u hu = value v hv) : ∃ a : Cn X 4, bd a = u - v := by
  have h : bd (u-v) = 0 := by rw [bd_sub,hu,hv,sub_zero]
  rw [bounds_iff _ h,seam_sub u hu v hv,sub_eq_zero]
  exact by_one e
end
section
def diag (x : H3 S3) := ∑ i, pushAt 3 (Hopf.leg i) x
lemma through {Y : Type} [TopologicalSpace Y] (f : Fin 3 → C(S3,Y)) (x : H3 S3) :
    pushAt 3 (seams f) (diag x) = ∑ i, pushAt 3 (f i) x := by
  rw [diag,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [pushAt_comp]
  rfl
variable (z : Cn S3 3) (hz : bd z = 0) (s : Cn Seams 3) (hs : bd s = 0)
lemma left (e : value s hs = diag ((3:ℕ) • pushAt 3 Power.mirror (value z hz))) :
    ∃ a : Cn Shell 4, bd a = send outer (send Van.quotient3 z) - send (seams inner) s := by
  rw [send_comp]
  apply match_of _ _ (pushed_closed _ _ hz) (pushed_closed _ _ hs)
  rw [move _ _ hz,move _ _ hs,e,through,Power.actual]
lemma right (x : H3 S3) (e : value s hs = diag x) :
    ∃ b : Cn Plane 4, bd b = send (seams face) s := by
  rw [bounds_iff _ (pushed_closed _ _ hs)]
  apply by_one
  change value (send (seams face) s) _ = 0
  rw [move _ _ hs,e,through,Fin.sum_univ_three]
  exact FreePlug.Projective.sum_zero x
end
abbrev L := leftIn (seams inner) (seams face)
abbrev R := rightIn (seams inner) (seams face)
def span : C(Seams × I, Upper) := ⟨mid (seams inner) (seams face),mid_cont _ _⟩
def glue (s : Cn Seams 3) (a : Cn Shell 4) (b : Cn Plane 4) : Cn Upper 4 :=
  send L a + send R b + send span (collar s)
lemma glue_bounds (z : Cn L3 3) (s : Cn Seams 3) (hs : bd s = 0)
    (a : Cn Shell 4) (ha : bd a = send outer z - send (seams inner) s)
    (b : Cn Plane 4) (hb : bd b = send (seams face) s) :
    bd (glue s a b) = send rim z := by
  have h0 : span.comp (slice Seams 0) = L.comp (seams inner) :=
    map_ext fun _ => mid_zero _ _ _
  have h1 : span.comp (slice Seams 1) = R.comp (seams face) :=
    map_ext fun _ => mid_one _ _ _
  simp only [glue,bd_add,bd_send,ha,hb,bd_collar s hs,send_sub,send_comp,h0,h1,
    show L.comp outer = rim from rfl]
  abel
def lag : C(Seams × I,Seams × I) :=
  ⟨fun x => (x.1,delay x.2),continuous_fst.prodMk (delay.continuous.comp continuous_snd)⟩
lemma lag_closed (s : Cn Seams 3) (hs : bd s = 0) :
    bd (send lag (collar s) - collar s) = 0 := by
  have h0 : lag.comp (slice Seams 0) = slice Seams 0 := map_ext fun x =>
    Prod.ext rfl (by change delay 0 = 0; simp)
  have h1 : lag.comp (slice Seams 1) = slice Seams 1 := map_ext fun x =>
    Prod.ext rfl (by change delay 1 = 1; simp)
  rw [bd_sub,bd_send,bd_collar s hs,send_sub,send_comp,send_comp,h0,h1,sub_self]
lemma diff (z : Cn L3 3) (s : Cn Seams 3) (a : Cn Shell 4) (b : Cn Plane 4) :
    send toPlane (sector rim z (glue s a b)) - sector (seams face) s b =
      send (radial (seams face)) (send lag (collar s) - collar s) -
      send (constMap (Seams × I) (vertex (seams face))) (send lag (collar s) - collar s) := by
  let g := seams face
  have e : toPlane.comp (includeCap rim) = turnRight := rfl
  have l : turnRight.comp L = constMap Shell (vertex g) := rfl
  have r : turnRight.comp R = includeCap g := rfl
  have m : turnRight.comp span = (radial g).comp lag := by
    apply map_ext
    rintro ⟨x,t⟩
    change turnRight (mid _ _ (x,t)) = _
    unfold turnRight
    erw [desc_mid]
    rfl
  have p : toPlane.comp (radial rim) = constMap (L3 × I) (vertex g) := by
    apply map_ext
    rintro ⟨x,t⟩
    change toPlane (mid _ _ (x,delay t)) = _
    unfold toPlane
    erw [desc_mid]
    rfl
  have q {X : Type} [TopologicalSpace X] :
      toPlane.comp (constMap X (vertex rim)) = constMap X (vertex g) := rfl
  simp only [sector,send_add,send_sub,send_comp,e,p,q]
  simp only [glue,send_add,send_comp,l,r,m,g,ContinuousMap.const_comp]
  abel
lemma plane (z : Cn L3 3) (hz : bd z = 0) (s : Cn Seams 3) (hs : bd s = 0)
    (a : Cn Shell 4) (ha : bd a = send outer z - send (seams inner) s)
    (b : Cn Plane 4) (hb : bd b = send (seams face) s) :
    push4 toPlane (closedSector rim z hz (glue s a b) (glue_bounds z s hs a ha b hb)) =
      closedSector (seams face) s hs b hb := by
  unfold closedSector
  rw [← ev_cycle,← ev_cycle,← ev_push _ _ (bd_sector _ _ hz _ (glue_bounds z s hs a ha b hb)),
    ← sub_eq_zero,← map_sub,diff,map_sub,ev_push _ _ (lag_closed s hs),
    ev_push _ _ (lag_closed s hs),radial_zero,push4_const,sub_zero]
section
open Hopf LocalForm
lemma scale {X : Type} [TopologicalSpace X] (n : ℕ)
    (z w : Cn X 3) (hz : bd z = 0) (hw : bd w = 0)
    (e : value z hz = n • value w hw) :
    seamClass z hz = n • seamClass w hw := by
  rw [← Nat.cast_smul_eq_nsmul ℚ] at e ⊢
  exact by_one e
variable (z : Cn S3 3) (hz : bd z = 0) (w : Cn S3 3) (hw : bd w = 0)
  (t : Cn ↥Proj.line 4) (ht : bd t = send hopf w) (φ : Dual (Cone hopf))
lemma two (u : Cn Upper 4) (hu : bd u = send rim (send Van.quotient3 z))
    (e : pushAt 3 Power.mirror (value z hz) = value w hw) :
    sqr (push4 toShell (closedSector rim (send Van.quotient3 z)
      (pushed_closed _ _ hz) u hu)) (Van.shell φ) =
        2 * sqr (closedSector hopf w hw t ht) φ := by
  rw [Van.upper_compare z hz]
  have q : value (send Van.doubleMap z) (pushed_closed _ _ hz) = (2:ℕ) • value w hw := by
    rw [move _ _ hz,Power.double_degree,LinearMap.smul_apply,e]
  rw [hopf_nsmul _ _ _ _ w hw t ht 2 (scale 2 _ _ _ _ q)]
  simp [sqr,two_smul,two_mul]
lemma three (s : Cn Seams 3) (hs : bd s = 0) (b : Cn Plane 4)
    (hb : bd b = send (seams face) s) (e : value s hs = diag ((3:ℕ) • value w hw)) :
    sqr (closedSector (seams face) s hs b hb) (pull collapse φ) =
      3 * sqr (closedSector hopf w hw t ht) φ := by
  rw [pull_sqr,collapse_sector]
  have q : value (send bound s) (pushed_closed _ _ hs) = (3:ℕ) • value w hw := by
    rw [move _ _ hs,e,diag,sum_degree]
  rw [hopf_nsmul _ _ _ _ w hw t ht 3 (scale 3 _ _ _ _ q)]
  simp only [sqr,map_nsmul,LinearMap.smul_apply,nsmul_eq_mul,Nat.cast_ofNat]
end
end Chiral.Join
namespace Chiral.Axes
open CapHomology
open FreePlug FreePlug.A2 Pinch
lemma save {A B C D : CapHomology.V} {u : A ⟶ B} {v : B ⟶ C} {w : C ⟶ D}
    (uv : u ≫ v = 0) (vw : v ≫ w = 0) (e : (ShortComplex.mk v w vw).Exact)
    (b : AtMost B 2) (ne : u ≠ 0) : AtMost (ModuleCat.of ℚ (LinearMap.ker w.hom)) 1 := by
  have := b.finite
  have h : LinearMap.range v.hom = LinearMap.ker w.hom :=
    (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp e
  have hl : 0 < finrank ℚ (LinearMap.ker v.hom) := by
    apply Module.finrank_pos_iff.mpr
    by_contra! hs
    apply ne
    ext x
    let y : LinearMap.ker v.hom := ⟨u x,congr_hom uv x⟩
    exact congrArg Subtype.val (Subsingleton.elim y 0)
  rw [← h]
  have d := v.hom.finrank_range_add_finrank_ker
  have r := b.rank
  exact ⟨inferInstanceAs (Module.Finite ℚ (LinearMap.range v.hom)),by
    change finrank ℚ (LinearMap.range v.hom) ≤ 1
    omega⟩
lemma finalRank {C D : CapHomology.V} (w : C ⟶ D)
    (b : AtMost (ModuleCat.of ℚ (LinearMap.ker w.hom)) 1) (d : AtMost D 1) : AtMost C 2 := by
  let i := ModuleCat.ofHom (LinearMap.ker w.hom).subtype
  have hi : i ≫ w = 0 := by ext x; exact x.prop
  apply rankExact (S := ShortComplex.mk i w hi) _ b d
  exact (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr (Submodule.range_subtype _)
section
open Proj
abbrev O := ↥(Proj.left false ∩ Proj.left true)
abbrev P := ↥Proj.line
variable (X : Type) [TopologicalSpace X]
def win (b : Bool) : Set (X × P) := Prod.snd ⁻¹' Proj.left b
omit [TopologicalSpace X] in
lemma cover : win X false ∪ win X true = Set.univ := by
  rw [win,win,← Set.preimage_union,windows,Set.preimage_univ]
def charts (A : Set P) : ↥(Prod.snd ⁻¹' A : Set (X × P)) ≃ₜ X × ↥A where
  toFun x := (x.val.1,⟨x.val.2,x.prop⟩)
  invFun x := ⟨(x.1,x.2.val),x.2.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
def interX : ↥(win X false ∩ win X true) ≃ₜ X × O := charts X (Proj.left false ∩ Proj.left true)
def shrink (b : Bool) : ↥(win X b) ≃ₕ X :=
  ((charts X (Proj.left b)).trans ((Homeomorph.refl X).prodCongr (affine b).symm)).toHomotopyEquiv.trans
    (contractRight _ _)
lemma dimO : finrank ℚ (homologyOf O 1) = 1 := by
  rw [← pair_rank (left_open false) (left_open true) windows
    (left_vanishing false) (left_vanishing true)]
  exact line_rank
def mark : O := overlap ⟨1,one_ne_zero⟩
end
section
variable (X : Type) [TopologicalSpace X]
abbrev i := OpenCover.left (win X false) (win X true)
abbrev j := OpenCover.right (win X false) (win X true)
abbrev seq := glueSequence (singular.map (i X)) (singular.map (j X))
lemma exactX : (seq X).ShortExact := by
  exact glueExact _ _
lemma force {A B C D : Chain} (u : A ⟶ B) (f : B ⟶ C) (q : C ⟶ D) (v : D ⟶ A)
    (n : ℕ) (h : finrank ℚ (A.homology n) = 1) (k : u ≫ (f ≫ q) ≫ v = 𝟙 A) :
    homologyMap f n ≠ 0 := by
  have nt := Module.nontrivial_of_finrank_pos (lt_of_lt_of_eq zero_lt_one h.symm)
  intro e
  have w := congrArg (fun a => homologyMap a n) k
  rw [homologyMap_id,homologyMap_comp,homologyMap_comp,homologyMap_comp,e,
    zero_comp,zero_comp,comp_zero] at w
  obtain ⟨x,hx⟩ := exists_ne (0 : A.homology n)
  exact hx (congr_hom w.symm x)
lemma neX (n : ℕ) (h : finrank ℚ (homologyOf X n) = 1) :
    homologyMap (seq X).f n ≠ 0 := by
  let a : TopCat.of X ⟶ TopCat.of ↥(win X false ∩ win X true) :=
    ofHom ⟨fun x => ⟨(x,mark.val),mark.prop⟩,by fun_prop⟩
  let b := ofHom (shrink X false).toFun
  let q := (biprod.fst : chainOf ↥(win X false) ⊞
    chainOf ↥(win X true) ⟶ _)
  have t : (seq X).f ≫ q = singular.map (i X) := biprod.lift_fst _ _
  have d : a ≫ i X ≫ b = 𝟙 _ := rfl
  apply force (singular.map a) _ q (singular.map b) n h
  erw [t,← singular.map_comp,← singular.map_comp,d,singular.map_id]
lemma both (n : ℕ) (h : finrank ℚ (homologyOf X n) = 1) :
    AtMost ((seq X).X₂.homology n) 2 := by
  have hb : AtMost (homologyOf X n) 1 :=
    ⟨Module.finite_of_finrank_pos (lt_of_lt_of_eq zero_lt_one h.symm),h.le⟩
  have := preservesBinaryBiproducts_of_preservesBiproducts (homologyFunctor CapHomology.V (.down ℕ) n)
  let e := (homologyFunctor CapHomology.V (.down ℕ) n).mapBiprod
    (chainOf ↥(win X false)) (chainOf ↥(win X true))
  exact ((hb.transport (homologyIso (shrink X false) n)).sum
    (hb.transport (homologyIso (shrink X true) n))).transport e
end
lemma pathO : PathConnectedSpace O := by
  have p := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_compl_singleton_of_one_lt_rank (Module.one_lt_rank_of_one_lt_finrank
      (show 1 < finrank ℝ ℂ by simp)) 0)
  apply pathConnectedSpace_iff_univ.mpr
  simpa [Set.image_univ,Proj.overlap.surjective.range_eq] using
    (pathConnectedSpace_iff_univ.mp p).image Proj.overlap.continuous
lemma conn : finrank ℚ ((seq O).X₁.homology 0) = 1 := by
  have := pathO
  exact (homologyIso (interX O).toHomotopyEquiv 0).toLinearEquiv.finrank_eq.trans
    ((zeroIso (TopCat.of (O × O))).toLinearEquiv.finrank_eq.trans (Module.finrank_self ℚ))
lemma deltaZero : (exactX O).δ 1 0 rfl = 0 := by
  have := pathO
  have d : finrank ℚ (homologyOf O 0) = 1 :=
    (zeroIso (TopCat.of O)).toLinearEquiv.finrank_eq.trans (Module.finrank_self ℚ)
  let f := homologyMap (seq O).f 0
  let k := (exactX O).δ 1 0 rfl
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change k x = 0
  by_contra hx
  apply neX O 0 d
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  change f y = 0
  obtain ⟨t,rfl⟩ := exists_smul_eq_of_finrank_eq_one conn hx y
  have h : f (k x) = 0 := congr_hom ((exactX O).δ_comp 1 0 rfl) x
  rw [map_smul,h,smul_zero]
lemma kerX (X : Type) [TopologicalSpace X] (n : ℕ)
    (h : finrank ℚ (homologyOf X (n+1)) = 1) :
    AtMost (ModuleCat.of ℚ (LinearMap.ker ((exactX X).δ (n+1) n rfl).hom)) 1 := by
  let p := exactX X
  have w : homologyMap (seq X).f (n+1) ≫ homologyMap (seq X).g (n+1) = 0 := by
    rw [← homologyMap_comp,ShortComplex.zero,homologyMap_zero]
  exact save w (p.comp_δ (n+1) n rfl) (p.homology_exact₃ (n+1) n rfl)
    (both X _ h) (neX X _ h)
lemma collect (X : Type) [TopologicalSpace X] (m n : ℕ)
    (h : AtMost ((seq X).X₃.homology n) m) :
    AtMost (homologyOf (X × P) n) m := by
  have := OpenCover.quasi_cmp (win X false) (win X true) ((Proj.left_open false).preimage continuous_snd)
    ((Proj.left_open true).preimage continuous_snd) (cover X)
  exact h.transport (isoOfQuasiIsoAt (OpenCover.comparison (win X false) (win X true)) n).symm
lemma dimOP : AtMost (homologyOf (O × P) 1) 1 := by
  apply collect
  have h := kerX O 0 dimO
  erw [deltaZero,ModuleCat.hom_zero,LinearMap.ker_zero] at h
  exact h.transport (LinearEquiv.ofTop (⊤ : Submodule ℚ ((seq O).X₃.homology 1)) rfl).symm.toModuleIso
lemma dimPP : AtMost (H2 (P × P)) 2 := by
  apply collect
  apply finalRank _ (kerX P 1 Proj.line_rank)
  exact dimOP.transport (homologyIso ((interX P).trans (Homeomorph.prodComm P O)).toHomotopyEquiv 1)
end Chiral.Axes
namespace Chiral.Pinch.Hopf
open FreePlug FreePlug.Surfaces LensTower Proj
open DoubleCyl Metric
abbrev Ball4 := ↥(closedBall (0 : V) 1)
lemma polar_norm (x : S3) (t : I) : ‖t.val • x.val‖ = t.val := by
  rw [norm_smul,norm_of_nonneg t.prop.1,mem_sphere_zero_iff_norm.mp x.prop,mul_one]
def polar : C(S3 × I,Ball4) :=
  ⟨fun z => ⟨z.2.val • z.1.val, mem_closedBall_zero_iff.mpr
    ((polar_norm z.1 z.2).trans_le z.2.prop.2)⟩,by fun_prop⟩
lemma polar_onto : Surjective polar := by
  intro x
  by_cases e : x.val = 0
  · refine ⟨(Detect.back (axis 0),0),Subtype.ext ?_⟩
    exact (zero_smul ℝ _).trans e.symm
  refine ⟨(Detect.back ⟨x.val,e⟩,⟨‖x.val‖,norm_nonneg _,mem_closedBall_zero_iff.mp x.prop⟩),
    Subtype.ext ?_⟩
  exact smul_inv_smul₀ (norm_ne_zero_iff.mpr e) x.val
lemma polar_quot : IsQuotientMap polar :=
  IsQuotientMap.of_surjective_continuous polar_onto polar.continuous
def ray : C(S3 × I,Cone hopf) := ⟨mid (pt S3) hopf,mid_cont _ _⟩
lemma ray_factors : FactorsThrough ray polar := by
  rintro ⟨x,t⟩ ⟨y,s⟩ e
  have h := congrArg Subtype.val e
  have ht := Subtype.ext ((polar_norm x t).symm.trans
    ((congrArg norm h).trans (polar_norm y s)))
  subst s
  by_cases hz : t.val = 0
  · have ht : t = 0 := Subtype.ext hz
    subst t
    change mid (pt S3) hopf (x,0) = mid (pt S3) hopf (y,0)
    rw [mid_zero,mid_zero]
  have hx := Subtype.ext ((inv_smul_smul₀ hz x.val).symm.trans
    ((congrArg (fun v : V => t.val⁻¹ • v) h).trans (inv_smul_smul₀ hz y.val)))
  rw [hx]
def disk : C(Ball4,Cone hopf) := polar_quot.lift ray ray_factors
lemma disk_polar (x : S3) (t : I) : disk (polar (x,t)) = mid (pt S3) hopf (x,t) :=
  congr_fun (polar_quot.lift_comp ray ray_factors) (x,t)
lemma disk_edge (x : S3) :
    disk ⟨x.val,mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp x.prop).le⟩ =
      includeCap hopf (hopf x) := by
  have e : (⟨x.val,mem_closedBall_zero_iff.mpr
      (mem_sphere_zero_iff_norm.mp x.prop).le⟩ : Ball4) = polar (x,1) :=
    Subtype.ext (one_smul ℝ x.val).symm
  rw [e,disk_polar,mid_one]
  rfl
lemma hopf_onto : Surjective hopf := by
  intro x
  obtain ⟨v,hv⟩ := FreePlug.quotient.surjective x.val
  have h : (!₂[v.val 0,v.val 1] : V) ≠ 0 := by
    intro e
    have a : v.val 0 = 0 := congrArg (fun u : V => u 0) e
    have b : v.val 1 = 0 := congrArg (fun u : V => u 1) e
    have k := Proj.mass_pos v
    simp [Proj.mass,Proj.flat,Fin.sum_univ_three,a,b] at k
  refine ⟨Detect.back ⟨_,h⟩,?_⟩
  rw [hopf_back]
  have he : retract (q v) = x := by rw [hv]; exact retract_first x
  exact he
end Chiral.Pinch.Hopf
namespace Chiral.Pinch.Hopf.Binary
open FreePlug LensTower
section
open Metric
variable {u : V} {w : ℂ}
lemma near_ne (h : u ≠ 0 ∨ w ≠ 0) (le : ‖u‖ ≤ ‖w‖) : w ≠ 0 := by
  intro e
  have a := h.resolve_right (not_not.mpr e)
  exact (norm_pos_iff.mpr a).not_ge (le.trans_eq (e ▸ norm_zero))
lemma far_ne (h : u ≠ 0 ∨ w ≠ 0) (le : ‖w‖ ≤ ‖u‖) : u ≠ 0 := by
  intro e
  have b := h.resolve_left (not_not.mpr e)
  exact (norm_pos_iff.mpr b).not_ge (le.trans_eq (e ▸ norm_zero))
def affine (h : u ≠ 0 ∨ w ≠ 0) (le : ‖u‖ ≤ ‖w‖) : Ball4 :=
  ⟨w⁻¹ • u,mem_closedBall_zero_iff.mpr (by
    rw [norm_smul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr (near_ne h le)),mul_one]
    exact le)⟩
def infinity (u : V) (hu : u ≠ 0) : ↥Proj.line :=
  point (u 0) (u 1) (pair_ne ⟨u,hu⟩)
lemma infinity_smul (c : ℂ) (hu : u ≠ 0) (hc : c • u ≠ 0) :
    infinity (c • u) hc = infinity u hu := by
  apply point_eq_iff.mpr
  change (c * u 0) * u 1 = u 0 * (c * u 1)
  ring
lemma tie (h : u ≠ 0 ∨ w ≠ 0) (e : ‖u‖ = ‖w‖) :
    disk (affine h e.le) = includeCap hopf (infinity u (far_ne h e.ge)) := by
  have hc : ‖w⁻¹ • u‖ = 1 := by
    rw [norm_smul,norm_inv,e,inv_mul_cancel₀ (norm_ne_zero_iff.mpr (near_ne h e.le))]
  let x : S3 := ⟨w⁻¹ • u,mem_sphere_zero_iff_norm.mpr hc⟩
  exact (disk_edge x).trans
    (congrArg (includeCap hopf) (infinity_smul _ (far_ne h e.ge) (Detect.unitIn x).prop))
def coord (u : V) (w : ℂ) (h : u ≠ 0 ∨ w ≠ 0) : Cone hopf :=
  if le : ‖u‖ ≤ ‖w‖ then disk (affine h le)
  else includeCap hopf (infinity u (far_ne h (le_of_not_ge le)))
lemma coord_near (h : u ≠ 0 ∨ w ≠ 0) (le : ‖u‖ ≤ ‖w‖) :
    coord u w h = disk (affine h le) := dite_eq_left le
lemma coord_far (h : u ≠ 0 ∨ w ≠ 0) (le : ‖w‖ ≤ ‖u‖) :
    coord u w h = includeCap hopf (infinity u (far_ne h le)) := by
  by_cases g : ‖u‖ ≤ ‖w‖
  · exact (coord_near h g).trans (tie h (le_antisymm g le))
  exact dite_eq_right g
lemma coord_smul (c : ℂ) (h : u ≠ 0 ∨ w ≠ 0)
    (h' : c • u ≠ 0 ∨ c*w ≠ 0) : coord (c • u) (c*w) h' = coord u w h := by
  have hc : c ≠ 0 := by
    rintro rfl
    simp at h'
  rcases le_total ‖u‖ ‖w‖ with le | le
  · have ge : ‖c • u‖ ≤ ‖c*w‖ := by
      rw [norm_smul,norm_mul]
      exact mul_le_mul_of_nonneg_left le (norm_nonneg _)
    rw [coord_near h' ge,coord_near h le]
    congr 1
    apply Subtype.ext
    change (c*w)⁻¹ • (c • u) = w⁻¹ • u
    rw [mul_inv_rev,← smul_smul,inv_smul_smul₀ hc]
  have ge : ‖c*w‖ ≤ ‖c • u‖ := by
    rw [norm_smul,norm_mul]
    exact mul_le_mul_of_nonneg_left le (norm_nonneg _)
  rw [coord_far h' ge,coord_far h le,infinity_smul c (far_ne h le)]
variable {X : Type} [TopologicalSpace X] {a : X → V} {b : X → ℂ}
  (ha : Continuous a) (hb : Continuous b) (h : ∀ x, a x ≠ 0 ∨ b x ≠ 0)
include ha hb in
lemma cont_near :
    ContinuousOn (fun x => coord (a x) (b x) (h x)) {x | ‖a x‖ ≤ ‖b x‖} := by
  let S := {x | ‖a x‖ ≤ ‖b x‖}
  rw [continuousOn_iff_continuous_domRestrict]
  have e : S.domRestrict (fun x => coord (a x) (b x) (h x)) =
      fun x => disk (affine (h x.val) x.prop) :=
    funext fun x => coord_near _ x.prop
  rw [e]
  refine disk.continuous.comp (f := fun x : S => affine (h x.val) x.prop) ?_
  exact (((hb.comp continuous_subtypeVal).inv₀
    (fun x : S => near_ne (h x.val) x.prop)).smul
    (ha.comp continuous_subtypeVal)).subtype_mk _
include ha in
lemma cont_far :
    ContinuousOn (fun x => coord (a x) (b x) (h x)) {x | ‖b x‖ ≤ ‖a x‖} := by
  let S := {x | ‖b x‖ ≤ ‖a x‖}
  rw [continuousOn_iff_continuous_domRestrict]
  have e : S.domRestrict (fun x => coord (a x) (b x) (h x)) =
      fun x => includeCap hopf (infinity (a x.val) (far_ne (h x.val) x.prop)) :=
    funext fun x => coord_far _ x.prop
  rw [e]
  refine (includeCap hopf).continuous.comp (f := fun x : S =>
    infinity (a x.val) (far_ne (h x.val) x.prop)) ?_
  exact point_cont (x := fun x : S => a x.val 0) (y := fun x : S => a x.val 1)
    (by fun_prop) (by fun_prop) _
include ha hb in
lemma coord_cont : Continuous (fun x => coord (a x) (b x) (h x)) := by
  have e : {x | ‖a x‖ ≤ ‖b x‖} ∪ {x | ‖b x‖ ≤ ‖a x‖} = Set.univ :=
    Set.eq_univ_of_forall fun x => le_total ‖a x‖ ‖b x‖
  rw [← continuousOn_univ,← e]
  exact (cont_near ha hb h).union_of_isClosed (cont_far ha h)
    (isClosed_le ha.norm hb.norm) (isClosed_le hb.norm ha.norm)
end
section
def coeff (u v : V) : V := !₂[u 0*v 0,u 0*v 1 + u 1*v 0]
def last (u v : V) : ℂ := u 1*v 1
variable {u v : V}
lemma coeff_ne (hu : u ≠ 0) (hv : v ≠ 0) : coeff u v ≠ 0 ∨ last u v ≠ 0 := by
  by_contra! e
  have a : u 0*v 0 = 0 := congrArg (fun z : V => z 0) e.1
  have b : u 0*v 1 + u 1*v 0 = 0 := congrArg (fun z : V => z 1) e.1
  rcases mul_eq_zero.mp a with p | p
  · have c : u 1 ≠ 0 := fun q => hu (A2.veq p q)
    have d := (mul_eq_zero.mp e.2).resolve_left c
    rw [p,zero_mul,zero_add] at b
    exact hv (A2.veq ((mul_eq_zero.mp b).resolve_left c) d)
  have c : v 1 ≠ 0 := fun q => hv (A2.veq p q)
  have d := (mul_eq_zero.mp e.2).resolve_right c
  rw [p,mul_zero,add_zero] at b
  exact hu (A2.veq ((mul_eq_zero.mp b).resolve_right c) d)
def form (u v : V) (hu : u ≠ 0) (hv : v ≠ 0) : Cone hopf :=
  coord (coeff u v) (last u v) (coeff_ne hu hv)
lemma form_comm (hu : u ≠ 0) (hv : v ≠ 0) : form u v hu hv = form v u hv hu := by
  have a : coeff u v = coeff v u := by
    apply A2.veq
    · exact mul_comm _ _
    change u 0*v 1 + u 1*v 0 = v 0*u 1 + v 1*u 0
    ring
  have b : last u v = last v u := mul_comm _ _
  unfold form
  congr 1
lemma coeff_smul (c d : ℂ) (u v : V) :
    coeff (c • u) (d • v) = (c*d) • coeff u v := by
  apply A2.veq
  · change (c * u 0) * (d * v 0) = (c*d) * (u 0*v 0)
    ring
  change (c * u 0) * (d * v 1) + (c * u 1) * (d * v 0) =
    (c*d) * (u 0*v 1 + u 1*v 0)
  ring
lemma form_smul (c d : ℂ) (hu : u ≠ 0) (hv : v ≠ 0)
    (ha : c • u ≠ 0) (hb : d • v ≠ 0) :
    form (c • u) (d • v) ha hb = form u v hu hv := by
  have a := coeff_smul c d u v
  have b : last (c • u) (d • v) = (c*d) * last u v := by
    change (c * u 1) * (d * v 1) = (c*d) * (u 1*v 1)
    ring
  have h : (c*d) • coeff u v ≠ 0 ∨ (c*d) * last u v ≠ 0 := by
    rw [← a,← b]
    exact coeff_ne ha hb
  refine Eq.trans ?_ (coord_smul (c*d) (coeff_ne hu hv) h)
  unfold form
  congr 1
def lin (x y : S3) := form x.val y.val (Detect.unitIn x).prop (Detect.unitIn y).prop
def mul : C(S3 × S3,Cone hopf) :=
  ⟨fun z => lin z.1 z.2,by
    apply coord_cont (a := fun z : S3 × S3 => coeff z.1.val z.2.val)
      (b := fun z => last z.1.val z.2.val)
      (h := fun z => coeff_ne (Detect.unitIn z.1).prop (Detect.unitIn z.2).prop)
    · apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
      apply continuous_pi
      intro i
      fin_cases i <;> simp <;> fun_prop
    · unfold last
      fun_prop⟩
end
lemma same_ray {x y : S3} (e : hopf x = hopf y) :
    ∃ c : ℂ, c • y.val = x.val := by
  change point (x.val 0) (x.val 1) _ = point (y.val 0) (y.val 1) _ at e
  rw [Subtype.ext_iff,← planeIn_inj.eq_iff,stripped,stripped] at e
  obtain ⟨c,h⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _
    (vec_ne (unit_ne x)) (vec_ne (unit_ne y))).mp e
  exact ⟨c,A2.veq (congrFun h 0) (congrFun h 1)⟩
lemma factors : FactorsThrough mul (hopf.prodMap hopf) := by
  rintro ⟨x,y⟩ ⟨z,w⟩ e
  change (hopf x,hopf y) = (hopf z,hopf w) at e
  obtain ⟨c,hc⟩ := same_ray (congrArg Prod.fst e)
  obtain ⟨d,hd⟩ := same_ray (congrArg Prod.snd e)
  have hx : c • z.val ≠ 0 := hc ▸ (Detect.unitIn x).prop
  have hy : d • w.val ≠ 0 := hd ▸ (Detect.unitIn y).prop
  have h := form_smul (u := z.val) (v := w.val) c d (Detect.unitIn z).prop (Detect.unitIn w).prop hx hy
  simp only [hc,hd] at h
  exact h
lemma pair_quot : IsQuotientMap (hopf.prodMap hopf) := by
  refine IsQuotientMap.of_surjective_continuous ?_ (hopf.prodMap hopf).continuous
  rintro ⟨a,b⟩
  obtain ⟨x,rfl⟩ := hopf_onto a
  obtain ⟨y,rfl⟩ := hopf_onto b
  exact ⟨(x,y),rfl⟩
def F : C(↥Proj.line × ↥Proj.line,Cone hopf) := pair_quot.lift mul factors
lemma F_apply (x y : S3) : F (hopf x,hopf y) = lin x y :=
  congr_fun (pair_quot.lift_comp mul factors) (x,y)
lemma F_comm (x y : ↥Proj.line) : F (x,y) = F (y,x) := by
  obtain ⟨a,rfl⟩ := hopf_onto x
  obtain ⟨b,rfl⟩ := hopf_onto y
  rw [F_apply,F_apply]
  exact form_comm _ _
def p : ↥Proj.line := point 1 0 (by simp)
def left : C(↥Proj.line,↥Proj.line × ↥Proj.line) :=
  ⟨fun x => (x,p),continuous_id.prodMk continuous_const⟩
def right : C(↥Proj.line,↥Proj.line × ↥Proj.line) :=
  ⟨fun x => (p,x),continuous_const.prodMk continuous_id⟩
lemma at_p (x y : S3) (e : hopf y = p) : lin x y = includeCap hopf (hopf x) := by
  have k : y.val 0 * 0 = 1 * y.val 1 := point_eq_iff.mp e
  have hy : y.val 1 = 0 := by simpa using k.symm
  have a : coeff x.val y.val = y.val 0 • x.val := by
    apply A2.veq
    · exact mul_comm _ _
    change x.val 0 * y.val 1 + x.val 1 * y.val 0 = y.val 0 * x.val 1
    rw [hy,mul_zero,zero_add,mul_comm]
  have b : last x.val y.val = 0 := (congrArg (x.val 1 * ·) hy).trans (mul_zero _)
  have g : ‖last x.val y.val‖ ≤ ‖coeff x.val y.val‖ := by
    rw [b,norm_zero]
    exact norm_nonneg _
  unfold lin form
  rw [coord_far _ g]
  congr 1
  apply point_eq_iff.mpr
  change coeff x.val y.val 0 * x.val 1 = x.val 0 * coeff x.val y.val 1
  rw [a]
  change y.val 0 * x.val 0 * x.val 1 = x.val 0 * (y.val 0 * x.val 1)
  ring
lemma F_left : F.comp left = includeCap hopf := by
  apply map_ext
  intro a
  obtain ⟨x,rfl⟩ := hopf_onto a
  obtain ⟨y,hy⟩ := hopf_onto p
  change F (hopf x,p) = includeCap hopf (hopf x)
  rw [← hy,F_apply,at_p x y hy]
lemma F_right : F.comp right = includeCap hopf :=
  map_ext fun x => (F_comm p x).trans (congr_fun F_left x)
section
open CapHomology
open Relative LocalForm DoubleCyl
def axes : H2 ↥Proj.line × H2 ↥Proj.line →ₗ[ℚ] H2 (↥Proj.line × ↥Proj.line) :=
  (pushAt 2 left).coprod (pushAt 2 right)
lemma projection_id (x : H2 ↥Proj.line) :
    pushAt 2 (idMap ↥Proj.line) x = x := by
  have e : ofHom (idMap ↥Proj.line) = 𝟙 _ := rfl
  unfold pushAt Chiral.Relative.inc
  rw [e,singular.map_id,homologyMap_id]
  rfl
lemma projections (x : H2 ↥Proj.line × H2 ↥Proj.line) :
    (pushAt 2 ContinuousMap.fst (axes x),pushAt 2 ContinuousMap.snd (axes x)) = x := by
  have zero : pushAt 2 (constMap ↥Proj.line p) = 0 := push_const_zero _ _
  change (pushAt 2 ContinuousMap.fst (pushAt 2 left x.1 + pushAt 2 right x.2),
    pushAt 2 ContinuousMap.snd (pushAt 2 left x.1 + pushAt 2 right x.2)) = x
  rw [map_add,map_add,pushAt_comp,pushAt_comp,pushAt_comp,pushAt_comp]
  change (pushAt 2 (idMap _) x.1 + pushAt 2 (constMap _ p) x.2,
    pushAt 2 (constMap _ p) x.1 + pushAt 2 (idMap _) x.2) = x
  rw [projection_id,projection_id,zero,LinearMap.zero_apply,LinearMap.zero_apply,
    add_zero,zero_add]
lemma axes_onto (h : AtMost (H2 (↥Proj.line × ↥Proj.line)) 2) :
    Surjective axes := by
  have hs : LeftInverse
      (fun z => (pushAt 2 ContinuousMap.fst z, pushAt 2 ContinuousMap.snd z)) axes := projections
  have hi := hs.injective
  have := h.finite
  have := Module.finite_of_finrank_eq_succ Proj.line_rank
  have eq : finrank ℚ (H2 ↥Proj.line × H2 ↥Proj.line) =
      finrank ℚ (H2 (↥Proj.line × ↥Proj.line)) := by
    refine le_antisymm (LinearMap.finrank_le_finrank_of_injective hi) ?_
    rw [finrank_prod,Proj.line_rank]
    exact h.rank
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp hi
lemma pull_F (h : AtMost (H2 (↥Proj.line × ↥Proj.line)) 2) (φ : Dual (Cone hopf)) :
    pull F φ = pull ContinuousMap.fst (pull (includeCap hopf) φ) +
      pull ContinuousMap.snd (pull (includeCap hopf) φ) := by
  refine LinearMap.ext fun z => ?_
  obtain ⟨x,rfl⟩ := axes_onto h z
  change φ (pushAt 2 F (axes x)) =
    φ (pushAt 2 (includeCap hopf) (pushAt 2 ContinuousMap.fst (axes x))) +
    φ (pushAt 2 (includeCap hopf) (pushAt 2 ContinuousMap.snd (axes x)))
  have e : pushAt 2 ContinuousMap.fst (axes x) = x.1 := congrArg Prod.fst (projections x)
  have f : pushAt 2 ContinuousMap.snd (axes x) = x.2 := congrArg Prod.snd (projections x)
  rw [e,f]
  change φ (pushAt 2 F (pushAt 2 left x.1 + pushAt 2 right x.2)) = _
  rw [map_add,pushAt_comp,pushAt_comp,F_left,F_right,map_add]
lemma exists_nonzero : ∃ φ : Dual (Cone hopf), pull (includeCap hopf) φ ≠ 0 := by
  have := Module.finite_of_finrank_eq_succ Proj.line_rank
  have : Nontrivial (H2 ↥Proj.line) := Module.finrank_pos_iff.mp (by rw [Proj.line_rank]; decide)
  obtain ⟨x,hx⟩ := exists_ne (0 : H2 ↥Proj.line)
  have hi := (includeCap_bij hopf PlanePatch.sphere_bounds.1).injective
  have ne : pushAt 2 (includeCap hopf) x ≠ 0 := fun e => hx (hi (e.trans (map_zero _).symm))
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_ne_zero ℚ ne
  exact ⟨φ,fun e => hφ (LinearMap.congr_fun e x)⟩
end
end Chiral.Pinch.Hopf.Binary
namespace Chiral.HopfSurj
open CapHomology
open Pinch Relative Orient Join LocalLift
section
open FreePlug FreePlug.Detect
open DoubleCyl
variable {L A : Type} [TopologicalSpace L] [TopologicalSpace A] (g : C(L,A))
abbrev up := U (pt L) g
abbrev down := DoubleCyl.V (pt L) g
def cut : I := ⟨3/4, by norm_num, by norm_num⟩
def first : C(I,I) :=
  ⟨fun t => ⟨3 * t.val / 4, by linarith [t.prop.1], by linarith [t.prop.2]⟩,by fun_prop⟩
def last : C(I,I) :=
  ⟨fun t => ⟨(3+t.val)/4, by linarith [t.prop.1], by linarith [t.prop.2]⟩,by fun_prop⟩
lemma first_ne (t : I) : delay (first t) ≠ 1 := by
  have h : max (0 : ℝ) (2 * (3*t.val / 4) - 1) < 1 :=
    max_lt zero_lt_one (by linarith [t.prop.2])
  exact fun e => h.ne (congrArg Subtype.val e)
lemma last_ne (t : I) : delay (last t) ≠ 0 := by
  have h : 0 < max (0 : ℝ) (2 * ((3+t.val)/4) - 1) :=
    lt_max_of_lt_right (by linarith [t.prop.1])
  exact fun e => h.ne' (congrArg Subtype.val e)
lemma first_start : first 0 = 0 := by
  apply Subtype.ext
  change 3 * (0:ℝ) / 4 = 0
  norm_num
lemma first_end : first 1 = cut := by
  apply Subtype.ext
  change 3 * (1:ℝ) / 4 = 3/4
  norm_num
lemma last_start : last 0 = cut := by
  apply Subtype.ext
  change (3+(0:ℝ)) / 4 = 3/4
  norm_num
lemma last_end : last 1 = 1 := by
  apply Subtype.ext
  change (3+(1:ℝ)) / 4 = 1
  norm_num
def slide (L : Type) [TopologicalSpace L] (d : C(I,I)) : C(L × I,L × I) :=
  ⟨fun x => (x.1,d x.2),continuous_fst.prodMk (d.continuous.comp continuous_snd)⟩
lemma slide_slice (L : Type) [TopologicalSpace L] (d : C(I,I)) (t : I) :
    (slide L d).comp (slice L t) = slice L (d t) := rfl
def upper : C(L × I,↥(up g)) :=
  ⟨fun x => ⟨radial g (slide L first x), (mid_mem_U _ _ _).mpr (first_ne x.2)⟩,
    ((radial g).continuous.comp (slide L first).continuous).subtype_mk _⟩
def lower : C(L × I,↥(down g)) :=
  ⟨fun x => ⟨radial g (slide L last x), (mid_mem_V _ _ _).mpr (last_ne x.2)⟩,
    ((radial g).continuous.comp (slide L last).continuous).subtype_mk _⟩
def equator : C(L,↥(up g ∩ down g)) :=
  ⟨fun x => ⟨radial g (x,cut),(mid_mem_U _ _ _).mpr (first_end ▸ first_ne 1),
    (mid_mem_V _ _ _).mpr (last_start ▸ last_ne 0)⟩,
    ((radial g).continuous.comp (slice L cut).continuous).subtype_mk _⟩
lemma equator_left : (rO (pt L) g).comp (equator g) = idMap L :=
  map_ext fun x => rO_mid _ _ (x,delay cut) _
def apex : ↥(up g) := ⟨vertex g,left_mem _ _ _⟩
def base : C(A,↥(down g)) :=
  ⟨fun a => ⟨includeCap g a,right_mem _ _ _⟩,(includeCap g).continuous.subtype_mk _⟩
end
section
variable {X : Type} [TopologicalSpace X] {S : ShortComplex Chain}
    (h : S.ShortExact) (φ : S.X₃ ⟶ chainOf X) [QuasiIsoAt φ 4]
def boundary₄ : H4 X ⟶ S.X₁.homology 3 :=
  (isoOfQuasiIsoAt φ 4).inv ≫ h.δ 4 3 rfl
lemma boundary₄_mono (a : IsZero (S.X₂.homology 4)) : Mono (boundary₄ h φ) := by
  have := h.mono_δ 4 3 rfl a
  unfold boundary₄
  infer_instance
variable (v : Q ⟶ S.X₂.X 4) (w : Q ⟶ S.X₁.X 3)
  (b : w ≫ S.f.f 3 = v ≫ S.X₂.d 4 3)
include b in
lemma lifted_cycle : (v ≫ S.g.f 4) ≫ S.X₃.d 4 3 = 0 := by
  rw [assoc,S.g.comm,← assoc,← b,assoc,← comp_f,
    S.zero,zero_f,comp_zero]
include h b in
lemma boundary₄_eval (x : Cn X 4) (e : v ≫ S.g.f 4 ≫ φ.f 4 = x)
    (hw : w ≫ S.X₁.d 3 2 = 0) :
    boundary₄ h φ (ev X x) =
      (S.X₁.liftCycles w 2 (next_nat_succ 2) hw ≫ S.X₁.homologyπ 3).hom 1 := by
  have k := lifted_cycle v w b
  let y := S.X₃.liftCycles (v ≫ S.g.f 4) 3 (next_nat_succ 3) k ≫ S.X₃.homologyπ 4
  have eq : y ≫ h.δ 4 3 rfl =
      S.X₁.liftCycles w 2 (next_nat_succ 2) hw ≫ S.X₁.homologyπ 3 := by
    unfold y
    rw [assoc]
    exact h.δ_eq 4 3 rfl _ k v rfl w b 2 (next_nat_succ 2)
  rw [← assoc] at e
  subst x
  have hx : bd ((v ≫ S.g.f 4) ≫ φ.f 4) = 0 := by
    unfold bd
    rw [assoc,φ.comm,← assoc,k,zero_comp]
  have ey : y ≫ homologyMap φ 4 = fourClass _ hx := by
    unfold y fourClass
    rw [assoc,homologyπ_naturality,← assoc,liftCycles_comp_cyclesMap]
  have ee : fourClass _ hx ≫ boundary₄ h φ =
      S.X₁.liftCycles w 2 (next_nat_succ 2) hw ≫ S.X₁.homologyπ 3 := by
    rw [← ey,assoc,boundary₄]
    change y ≫ (isoOfQuasiIsoAt φ 4).hom ≫ _ = _
    rw [Iso.hom_inv_id_assoc,eq]
  rw [ev_cycle _ hx]
  exact congr_hom ee (1 : ℚ)
end
section
open FreePlug FreePlug.Detect
section
variable {A B C : Chain} (i : A ⟶ B) (j : A ⟶ C)
  (u : Q ⟶ B.X 4) (v : Q ⟶ C.X 4) (w : Q ⟶ A.X 3)
def pairLift : Q ⟶ (B ⊞ C).X 4 :=
  -(u ≫ (biprod.inl : B ⟶ B ⊞ C).f 4 + v ≫ (biprod.inr : C ⟶ B ⊞ C).f 4)
lemma pair_lift_bd (hu : u ≫ B.d 4 3 = -(w ≫ i.f 3))
    (hv : v ≫ C.d 4 3 = w ≫ j.f 3) :
    w ≫ (glueSequence i j).f.f 3 = pairLift u v ≫ (glueSequence i j).X₂.d 4 3 := by
  have e : biprod.lift i (-j) = i ≫ biprod.inl - j ≫ biprod.inr := by
    apply biprod.hom_ext
    · rw [biprod.lift_fst,sub_comp,assoc,assoc,
        biprod.inl_fst,biprod.inr_fst,Category.comp_id,comp_zero,sub_zero]
    · rw [biprod.lift_snd,sub_comp,assoc,assoc,
        biprod.inl_snd,biprod.inr_snd,Category.comp_id,comp_zero,zero_sub]
  change w ≫ (biprod.lift i (-j)).f 3 = pairLift u v ≫ (B ⊞ C).d 4 3
  rw [e]
  change w ≫ (i.f 3 ≫ (biprod.inl : B ⟶ B ⊞ C).f 3 -
    j.f 3 ≫ (biprod.inr : C ⟶ B ⊞ C).f 3) = _
  rw [comp_sub,pairLift,neg_comp,
    add_comp,assoc,assoc,HomologicalComplex.Hom.comm,
    HomologicalComplex.Hom.comm,← assoc u,← assoc v,hu,hv,
    neg_comp,assoc,assoc]
  abel
lemma pair_lift_sum {K : Chain} (b : B ⟶ K) (c : C ⟶ K) (h : i ≫ b = j ≫ c) :
    pairLift u v ≫ (glueSequence i j).g.f 4 ≫ (pushout.desc b c h).f 4 =
      -(u ≫ b.f 4 + v ≫ c.f 4) := by
  change pairLift u v ≫ (biprod.desc (pushout.inl i j) (pushout.inr i j)).f 4 ≫ _ = _
  rw [pairLift,neg_comp,add_comp,assoc,assoc,
    ← comp_f,← comp_f,← comp_f,← assoc,← assoc,
    biprod.inl_desc,biprod.inr_desc,pushout.inl_desc,pushout.inr_desc]
end
section
open CapHomology.OpenCover
variable {X : Type} [TopologicalSpace X] (s t : Set X)
def incl (s : Set X) : C(↥s,X) := ⟨Subtype.val,continuous_subtypeVal⟩
abbrev intoLeft : C(↥(s ∩ t),↥s) :=
  ⟨fun x => ⟨x.val,x.prop.1⟩,continuous_subtypeVal.subtype_mk _⟩
abbrev intoRight : C(↥(s ∩ t),↥t) :=
  ⟨fun x => ⟨x.val,x.prop.2⟩,continuous_subtypeVal.subtype_mk _⟩
lemma patch_exact :
    (glueSequence (inc (intoLeft s t)) (inc (intoRight s t))).ShortExact := by
  have := mono_inc (intoLeft s t) (fun _ _ h => Subtype.ext (congrArg (fun x : ↥s => (x.val : X)) h))
  exact glueExact _ _
variable (q : QuasiIsoAt (comparison s t) 4)
def probe : H4 X →ₗ[ℚ] H3 ↥(s ∩ t) :=
  -(@boundary₄ X _ _ (patch_exact s t) (comparison s t) q).hom
lemma probe_inj (hs : IsZero (H4 ↥s)) (ht : IsZero (H4 ↥t)) :
    Injective (probe s t q) := by
  have h := @boundary₄_mono X _ _ (patch_exact s t) (comparison s t) q (sumZero 4 hs ht)
  have k := (ModuleCat.mono_iff_injective _).mp h
  intro x y e
  apply k
  exact neg_injective e
lemma probe_eval (u : Cn ↥s 4) (v : Cn ↥t 4) (w : Cn ↥(s ∩ t) 3) (hw : bd w = 0)
    (hu : bd u = -send (intoLeft s t) w) (hv : bd v = send (intoRight s t) w) :
    probe s t q (ev X (send (incl s) u + send (incl t) v)) = value w hw := by
  have b := pair_lift_bd (inc (intoLeft s t)) (inc (intoRight s t)) u v w hu hv
  have e : pairLift u v ≫
      (glueSequence (inc (intoLeft s t)) (inc (intoRight s t))).g.f 4 ≫ (comparison s t).f 4 =
      -(send (incl s) u + send (incl t) v) :=
    pair_lift_sum _ _ u v (inc (incl s)) (inc (incl t))
      (by unfold inc; rw [← singular.map_comp,← singular.map_comp]; rfl)
  have y := @boundary₄_eval X _ _ (patch_exact s t) (comparison s t) q (pairLift u v) w b _ e hw
  rw [map_neg,map_neg] at y
  exact y
end
section
open DoubleCyl
variable {L A : Type} [TopologicalSpace L] [TopologicalSpace A] (g : C(L,A))
section
lemma upper_start :
    (upper g).comp (slice L 0) = constMap _ (apex g) := by
  apply map_ext
  intro x
  apply Subtype.ext
  change mid (pt L) g (x,delay (first 0)) = vertex g
  rw [first_start,delay_zero,mid_zero]
  rfl
lemma upper_end :
    (upper g).comp (slice L 1) = (intoLeft (up g) (down g)).comp (equator g) := by
  apply map_ext
  intro x
  apply Subtype.ext
  change radial g (x,first 1) = radial g (x,cut)
  rw [first_end]
lemma lower_start :
    (lower g).comp (slice L 0) = (intoRight (up g) (down g)).comp (equator g) := by
  apply map_ext
  intro x
  apply Subtype.ext
  change radial g (x,last 0) = radial g (x,cut)
  rw [last_start]
lemma lower_end : (lower g).comp (slice L 1) = (base g).comp g := by
  apply map_ext
  intro x
  apply Subtype.ext
  change mid (pt L) g (x,delay (last 1)) = _
  rw [last_end,delay_one,mid_one]
  rfl
variable (z : Cn L 3) (hz : bd z = 0) (a : Cn A 4) (ha : bd a = send g z)
def upperPiece : Cn ↥(up g) 4 :=
  send (upper g) (collar z) - (send (constMap A (apex g)) a +
    send (constMap (L × I) (apex g)) (collar z))
def lowerPiece : Cn ↥(down g) 4 :=
  send (base g) a + send (lower g) (collar z)
include hz ha in
lemma upper_bd : bd (upperPiece g z a) =
    -send (intoLeft (up g) (down g)) (send (equator g) z) := by
  have h₁ : (constMap A (apex g)).comp g = constMap L (apex g) := rfl
  have h₂ (t : I) : (constMap (L × I) (apex g)).comp (slice L t) =
      constMap L (apex g) := rfl
  simp only [upperPiece,bd_sub,bd_add,bd_send,ha,bd_collar z hz,send_sub,send_comp,
    upper_start,upper_end,h₁,h₂]
  abel
include hz ha in
lemma lower_bd : bd (lowerPiece g z a) =
    send (intoRight (up g) (down g)) (send (equator g) z) := by
  simp only [lowerPiece,bd_add,bd_send,ha,bd_collar z hz,send_sub,send_comp,
    lower_start,lower_end]
  abel
end
section
variable (z : Cn L 3) (hz : bd z = 0) (a : Cn A 4) (ha : bd a = send g z)
def excess : Cn (L × I) 4 :=
  send (slide L first) (collar z) + send (slide L last) (collar z) - collar z
include hz in
lemma excess_closed : bd (excess z) = 0 := by
  simp only [excess,bd_sub,bd_add,bd_send,bd_collar z hz,send_sub,send_comp,slide_slice,
    first_start,first_end,last_start,last_end]
  abel
lemma split_eq :
    send (incl (up g)) (upperPiece g z a) + send (incl (down g)) (lowerPiece g z a) =
      sector g z a + send (radial g) (excess z) := by
  have e : (incl (up g)).comp (upper g) = (radial g).comp (slide L first) := rfl
  have f : (incl (down g)).comp (lower g) = (radial g).comp (slide L last) := rfl
  have b : (incl (down g)).comp (base g) = includeCap g := rfl
  have c (Y : Type) [TopologicalSpace Y] :
      (incl (up g)).comp (constMap Y (apex g)) =
        constMap Y (vertex g) := rfl
  simp only [upperPiece,lowerPiece,sector,excess,send_add,send_sub,send_comp,e,f,b,c]
  abel
lemma sector_value :
    ev (Cone g) (send (incl (up g)) (upperPiece g z a) +
      send (incl (down g)) (lowerPiece g z a)) = closedSector g z hz a ha := by
  rw [split_eq,map_add,ev_push _ _ (excess_closed z hz),radial_zero,add_zero,
    ev_cycle _ (bd_sector g z hz a ha)]
  rfl
end
lemma patches : QuasiIsoAt (OpenCover.comparison (up g) (down g)) 4 := by
  have := OpenCover.quasi_cmp (up g) (down g) (openU _ _) (openV _ _) (union _ _)
  infer_instance
def seam : H4 (Cone g) →ₗ[ℚ] H3 L :=
  (pushAt 3 (rO (pt L) g)).comp (probe (up g) (down g) (patches g))
lemma seam_injective (ha : IsZero (H4 A)) : Injective (seam g) := by
  have e : Mono (homologyMap (inc (rO (pt L) g)) 3) :=
    inferInstanceAs (Mono (homologyIso (overlap (pt L) g) 3).hom)
  have he : Injective (pushAt 3 (rO (pt L) g)) :=
    (ModuleCat.mono_iff_injective _).mp e
  have hu := (contractibleHomol Q Unit 4 (by decide)).of_iso (homologyIso (eU (pt L) g) 4)
  have hv := ha.of_iso (homologyIso (eV (pt L) g) 4)
  exact he.comp (probe_inj _ _ (patches g) hu hv)
lemma seam_sector (z : Cn L 3) (hz : bd z = 0) (a : Cn A 4) (ha : bd a = send g z) :
    seam g (closedSector g z hz a ha) = value z hz := by
  rw [seam,LinearMap.comp_apply,← sector_value g z hz a ha,
    probe_eval _ _ _ _ _ _ (pushed_closed (equator g) z hz)
      (upper_bd g z hz a ha) (lower_bd g z hz a ha),
    move _ _ hz,pushAt_comp,equator_left]
  have h : ofHom (idMap L) = 𝟙 _ := rfl
  unfold pushAt Chiral.Relative.inc
  rw [h,singular.map_id,homologyMap_id]
  rfl
end
section
open LensTower Pinch.Hopf
lemma exists_sector (u : H4 (Cone hopf)) :
    ∃ (z : Cn S3 3) (hz : bd z = 0) (a : Cn ↥Proj.line 4) (ha : bd a = send hopf z),
      closedSector hopf z hz a ha = u := by
  obtain ⟨z,hz,h⟩ := rep (seam hopf u)
  obtain ⟨a,ha⟩ := hopf_chain z hz
  exact ⟨z,hz,a,ha,seam_injective hopf line_four ((seam_sector hopf z hz a ha).trans h)⟩
end
end
end Chiral.HopfSurj
section
open SimplexCategory renaming «σ» → degeneracy
namespace Chiral.Shuffle
open AlgebraicTopology Simplicial
open CapHomology CapHomology.Mesh.Universal AW Relative LocalForm
section
variable {X : Type} [TopologicalSpace X]
section
abbrev S (X : Type) [TopologicalSpace X] (n : ℕ) := simplices (TopCat.of X) _⦋n⦌
abbrev K (X : Type) [TopologicalSpace X] := chainOf X
variable {m n k : ℕ}
def join (x y : S X n) : S (X × X) n :=
  ((TopCat.of (X × X)).toSSetObjEquiv _).symm
    (((TopCat.of X).toSSetObjEquiv _ x).prodMk ((TopCat.of X).toSSetObjEquiv _ y))
lemma join_fst (x y : S X n) :
    post (ofHom (ContinuousMap.fst : C(X × X,X))) (join x y) = x := rfl
lemma join_snd (x y : S X n) :
    post (ofHom (ContinuousMap.snd : C(X × X,X))) (join x y) = y := rfl
def face (i : Fin (n + 2)) (x : S X (n+1)) : S X n := (simplices (TopCat.of X)).δ i x
def pre (f : ⦋m⦌ ⟶ ⦋n⦌) (x : S X n) : S X m :=
  (simplices (TopCat.of X)).map f.op x
lemma pre_id (x : S X n) : pre (𝟙 ⦋n⦌) x = x := by
  simp [pre]
end
def w0122 : ⦋3⦌ ⟶ ⦋2⦌ := degeneracy 2
def w0001 : ⦋3⦌ ⟶ ⦋1⦌ := degeneracy 1 ≫ degeneracy 0
def w0112 : ⦋3⦌ ⟶ ⦋2⦌ := degeneracy 1
def w0011 : ⦋3⦌ ⟶ ⦋1⦌ := degeneracy 2 ≫ degeneracy 0
def w0012 : ⦋3⦌ ⟶ ⦋2⦌ := degeneracy 0
def w0111 : ⦋3⦌ ⟶ ⦋1⦌ := degeneracy 2 ≫ degeneracy 1
def w01222 : ⦋4⦌ ⟶ ⦋2⦌ := degeneracy 3 ≫ degeneracy 2
def w01122 : ⦋4⦌ ⟶ ⦋2⦌ := degeneracy 3 ≫ degeneracy 1
def w01112 : ⦋4⦌ ⟶ ⦋2⦌ := degeneracy 2 ≫ degeneracy 1
def w00122 : ⦋4⦌ ⟶ ⦋2⦌ := degeneracy 3 ≫ degeneracy 0
def w00112 : ⦋4⦌ ⟶ ⦋2⦌ := degeneracy 2 ≫ degeneracy 0
def w00012 : ⦋4⦌ ⟶ ⦋2⦌ := degeneracy 1 ≫ degeneracy 0
def tile {n : ℕ} (x y : S X n) : Q ⟶ (K (X × X)).X n := gen (join x y)
def square (x : S X 2) (y : S X 2) : Q ⟶ (K (X × X)).X 4 :=
  tile (pre w01222 x) (pre w00012 y)
  - tile (pre w01122 x) (pre w00112 y)
  + tile (pre w01112 x) (pre w00122 y)
  + tile (pre w00122 x) (pre w01112 y)
  - tile (pre w00112 x) (pre w01122 y)
  + tile (pre w00012 x) (pre w01222 y)
def right (x : S X 2) (y : S X 1) : Q ⟶ (K (X × X)).X 3 :=
  tile (pre w0122 x) (pre w0001 y)
  - tile (pre w0112 x) (pre w0011 y)
  + tile (pre w0012 x) (pre w0111 y)
def left (x : S X 1) (y : S X 2) : Q ⟶ (K (X × X)).X 3 :=
  tile (pre w0111 x) (pre w0012 y)
  - tile (pre w0011 x) (pre w0112 y)
  + tile (pre w0001 x) (pre w0122 y)
lemma tile_d (x y : S X 4) :
    tile x y ≫ (K (X × X)).d 4 3 =
      tile (face 0 x) (face 0 y) - tile (face 1 x) (face 1 y) +
      tile (face 2 x) (face 2 y) - tile (face 3 x) (face 3 y) +
      tile (face 4 x) (face 4 y) := by
  exact gen_d4 (join x y)
lemma cuts (x : S X 2) (i : Fin 5) :
    face i (pre w01222 x) =
      ![pre w0111 (face 0 x), pre w0111 (face 1 x), pre w0122 x, pre w0122 x, pre w0122 x] i ∧
    face i (pre w01122 x) =
      ![pre w0011 (face 0 x), pre w0122 x, pre w0122 x, pre w0112 x, pre w0112 x] i ∧
    face i (pre w01112 x) =
      ![pre w0001 (face 0 x), pre w0112 x, pre w0112 x, pre w0112 x, pre w0111 (face 2 x)] i ∧
    face i (pre w00122 x) =
      ![pre w0122 x, pre w0122 x, pre w0011 (face 1 x), pre w0012 x, pre w0012 x] i ∧
    face i (pre w00112 x) =
      ![pre w0112 x, pre w0112 x, pre w0012 x, pre w0012 x, pre w0011 (face 2 x)] i ∧
    face i (pre w00012 x) =
      ![pre w0012 x, pre w0012 x, pre w0012 x, pre w0001 (face 1 x), pre w0001 (face 2 x)] i := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals
    fin_cases i <;>
      simp only [Fin.zero_eta,Fin.reduceFinMk,Matrix.cons_val,face,pre,SimplicialObject.δ,
        ← ConcreteCategory.comp_apply,← Functor.map_comp,← op_comp] <;>
      congr 4 <;> ext j <;> fin_cases j <;> rfl
lemma square_d (x y : S X 2) :
    square x y ≫ (K (X × X)).d 4 3 =
      (left (face 0 x) y - left (face 1 x) y + left (face 2 x) y) +
      (right x (face 0 y) - right x (face 1 y) + right x (face 2 y)) := by
  simp only [square,add_comp,sub_comp,tile_d]
  simp only [cuts,
    Matrix.cons_val,left,right]
  abel
section
variable {n : ℕ} {B : CapHomology.V}
def extendRow (f : S X n → (Q ⟶ B)) : (K X).X n ⟶ B :=
  Sigma.desc f
lemma gen_row (f : S X n → (Q ⟶ B)) (x : S X n) :
    gen x ≫ extendRow f = f x :=
  Sigma.ι_comp_desc (f := fun _ : S X n => Q) f x
lemma row_boundary (x : S X 2) :
    extendRow (square x) ≫ (K (X × X)).d 4 3 =
      (extendRow (left (face 0 x)) - extendRow (left (face 1 x)) +
        extendRow (left (face 2 x))) + (K X).d 2 1 ≫ extendRow (right x) := by
  apply gen_ext
  intro y
  rw [← assoc,gen_row,square_d,comp_add,comp_add,
    comp_sub,← assoc,gen_d2,add_comp,sub_comp]
  simp only [gen_row,face]
def column (w : Q ⟶ (K X).X 2) : (K X).X 2 ⟶ (K (X × X)).X 4 :=
  extendRow (fun x => w ≫ extendRow (square x))
lemma column_boundary (w : Q ⟶ (K X).X 2) (hw : w ≫ (K X).d 2 1 = 0) :
    column w ≫ (K (X × X)).d 4 3 =
      (K X).d 2 1 ≫ extendRow (fun e => w ≫ extendRow (left e)) := by
  apply gen_ext
  intro x
  rw [column,← assoc,gen_row,assoc,row_boundary,
    comp_add,← assoc w ((K X).d 2 1),hw,zero_comp,add_zero,
    ← assoc (gen x),gen_d2,add_comp,sub_comp]
  simp only [gen_row,comp_add,comp_sub,face]
lemma cycle (z w : Q ⟶ (K X).X 2) (hz : z ≫ (K X).d 2 1 = 0)
    (hw : w ≫ (K X).d 2 1 = 0) :
    (z ≫ column w) ≫ (K (X × X)).d 4 3 = 0 := by
  rw [assoc,column_boundary w hw,← assoc,hz,zero_comp]
end
def correction (a : (K X).X 2 ⟶ Q) : (K X).X 1 ⟶ Q :=
  Sigma.desc fun e : S X 1 => gen (pre (degeneracy 0) e) ≫ a
lemma gen_correction (a : (K X).X 2 ⟶ Q) (e : S X 1) :
    gen e ≫ correction a = gen (pre (degeneracy 0) e) ≫ a :=
  Sigma.ι_comp_desc (f := fun _ : S X 1 => Q) _ e
def Normed (a : (K X).X 2 ⟶ Q) : Prop :=
  ∀ i : Fin 2, ∀ e : S X 1, gen (pre (degeneracy i) e) ≫ a = 0
def flat (i : Fin 2) (e : S X 1) : S X 2 :=
  pre (degeneracy 0) (pre (degeneracy 0) (face (1-i) e))
lemma degeneracies (e : S X 1) (i : Fin 2) :
    (∀ j : Fin 4, (simplices (TopCat.of X)).δ j
      (pre (degeneracy i.castSucc) (pre (degeneracy i) e)) =
      if j.val + 3*i.val = 3 then flat i e else pre (degeneracy i) e) ∧
    (∀ j : Fin 3, pre (degeneracy 0) ((simplices (TopCat.of X)).δ j (pre (degeneracy i) e)) =
      if j.val + 2*i.val = 2 then flat i e else pre (degeneracy 0) e) := by
  constructor <;> intro j <;>
    fin_cases i <;> fin_cases j <;> simp only [flat,face,pre,SimplicialObject.δ,
    ← ConcreteCategory.comp_apply,← Functor.map_comp,← op_comp] <;>
    (first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)]) <;>
    congr 4 <;> ext t <;> fin_cases t <;> rfl
lemma normed (a : (K X).X 2 ⟶ Q) (ha : (K X).d 3 2 ≫ a = 0) :
    Normed (a - (K X).d 2 1 ≫ correction a) := by
  intro i e
  let v := pre (degeneracy (i.castSucc)) (pre (degeneracy i) e)
  have h : (gen v ≫ (K X).d 3 2) ≫ a = 0 := by
    rw [assoc,ha,comp_zero]
  rw [gen_d3,sub_comp,add_comp,sub_comp] at h
  rw [comp_sub,← assoc,gen_d2,add_comp,sub_comp,
    gen_correction,gen_correction,gen_correction]
  unfold v at h
  simp only [(degeneracies e i).1,(degeneracies e i).2] at h ⊢
  fin_cases i <;> norm_num at h ⊢
  · exact h
  · exact (sub_eq_zero.mpr (sub_eq_zero.mp h).symm)
lemma normalized (φ : Dual X) :
    ∃ a : (K X).X 2 ⟶ Q, Rep a φ ∧ Normed a := by
  obtain ⟨a,ha⟩ := exists_rep φ
  exact ⟨_,ha.iff_coboundary.mpr ⟨correction a,(sub_sub_cancel a _).symm⟩,
    normed a ha.closed⟩
lemma ends (x : S X 2) :
    front4 (pre w01222 x) = x ∧
    front4 (pre w01122 x) = pre (degeneracy 1) (face 2 x) ∧
    front4 (pre w01112 x) = pre (degeneracy 1) (face 2 x) ∧
    front4 (pre w00122 x) = pre (degeneracy 0) (face 2 x) ∧
    front4 (pre w00112 x) = pre (degeneracy 0) (face 2 x) ∧
    front4 (pre w00012 x) = pre (degeneracy 0) (pre (degeneracy 0) (face 1 (face 2 x))) ∧
    back4 (pre w01222 x) = pre (degeneracy 0) (pre (degeneracy 0) (face 0 (face 0 x))) ∧
    back4 (pre w00012 x) = x := by
  refine ⟨Eq.trans ?_ (pre_id x),?_,?_,?_,?_,?_,?_,Eq.trans ?_ (pre_id x)⟩
  all_goals
    simp only [front4,back4,face,pre,SimplicialObject.δ,← ConcreteCategory.comp_apply,
      ← Functor.map_comp,← op_comp]
    congr 4
  all_goals ext i; fin_cases i <;> rfl
def both (a : (K X).X 2 ⟶ Q) : (K (X × X)).X 2 ⟶ Q :=
  (inc (ContinuousMap.fst : C(X × X,X))).f 2 ≫ a +
  (inc (ContinuousMap.snd : C(X × X,X))).f 2 ≫ a
lemma join_both (a : (K X).X 2 ⟶ Q) (x y : S X 2) :
    gen (join x y) ≫ both a = gen x ≫ a + gen y ≫ a := by
  unfold both inc
  rw [comp_add,← assoc,gen_map,join_fst,
    ← assoc,gen_map,join_snd]
lemma tile_val (a : (K X).X 2 ⟶ Q) (x y : S X 4) :
    tile x y ≫ cap4 (both a) ≫ both a =
      (gen (front4 x) ≫ a + gen (front4 y) ≫ a) ≫
      (gen (back4 x) ≫ a + gen (back4 y) ≫ a) := by
  rw [tile,← assoc,gen_cap4,assoc,assoc,
    show front4 (join x y) = join (front4 x) (front4 y) from rfl,
    show back4 (join x y) = join (back4 x) (back4 y) from rfl,
    join_both,← assoc,join_both]
lemma scalar (b : Q ⟶ Q) (r : ℚ) : b r = r * b (1 : ℚ) := by
  have h := b.hom.map_smul r (1 : ℚ)
  simpa only [smul_eq_mul,mul_one] using h
lemma commute (b c : Q ⟶ Q) : b ≫ c = c ≫ b := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext (fun r => ?_)
  change c (b r) = b (c r)
  rw [scalar c (b r),scalar b (c r),scalar b r,scalar c r]
  ring
lemma square_val {a : (K X).X 2 ⟶ Q} (ha : Normed a) (x y : S X 2) :
    square x y ≫ cap4 (both a) ≫ both a =
      (gen x ≫ a) ≫ (gen y ≫ a) + (gen x ≫ a) ≫ (gen y ≫ a) := by
  unfold Normed at ha
  simp only [square,add_comp,sub_comp,tile_val]
  simp only [ends,ha,zero_add,add_zero,zero_comp,sub_zero]
  rw [commute (gen y ≫ a) (gen x ≫ a)]
section
variable {a : (K X).X 2 ⟶ Q} {φ : Dual X}
lemma row_val (ha : Normed a) (x : S X 2) :
    extendRow (square x) ≫ cap4 (both a) ≫ both a =
      a ≫ (gen x ≫ a) + a ≫ (gen x ≫ a) := by
  apply gen_ext
  intro y
  rw [← assoc,gen_row,square_val ha,comp_add,
    ← assoc (gen y),commute (gen y ≫ a) (gen x ≫ a)]
lemma column_val (ha : Normed a) (w : Q ⟶ (K X).X 2) :
    column w ≫ cap4 (both a) ≫ both a =
      a ≫ (w ≫ a) + a ≫ (w ≫ a) := by
  apply gen_ext
  intro x
  rw [column,← assoc,gen_row,assoc,row_val ha,
    comp_add,comp_add,← assoc w,← assoc (gen x),
    commute (w ≫ a) (gen x ≫ a)]
lemma value (ha : Normed a) (z w : Q ⟶ (K X).X 2) :
    (((z ≫ column w) ≫ cap4 (both a)) ≫ both a) (1 : ℚ) =
      2 * ((z ≫ a) (1 : ℚ)) * ((w ≫ a) (1 : ℚ)) := by
  rw [assoc,assoc,column_val ha,comp_add,← assoc]
  change (w ≫ a) ((z ≫ a) (1 : ℚ)) + (w ≫ a) ((z ≫ a) (1 : ℚ)) = _
  rw [scalar (w ≫ a) ((z ≫ a) (1 : ℚ))]
  ring
lemma agree {b : (K X).X 2 ⟶ Q} (h : Rep a φ) (g : Rep b φ)
    (z : Q ⟶ (K X).X 2) (hz : z ≫ (K X).d 2 1 = 0) : z ≫ a = z ≫ b := by
  obtain ⟨u,hu⟩ := h.coboundary g
  rw [← sub_eq_zero,← comp_sub,← hu,← assoc,hz,zero_comp]
lemma evaluated (h : Rep a φ) (z w : Q ⟶ (K X).X 2)
    (hz : z ≫ (K X).d 2 1 = 0) (hw : w ≫ (K X).d 2 1 = 0) :
    sqr (class4 (z ≫ column w) (cycle z w hz hw))
        (pull ContinuousMap.fst φ + pull ContinuousMap.snd φ) =
      2 * ((z ≫ a) (1 : ℚ)) * ((w ≫ a) (1 : ℚ)) := by
  obtain ⟨b,g,hn⟩ := normalized φ
  have hb : Rep (both b) (pull ContinuousMap.fst φ + pull ContinuousMap.snd φ) :=
    (g.pull ContinuousMap.fst).add (g.pull ContinuousMap.snd)
  rw [sqr,capH4_class4,capMap_eval _ _ hb hb,value hn,agree h g z hz,agree h g w hw]
end
lemma detector {φ : Dual X} (hφ : φ ≠ 0) {a : (K X).X 2 ⟶ Q} (ha : Rep a φ) :
    ∃ z : Q ⟶ (K X).X 2, z ≫ (K X).d 2 1 = 0 ∧ (z ≫ a) (1 : ℚ) ≠ 0 := by
  obtain ⟨u,hu⟩ : ∃ u, φ u ≠ 0 := by
    by_contra! h
    exact hφ (LinearMap.ext h)
  obtain ⟨v,rfl⟩ := (ModuleCat.epi_iff_surjective ((K X).homologyπ 2)).mp inferInstance u
  let e : Q ⟶ (K X).cycles 2 :=
    ModuleCat.ofHom ((LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight v)
  refine ⟨e ≫ (K X).iCycles 2,by rw [assoc,iCycles_d,comp_zero],?_⟩
  change a ((K X).iCycles 2 ((1 : ℚ) • v)) ≠ 0
  rw [one_smul,ha]
  exact hu
lemma nonzero (φ : Dual X) (hφ : φ ≠ 0) :
    ∃ c : H4 (X × X), sqr c (pull ContinuousMap.fst φ + pull ContinuousMap.snd φ) ≠ 0 := by
  obtain ⟨a,h⟩ := exists_rep φ
  obtain ⟨z,hz,he⟩ := detector hφ h
  refine ⟨class4 (z ≫ column z) (cycle z z hz hz),?_⟩
  rw [evaluated h z z hz hz]
  exact mul_ne_zero (mul_ne_zero (by norm_num) he) he
end
end Chiral.Shuffle
end
namespace Chiral.Join
open CapHomology
open FreePlug LensTower Pinch Relative Orient DoubleCyl LocalLift Detect
open Hopf LocalForm ShellRep
lemma normalized :
    ∃ (w : Cn S3 3) (hw : bd w = 0) (t : Cn ↥Proj.line 4) (ht : bd t = send hopf w)
      (φ : Dual (Cone hopf)), sqr (closedSector hopf w hw t ht) φ = 1 := by
  obtain ⟨φ,hφ⟩ := Binary.exists_nonzero
  obtain ⟨c,hc⟩ := Shuffle.nonzero _ hφ
  let u := push4 Binary.F c
  have h : sqr u φ ≠ 0 := by
    unfold u
    rw [← pull_sqr,Binary.pull_F Axes.dimPP]
    exact hc
  obtain ⟨w,hw,t,ht,e⟩ := HopfSurj.exists_sector ((sqr u φ)⁻¹ • u)
  refine ⟨w,hw,t,ht,φ,?_⟩
  rw [e]
  simp only [sqr,map_smul,LinearMap.smul_apply,smul_eq_mul]
  exact inv_mul_cancel₀ h
lemma local_of_hopf : LocalWitness := by
  obtain ⟨w,hw,t,ht,φ,norm⟩ := normalized
  let z := send Power.mirror w
  have hz : bd z = 0 := pushed_closed _ _ hw
  have e : pushAt 3 Power.mirror (value z hz) = value w hw := by
    unfold z
    rw [move _ _ hw,Power.mirror_twice]
  obtain ⟨s,hs,he⟩ := rep (diag ((3:ℕ) • value w hw))
  obtain ⟨a,ha⟩ := left z hz s hs (by rw [e,he])
  obtain ⟨b,hb⟩ := right s hs _ he
  let u := glue s a b
  have hu : bd u = send rim (send Van.quotient3 z) := glue_bounds _ s hs a ha b hb
  refine ⟨_,pushed_closed Van.quotient3 z hz,u,hu,Van.shell φ,pull collapse φ,?_,?_⟩
  · rw [two z hz w hw t ht φ u hu e,norm,mul_one]
  · unfold u
    rw [plane _ _ s hs a ha b hb,three w hw t ht φ s hs b hb he,norm,mul_one]
end Chiral.Join
namespace Chiral.Links
section
open Module Relative LocalForm Calibration Cap QuadraticForm
open LensTower.Cyclic
open CapHomology hiding Deck
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
def formOf (u : H4 X) : QuadraticForm ℚ (LocalForm.Dual X) :=
  LinearMap.BilinMap.toQuadraticMap ((Module.Dual.eval ℚ (H2 X)).comp (capH4 X u))
def signature (u : H4 X) : ℤ := (sigPos (formOf u) : ℤ) - sigNeg (formOf u)
lemma positive_index {A B : Type} [AddCommGroup A] [Module ℚ A] [AddCommGroup B]
    [Module ℚ B] [FiniteDimensional ℚ B] (q : QuadraticForm ℚ B) (f : A →ₗ[ℚ] B)
    (h : ∀ x, x ≠ 0 → 0 < q (f x)) : finrank ℚ A ≤ sigPos q := by
  have hf : Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    by_contra hn
    have := h x hn
    simp [hx] at this
  rw [(LinearEquiv.ofInjective f hf).finrank_eq]
  apply le_sigPos_of_posDef
  rintro ⟨_,x,rfl⟩ hn
  exact h x (by rintro rfl; simp at hn)
lemma pos_mono {A B : Type} [AddCommGroup A] [Module ℚ A] [AddCommGroup B]
    [Module ℚ B] [FiniteDimensional ℚ A] [FiniteDimensional ℚ B]
    (p : QuadraticForm ℚ A) (q : QuadraticForm ℚ B) (f : A →ₗ[ℚ] B)
    (h : ∀ x, 0 < p x → 0 < q (f x)) : sigPos p ≤ sigPos q := by
  obtain ⟨S,hs,hp⟩ := exists_finrank_eq_sigPos_and_posDef p
  rw [← hs]
  exact positive_index q (f.comp S.subtype) fun x hx => h _ (hp x hx)
lemma pull_indices [FiniteDimensional ℚ (H2 X)] [FiniteDimensional ℚ (H2 Y)]
    (f : C(Y,X)) (u : H4 X) (v : H4 Y) {d : ℚ} (hd : 0 < d) (h : push4 f v = d • u) :
    sigPos (formOf u) ≤ sigPos (formOf v) ∧ sigNeg (formOf u) ≤ sigNeg (formOf v) := by
  have scale (x : LocalForm.Dual X) : formOf v (pull f x) = d * formOf u x :=
    capH4_degree f v u d h x x
  constructor
  · apply pos_mono _ _ (pull f)
    intro x hx
    rw [scale]
    exact mul_pos hd hx
  · rw [← sigPos_neg, ← sigPos_neg]
    apply pos_mono (-(formOf u)) (-(formOf v)) (pull f)
    intro x hx
    change 0 < -(formOf u x) at hx
    change 0 < -(formOf v (pull f x))
    rw [scale,← mul_neg]
    exact mul_pos hd hx
lemma gap (R : SmoothData) {b : R.surgery.trace.W}
    (χ : FundamentalGroup R.surgery.trace.W b →* Deck) (hs : Surjective χ)
    (u : H4 (Cap.Base R)) (f : Caps →ₗ[ℚ] LocalForm.Dual (Cap.Base R))
    (t : ∀ x, x ≠ 0 → 0 < sqr u (f x))
    (v : H4 (Cap.Top R χ hs)) {degree : ℚ} (hp : 0 < degree)
    (h : push4 (projection R χ hs) v = degree • u) :
    5 ≤ signature u ∧ 8 ≤ 3 * signature u - signature v ∧ 3 * signature u - signature v ≤ 16 := by
  obtain ⟨l,r⟩ := capped_ranks R χ hs
  have := l.finite
  have := r.finite
  have six := positive_index (formOf u) f t
  rw [cap_rank] at six
  obtain ⟨plus,minus⟩ := pull_indices (projection R χ hs) u v hp h
  have a := (formOf u).sigPos_add_sigNeg_add_radical
  have b' := (formOf v).sigPos_add_sigNeg_add_radical
  rw [Subspace.dual_finrank_eq] at a b'
  have := l.rank
  have := r.rank
  unfold signature
  omega
lemma forced_gap (hm : (ChiralBand.ConvertibleBySingleSmoothing (ChiralBand.torusKnot 9) (ChiralBand.torusKnot (-9)))) :
    ∃ (R : SmoothData) (b : R.surgery.trace.W)
      (χ : FundamentalGroup R.surgery.trace.W b →* Deck) (hs : Surjective χ)
      (u : H4 (Cap.Base R)),
      letI := Principal.action R χ hs
      let v := transfer4 R χ hs u
      CompactSpace (Cap.Base R) ∧ T2Space (Cap.Base R) ∧
      CompactSpace (Cap.Top R χ hs) ∧ T2Space (Cap.Top R χ hs) ∧
      IsQuotientCoveringMap (projection R χ hs) Deck ∧
      (∀ x, card (projection R χ hs ⁻¹' {x}) = 3) ∧
      (∀ j, push4 (basePinch R j) u = push4 (basePinch R 0) u) ∧
      push4 (projection R χ hs) v = (3 : ℚ) • u ∧
      5 ≤ signature u ∧ 8 ≤ 3 * signature u - signature v ∧ 3 * signature u - signature v ≤ 16 := by
  obtain ⟨R,b,χ,hs⟩ := order_three hm
  obtain ⟨u,d,e,t⟩ := ShellRep.oriented R Join.local_of_hopf
  have h := push4_transfer4 R χ hs u
  exact ⟨R,b,χ,hs,u,Cap.baseCompact R,Cap.baseHaus R,Cap.totalCompact R χ hs,
    Cap.totalHaus R χ hs,
    Principal.principal R χ hs,Cap.degree R χ hs,e,h,
    gap R χ hs u d t _ (by norm_num : (0:ℚ) < 3) h⟩
end
section
open FreePlug LensTower Set
def forgetRoot (z : Shell) : S3 × I := (z.val.1,z.val.2.1)
lemma root_cont : Continuous forgetRoot := by unfold forgetRoot; fun_prop
lemma root_onto : Surjective forgetRoot := by
  rintro ⟨x,t⟩
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (rhs x t) (by decide : 0 < 3)
  exact ⟨⟨(x,t,z),hz⟩,rfl⟩
open Chiral.Pinch (sheet)
lemma root_open : IsOpenMap forgetRoot := by
  intro U hU
  have q := root_cont.isClosedMap.isQuotientMap root_cont root_onto
  apply q.isCoinducing.isOpen_preimage.mp
  have e : forgetRoot ⁻¹' (forgetRoot '' U) = ⋃ h : H, sheet h ⁻¹' U := by
    ext z
    constructor
    · rintro ⟨w,hw,eq⟩
      have l : w.val.1 = z.val.1 := congrArg (fun x : S3 × I => x.1) eq
      have t : w.val.2.1 = z.val.2.1 := congrArg (fun x : S3 × I => x.2) eq
      have hz : w.val.2.2 ^ 3 = z.val.2.2 ^ 3 := by rw [w.prop,z.prop,l,t]
      obtain ⟨h,hh⟩ := cube_ratio _ _ hz
      have he : sheet h z = w := Subtype.ext (Prod.ext l.symm (Prod.ext t.symm hh.symm))
      exact mem_iUnion.mpr ⟨h,show sheet h z ∈ U by rw [he]; exact hw⟩
    · intro hz
      obtain ⟨h,hh⟩ := mem_iUnion.mp hz
      exact ⟨sheet h z,hh,rfl⟩
  rw [e]
  exact isOpen_iUnion fun h => hU.preimage (sheet h).continuous
lemma shell_connected : ConnectedSpace Shell := by
  let x : S3 := ⟨!₂[(1 : ℂ),0], (Puncture.sphere_iff _).mpr (by
    change ‖(1 : ℂ)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 = 1
    norm_num)⟩
  let z : Shell := ⟨(x,1,0),by
    change (0:ℂ)^3 = rhs x 1
    simp [rhs,x]⟩
  have unique (w : Shell) (e : forgetRoot w = forgetRoot z) : w = z := by
    have l : w.val.1 = x := congrArg Prod.fst e
    have t : w.val.2.1 = 1 := congrArg Prod.snd e
    have c := w.prop
    change w.val.2.2^3 = rhs w.val.1 w.val.2.1 at c
    simp [l,t,rhs,x] at c
    exact Subtype.ext (Prod.ext l (Prod.ext t c))
  have hit (U : Set Shell) (h : IsClopen U) (hn : U.Nonempty) : z ∈ U := by
    have hc : IsClopen (forgetRoot '' U) := ⟨root_cont.isClosedMap _ h.1,root_open _ h.2⟩
    have hz : forgetRoot z ∈ forgetRoot '' U := hc.eq_univ (hn.image _) ▸ mem_univ _
    obtain ⟨w,hw,e⟩ := hz
    exact unique w e ▸ hw
  refine connectedSpace_iff_clopen.mpr ⟨⟨z⟩,?_⟩
  intro U h
  rcases U.eq_empty_or_nonempty with he|hn
  · exact .inl he
  refine .inr (eq_univ_of_forall fun w => ?_)
  by_contra hw
  exact hit Uᶜ h.compl ⟨w,hw⟩ (hit U h hn)
end
section
open FreePlug LensTower DoubleCyl
lemma cylinder_connected {L W A : Type} [TopologicalSpace L] [TopologicalSpace W]
    [TopologicalSpace A] [ConnectedSpace W] (f : C(L,W)) (g : C(L,A))
    (meet : ∀ k : A → Bool, Continuous k → ∀ a, ∃ l, k a = k (g l)) :
    ConnectedSpace (D f g) := by
  obtain ⟨w⟩ := (inferInstance : Nonempty W)
  suffices PreconnectedSpace (D f g) by
    exact { toPreconnectedSpace := this, toNonempty := ⟨left f g w⟩ }
  apply preconnectedSpace_of_forall_constant
  intro h hh x y
  have lo : ∀ u, h (left f g u) = h (left f g w) :=
    fun u => ((IsLocallyConstant.iff_continuous _).mpr
      (hh.comp (left_cont f g))).apply_eq_of_preconnectedSpace u w
  have along (l : L) (t : I) : h (mid f g (l,t)) = h (left f g w) := by
    have e : Continuous fun r : I => h (mid f g (l,r)) :=
      hh.comp ((mid_cont f g).comp (continuous_const.prodMk continuous_id))
    have k := ((IsLocallyConstant.iff_continuous _).mpr e).apply_eq_of_preconnectedSpace t 0
    change h (mid f g (l,t)) = h (mid f g (l,0)) at k
    rw [k,mid_zero,lo]
  have hi (a : A) : h (right f g a) = h (left f g w) := by
    obtain ⟨l,hl⟩ := meet _ (hh.comp (right_cont f g)) a
    exact hl.trans (by simpa only [mid_one,Function.comp_apply] using along l 1)
  have full (z : D f g) : h z = h (left f g w) := by
    apply DoubleCyl.cases f g z lo hi
    intro l t
    rw [← mid_center]
    exact along l t.val
  exact (full x).trans (full y).symm
lemma upper_connected : ConnectedSpace Upper := by
  have := shell_connected
  have := PlanePatch.connected
  apply cylinder_connected
  intro k hk a
  obtain ⟨x⟩ := (inferInstance : Nonempty S3)
  exact ⟨(0,x), ((IsLocallyConstant.iff_continuous _).mpr hk).apply_eq_of_preconnectedSpace _ _⟩
open Cap LensTower.Cyclic
lemma top_connected (R : SmoothData) {b : R.surgery.trace.W}
    (χ : FundamentalGroup R.surgery.trace.W b →* Deck) (hs : Surjective χ) :
    ConnectedSpace (Cap.Top R χ hs) := by
  have := upper_connected
  have := Cyclic.pathConnected χ hs
  apply cylinder_connected
  intro k hk
  rintro ⟨j,a⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty L3)
  have e : Continuous fun v : Upper => k (j,v) := hk.comp (continuous_const.prodMk continuous_id)
  exact ⟨(j,x), ((IsLocallyConstant.iff_continuous _).mpr e).apply_eq_of_preconnectedSpace a (rim x)⟩
end
section
open Relative Cap LensTower.Cyclic
def ManifoldStep : Prop :=
  ∀ R : SmoothData, Nonempty (ChartedSpace Cap.Model (Cap.Base R))
lemma signature_zero (X : Type) [TopologicalSpace X] : signature (0 : H4 X) = 0 := by
  have eq : formOf (0 : H4 X) = 0 := by
    ext x
    change x (capH4 X 0 x) = 0
    simp
  unfold signature
  rw [eq,← sigPos_neg,neg_zero,sub_self]
end
end Chiral.Links
namespace Chiral.Joint
section
open Set DoubleCyl
variable {L W A : Type} [TopologicalSpace L] [TopologicalSpace W] [TopologicalSpace A]
  {f : C(L,W)} {g : C(L,A)}
section
structure Sleeve (f : C(L,W)) where
  map : C(L × I,W)
  injective : Injective map
  zero : ∀ l, map (l,0) = f l
  opened : IsOpen {w | ∃ l t, t ≠ 1 ∧ map (l,t) = w}
variable (c : Sleeve f) (d : Sleeve g)
def strip (x : L × ℝ) : D f g :=
  if x.2 ≤ 0 then left f g (c.map (x.1,projIcc 0 1 zero_le_one (-x.2)))
  else if x.2 ≤ 1 then mid f g (x.1,projIcc 0 1 zero_le_one x.2)
  else right f g (d.map (x.1,projIcc 0 1 zero_le_one (x.2 - 1)))
lemma strip_cont : Continuous (strip c d) := by
  have hc := continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)
  have h : Continuous fun x : L × ℝ =>
      if x.2 ≤ 1 then mid f g (x.1,projIcc 0 1 zero_le_one x.2)
      else right f g (d.map (x.1,projIcc 0 1 zero_le_one (x.2 - 1))) := by
    refine continuous_if_le continuous_snd continuous_const
      ((mid_cont f g).comp (continuous_fst.prodMk (hc.comp continuous_snd))).continuousOn
      ((right_cont f g).comp (d.map.continuous.comp (continuous_fst.prodMk
        (hc.comp (continuous_snd.sub continuous_const))))).continuousOn ?_
    intro x e
    rw [e,sub_self,show projIcc (0 : ℝ) 1 zero_le_one 1 = (1 : I) from
      projIcc_val zero_le_one (1 : I),show projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : I) from
      projIcc_val zero_le_one (0 : I),mid_one,d.zero]
  refine continuous_if_le continuous_snd continuous_const
    ((left_cont f g).comp (c.map.continuous.comp (continuous_fst.prodMk
      (hc.comp continuous_snd.neg)))).continuousOn h.continuousOn ?_
  intro x e
  rw [e,neg_zero,ite_eq_left zero_le_one,show projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : I) from
    projIcc_val zero_le_one (0 : I),mid_zero,c.zero]
lemma strip_left (l : L) (t : I) : strip c d (l,-t.val) = left f g (c.map (l,t)) := by
  simp only [strip,ite_eq_left (neg_nonpos.mpr t.prop.1),neg_neg,projIcc_val]
lemma strip_right (l : L) (t : I) : strip c d (l,1+t.val) = right f g (d.map (l,t)) := by
  have ht := t.prop.1
  by_cases h : t = 0
  · subst t
    simp only [strip,show (0 : I).val = (0 : ℝ) from rfl,add_zero,ite_eq_right (not_le.mpr zero_lt_one),
      ite_eq_left le_rfl,d.zero]
    rw [show projIcc (0 : ℝ) 1 zero_le_one 1 = (1 : I) from projIcc_val zero_le_one (1 : I),
      mid_one]
  have hp := lt_of_le_of_ne ht (fun e => h (Subtype.ext e.symm))
  simp only [strip,ite_eq_right (show ¬ 1+t.val ≤ 0 by linarith),
    ite_eq_right (show ¬ 1+t.val ≤ 1 by linarith),add_sub_cancel_left,projIcc_val]
lemma strip_mid (l : L) (t : I) : strip c d (l,t.val) = mid f g (l,t) := by
  by_cases h : t = 0
  · subst t
    simpa only [show (0 : I).val = (0 : ℝ) from rfl,neg_zero,c.zero,mid_zero] using strip_left c d l 0
  have hp := lt_of_le_of_ne t.prop.1 (fun e => h (Subtype.ext e.symm))
  simp only [strip,ite_eq_right hp.not_ge,ite_eq_left t.prop.2,projIcc_val]
lemma strip_cases {P : L × ℝ → D f g → Prop}
    (hl : ∀ l (t : I), P (l,-t.val) (left f g (c.map (l,t))))
    (hr : ∀ l (t : I), P (l,1+t.val) (right f g (d.map (l,t))))
    (hm : ∀ l (t : J), P (l,t.val.val) (center f g l t))
    (l : L) (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 2) : P (l,x) (strip c d (l,x)) := by
  rcases le_or_gt x 0 with h|h
  · let t : I := ⟨-x,neg_nonneg.mpr h,by linarith [hx.1]⟩
    have e := hl l t
    rw [← strip_left c d] at e
    simpa only [t,neg_neg] using e
  rcases le_or_gt 1 x with u|u
  · let t : I := ⟨x-1,sub_nonneg.mpr u,by linarith [hx.2]⟩
    have e := hr l t
    rw [← strip_right c d] at e
    simpa only [t,add_sub_cancel] using e
  let t : J := ⟨⟨x,h.le,u.le⟩,h,u⟩
  exact (show strip c d (l,x) = center f g l t from
    (strip_mid c d l t.val).trans (mid_center f g l t)).symm ▸ hm l t
lemma strip_inj {l k : L} {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 2) (hy : y ∈ Icc (-1 : ℝ) 2)
    (e : strip c d (l,x) = strip c d (k,y)) : (l,x) = (k,y) := by
  let : Nonempty (L × I) := ⟨(l,0)⟩
  let decode : D f g → L × ℝ := Sum.elim
    (fun w => ((Function.invFun c.map w).1,-(Function.invFun c.map w).2.val))
    (Sum.elim (fun a => ((Function.invFun d.map a).1,1+(Function.invFun d.map a).2.val))
      (fun p => (p.1,p.2.val.val)))
  have read (i : L) (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 2) :
      decode (strip c d (i,t)) = (i,t) := by
    apply strip_cases c d (P := fun z q => decode q = z) _ _ _ i t ht
    · intro j s
      simp [decode,left,Function.leftInverse_invFun c.injective _]
    · intro j s
      simp [decode,right,Function.leftInverse_invFun d.injective _]
    · exact fun _ _ => rfl
  exact (read l x hx).symm.trans ((congrArg decode e).trans (read k y hy))
end
section
variable (c : Sleeve f) (d : Sleeve g)
abbrev Depth := ↥(Ioo (-1 : ℝ) 2)
def bridge (z : L × Depth) : D f g := strip c d (z.1,z.2.val)
lemma bridge_mid (l : L) (t : I) : mid f g (l,t) ∈ range (bridge c d) :=
  ⟨(l,⟨t.val,by constructor <;> linarith [t.prop.1,t.prop.2]⟩),strip_mid c d l t⟩
lemma bridge_cases (p : D f g) (h : p ∈ range (bridge c d)) :
    (∃ l t, t ≠ 1 ∧ left f g (c.map (l,t)) = p) ∨
    (∃ l t, t ≠ 1 ∧ right f g (d.map (l,t)) = p) ∨
    (∃ l t, center f g l t = p) := by
  obtain ⟨⟨l,x⟩,rfl⟩ := h
  refine strip_cases c d (P := fun z q => z.2 ∈ Ioo (-1 : ℝ) 2 →
    (∃ i t, t ≠ 1 ∧ left f g (c.map (i,t)) = q) ∨
    (∃ i t, t ≠ 1 ∧ right f g (d.map (i,t)) = q) ∨
    (∃ i t, center f g i t = q)) ?_ ?_ ?_ l x.val (Ioo_subset_Icc_self x.prop) x.prop
  · intro i t ht
    refine Or.inl ⟨i,t,?_,rfl⟩
    rintro rfl
    exact lt_irrefl (-1 : ℝ) ht.1
  · intro i t ht
    refine Or.inr (Or.inl ⟨i,t,?_,rfl⟩)
    rintro rfl
    exact (by norm_num : ¬ (1 : ℝ) + 1 < 2) ht.2
  · exact fun i t _ => Or.inr (Or.inr ⟨i,t,rfl⟩)
lemma bridge_open : IsOpen (range (bridge c d)) := by
  rw [open_iff]
  refine ⟨?_,?_,?_⟩
  · convert c.opened using 1
    ext w
    constructor
    · intro h
      rcases bridge_cases c d _ h with ⟨l,t,ht,e⟩|⟨_,_,_,e⟩|⟨_,_,e⟩
      · exact ⟨l,t,ht,Sum.inl.inj e⟩
      · exact nomatch e
      · exact nomatch e
    · rintro ⟨l,t,ht,rfl⟩
      have u := lt_of_le_of_ne t.prop.2 (fun e => ht (Subtype.ext e))
      exact ⟨(l,⟨-t.val,by constructor <;> linarith [t.prop.1]⟩),strip_left c d l t⟩
  · convert d.opened using 1
    ext a
    constructor
    · intro h
      rcases bridge_cases c d _ h with ⟨_,_,_,e⟩|⟨l,t,ht,e⟩|⟨_,_,e⟩
      · exact nomatch e
      · exact ⟨l,t,ht,Sum.inl.inj (Sum.inr.inj e)⟩
      · exact nomatch e
    · rintro ⟨l,t,ht,rfl⟩
      have u := lt_of_le_of_ne t.prop.2 (fun e => ht (Subtype.ext e))
      exact ⟨(l,⟨1+t.val,by constructor <;> linarith [t.prop.1]⟩),strip_right c d l t⟩
  · rw [show mid f g ⁻¹' range (bridge c d) = univ from
      eq_univ_of_forall fun z => bridge_mid c d z.1 z.2]
    exact isOpen_univ
lemma bridge_embedding [CompactSpace L] [T2Space W] [T2Space A] :
    IsOpenEmbedding (bridge c d) := by
  have inj : Injective f := by
    intro a b e
    rw [← c.zero,← c.zero] at e
    exact (Prod.mk.inj (c.injective e)).1
  have : T2Space L := (f.continuous.isClosedEmbedding inj).isEmbedding.t2Space
  let K := ↥(Icc (-1 : ℝ) 2)
  let big : L × K → D f g := fun z => strip c d (z.1,z.2.val)
  have hc : Continuous big :=
    (strip_cont c d).comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  have hi : Injective big := by
    rintro ⟨l,x⟩ ⟨k,y⟩ e
    obtain ⟨u,v⟩ := Prod.mk.inj (strip_inj c d x.prop y.prop (l := l) (k := k) e)
    exact Prod.ext u (Subtype.ext v)
  let j : Depth → K := fun x => ⟨x.val,Ioo_subset_Icc_self x.prop⟩
  have hj : IsEmbedding j :=
    IsEmbedding.of_comp (continuous_subtypeVal.subtype_mk _) continuous_subtypeVal
      IsEmbedding.subtypeVal
  exact ⟨(hc.isClosedEmbedding hi).isEmbedding.comp (IsEmbedding.id.prodMap hj),bridge_open c d⟩
end
abbrev Model3 := EuclideanSpace ℝ (Fin 3)
def HasChart {X : Type} [TopologicalSpace X] (x : X) : Prop :=
  ∃ e : OpenPartialHomeomorph X Cap.Model, x ∈ e.source
lemma chart_down {j : W → A} (hj : IsLocalHomeomorph j)
    {w : W} (hw : HasChart w) : HasChart (j w) := by
  obtain ⟨e,hs,eq⟩ := hj w
  obtain ⟨b,h⟩ := hw
  rw [eq]
  refine ⟨e.symm.trans b,e.map_source hs,?_⟩
  exact show e.symm (e w) ∈ b.source from (e.left_inv hs).symm ▸ h
lemma chart_up {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B} (hf : IsOpenEmbedding f) (a : A) (h : HasChart (f a)) : HasChart a := by
  let : Nonempty A := ⟨a⟩
  obtain ⟨e,he⟩ := h
  exact ⟨(hf.toOpenPartialHomeomorph _).trans e,mem_univ _,he⟩
lemma chart_part {s : Set W} (hs : IsOpen s) {w : W} (hw : w ∈ s) (h : HasChart w) :
    HasChart (⟨w,hw⟩ : ↥s) := by
  exact chart_up hs.isOpenEmbedding_subtypeVal ⟨w,hw⟩ h
lemma charts_of_local (h : ∀ w : W, HasChart w) : Nonempty (ChartedSpace Cap.Model W) :=
  ⟨{ atlas := univ
     chartAt := fun w => (h w).choose
     mem_chart_source := fun w => (h w).choose_spec
     chart_mem_atlas := fun _ => Set.mem_univ _ }⟩
lemma product_charts [ChartedSpace Model3 L] {j : W → ℝ} (inc : IsOpenEmbedding j)
    (z : L × W) : HasChart z := by
  let e : Cap.Model ≃L[ℝ] (Model3 × ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Model3,Cap.Model,finrank_prod])
  let : ChartedSpace Cap.Model (Model3 × ℝ) := e.toHomeomorph.chartedSpace
  let charts : ChartedSpace (Model3 × ℝ) (L × ℝ) := prodChartedSpace Model3 L ℝ ℝ
  let atlas4 := ChartedSpace.comp Cap.Model (Model3 × ℝ) (L × ℝ)
  let local4 := Cap.liftCharts ((IsOpenEmbedding.id (X := L)).prodMap inc).isLocalHomeomorph
  exact ⟨chartAt Cap.Model z,mem_chart_source _ _⟩
def away (f : C(L,W)) := (range f)ᶜ
lemma left_open (g : C(L,A)) (s : Set W) (hs : IsOpen s) (h : s ⊆ away f) :
    IsOpen (left f g '' s) := by
  have he : mid f g ⁻¹' (left f g '' s) = ∅ := by
    ext p
    simp only [mem_preimage,mem_image,mid,notMem_empty,iff_false]
    split_ifs <;> simp [left,right,DoubleCyl.center,D]
    exact fun hx => h hx ⟨_,rfl⟩
  rw [open_iff,he,show left f g ⁻¹' (left f g '' s) = s by
    ext; simp only [mem_preimage,mem_image]; simp [left,D],
    show right f g ⁻¹' (left f g '' s) = ∅ by
      ext; simp only [mem_preimage,mem_image]; simp [left,right,D]]
  exact ⟨hs,isOpen_empty,isOpen_empty⟩
lemma right_open (f : C(L,W)) (s : Set A) (hs : IsOpen s) (h : s ⊆ away g) :
    IsOpen (right f g '' s) := by
  have he : mid f g ⁻¹' (right f g '' s) = ∅ := by
    ext p
    simp only [mem_preimage,mem_image,mid,notMem_empty,iff_false]
    split_ifs <;> simp [left,right,DoubleCyl.center,D]
    exact fun hx => h hx ⟨_,rfl⟩
  rw [open_iff,he,show right f g ⁻¹' (right f g '' s) = s by
    ext; simp only [mem_preimage,mem_image]; simp [right,D],
    show left f g ⁻¹' (right f g '' s) = ∅ by
      ext; simp only [mem_preimage,mem_image]; simp [left,right,D]]
  exact ⟨isOpen_empty,hs,isOpen_empty⟩
lemma pieces [CompactSpace L] [T2Space W] [T2Space A] [ChartedSpace Model3 L]
    (c : Sleeve f) (d : Sleeve g)
    (P : D f g → Prop)
    (hw : ∀ w ∈ away f, P (left f g w) → HasChart w)
    (ha : ∀ a ∈ away g, P (right f g a) → HasChart a)
    (p : D f g) : P p → HasChart p := by
  have ow := (isCompact_range f.continuous).isClosed.isOpen_compl
  have oa := (isCompact_range g.continuous).isClosed.isOpen_compl
  have le : IsOpenEmbedding (left f g ∘ (Subtype.val : ↥(away f) → W)) := by
    apply IsOpenEmbedding.of_continuous_injective_isOpenMap
      ((left_cont f g).comp continuous_subtypeVal) (fun _ _ e => Subtype.ext (Sum.inl.inj e))
    intro s hs
    rw [image_comp]
    exact left_open g _ (ow.isOpenMap_subtypeVal _ hs) (by rintro _ ⟨w,_,rfl⟩; exact w.prop)
  have re : IsOpenEmbedding (right f g ∘ (Subtype.val : ↥(away g) → A)) := by
    apply IsOpenEmbedding.of_continuous_injective_isOpenMap
      ((right_cont f g).comp continuous_subtypeVal)
      (fun _ _ e => Subtype.ext (Sum.inl.inj (Sum.inr.inj e)))
    intro s hs
    rw [image_comp]
    exact right_open f _ (oa.isOpenMap_subtypeVal _ hs) (by rintro _ ⟨a,_,rfl⟩; exact a.prop)
  have seam (l : L) (t : I) : HasChart (mid f g (l,t)) := by
    obtain ⟨z,hz⟩ := bridge_mid c d l t
    rw [← hz]
    exact chart_down (bridge_embedding c d).isLocalHomeomorph (product_charts
      (show IsOpenEmbedding (Subtype.val : Depth → ℝ) from isOpen_Ioo.isOpenEmbedding_subtypeVal) z)
  apply DoubleCyl.cases f g p
  · intro w hp
    by_cases h : w ∈ range f
    · obtain ⟨l,rfl⟩ := h
      simpa only [mid_zero] using seam l 0
    exact chart_down le.isLocalHomeomorph (chart_part ow h (hw w h hp))
  · intro a hp
    by_cases h : a ∈ range g
    · obtain ⟨l,rfl⟩ := h
      simpa only [mid_one] using seam l 1
    exact chart_down re.isLocalHomeomorph (chart_part oa h (ha a h hp))
  · exact fun l t _ => (mid_center f g l t) ▸ seam l t.val
end
end Chiral.Joint
namespace FreePlug
open LensTower Metric
lemma face_main (i : Fin 3) (x : S3) : faceVec i x i = 2 := by
  fin_cases i <;> rfl
lemma face_first (i : Fin 3) (x : S3) : faceVec i x (i+1) = x.val 0 := by
  fin_cases i <;> rfl
lemma face_second (i : Fin 3) (x : S3) : faceVec i x (i+2) = x.val 1 := by
  fin_cases i <;> rfl
lemma only_face (i : Fin 3) (x : S3) (j : Fin 3) (h : ‖faceVec i x j‖ = 2) : j = i := by
  have b (k : Fin 2) : ‖x.val k‖ ≤ 1 := (PiLp.norm_apply_le x.val k).trans_eq
    (mem_sphere_zero_iff_norm.mp x.prop)
  have t : j = i ∨ j = i + 1 ∨ j = i + 2 := by fin_cases i <;> fin_cases j <;> decide
  rcases t with e | rfl | rfl
  · exact e
  · rw [face_first] at h
    linarith [b 0]
  · rw [face_second] at h
    linarith [b 1]
lemma face_seams_inj : Injective (seams face) := by
  intro a b e
  change Fin 3 × S3 at a b
  rcases a with ⟨i,x⟩
  rcases b with ⟨j,y⟩
  obtain ⟨u,hu⟩ := (qeq (faceRep i x) (faceRep j y)).mp e
  have h (k : Fin 3) : (u : ℂ) * faceVec j y k = faceVec i x k :=
    congrFun (congrArg Subtype.val hu) k
  have eq : j = i := only_face i x j (by rw [← h,face_main,norm_mul,u.norm_coe]; norm_num)
  subst j
  have c : (u : ℂ) = 1 := by
    apply mul_right_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
    simpa only [face_main,one_mul] using h i
  refine Prod.ext rfl (s3_eq ?_ ?_)
  · simpa only [face_first,c,one_mul] using (h (i+1)).symm
  · simpa only [face_second,c,one_mul] using (h (i+2)).symm
lemma normalize_face (v : Frame) (i : Fin 3) (h : ‖v.val i‖ = 2) :
    ∃ w : Frame, q w = q v ∧ w.val i = 2 := by
  have ha : ‖conj (v.val i) / 2‖ = 1 := by rw [norm_div,Complex.norm_conj,h]; norm_num
  let u : Circle := ⟨conj (v.val i) / 2,mem_sphere_zero_iff_norm.mpr ha⟩
  refine ⟨phase u v,(qeq _ _).mpr ⟨u,rfl⟩,?_⟩
  change conj (v.val i) / 2 * v.val i = 2
  rw [div_mul_eq_mul_div,mul_comm,mul_conj,normSq_eq_norm_sq,h]
  norm_num
lemma face_range (v : Frame) (i : Fin 3) : q v ∈ Set.range (face i) ↔ ‖v.val i‖ = 2 := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨u,hu⟩ := (qeq v (faceRep i x)).mp hx.symm
    have e : (u : ℂ) * faceVec i x i = v.val i := congrFun (congrArg Subtype.val hu) i
    rw [← e,face_main,norm_mul,u.norm_coe]; norm_num
  · intro h
    obtain ⟨w,hw,e⟩ := normalize_face v i h
    have s := ((frame_iff _).mp w.prop).2
    rw [Fin.sum_univ_three] at s
    have a : ‖w.val i‖ ^ 2 = 4 := by rw [e]; norm_num
    have b : ‖w.val (i+1)‖ ^ 2 + ‖w.val (i+2)‖ ^ 2 = 1 := by
      fin_cases i
      · change ‖w.val 0‖ ^ 2 = 4 at a
        change ‖w.val 1‖ ^ 2 + ‖w.val 2‖ ^ 2 = 1
        linarith
      · change ‖w.val 1‖ ^ 2 = 4 at a
        change ‖w.val 2‖ ^ 2 + ‖w.val 0‖ ^ 2 = 1
        linarith
      · change ‖w.val 2‖ ^ 2 = 4 at a
        change ‖w.val 0‖ ^ 2 + ‖w.val 1‖ ^ 2 = 1
        linarith
    let x : S3 := ⟨!₂[w.val (i+1),w.val (i+2)],(Puncture.sphere_iff _).mpr b⟩
    have he : faceRep i x = w := by
      apply Subtype.ext
      funext j
      change faceVec i x j = _
      have t : j = i ∨ j = i + 1 ∨ j = i + 2 := by fin_cases i <;> fin_cases j <;> decide
      rcases t with rfl | rfl | rfl
      · exact (face_main _ _).trans e.symm
      · exact face_first i x
      · exact face_second i x
    exact ⟨x,(congrArg q he).trans hw⟩
lemma face_seams_range (v : Frame) : q v ∈ Set.range (seams face) ↔
    ∃ i : Fin 3, ‖v.val i‖ = 2 := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x.1,(face_range v x.1).mp ⟨x.2,hx⟩⟩
  · rintro ⟨i,hi⟩
    obtain ⟨x,hx⟩ := (face_range v i).mpr hi
    exact ⟨(i,x),hx⟩
end FreePlug
namespace Chiral.Joint
section
open Set PlanePatch FreePlug
def strictBag : Set Pair := {w | 1 < ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 ∧ ‖w.1‖ < 2 ∧
  2 * ‖w.1‖ ^ 2 + 3 * ‖w.2‖ ^ 2 < 10}
lemma strict_open : IsOpen strictBag := by
  change IsOpen ({w : Pair | 1 < ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2} ∩
    ({w : Pair | ‖w.1‖ < 2} ∩ {w : Pair | 2 * ‖w.1‖ ^ 2 + 3 * ‖w.2‖ ^ 2 < 10}))
  refine IsOpen.inter (isOpen_lt continuous_const ?_) (IsOpen.inter
    (isOpen_lt continuous_fst.norm continuous_const) (isOpen_lt ?_ continuous_const)) <;> fun_prop
lemma strict_sub : strictBag ⊆ Bag false :=
  fun _ h => ⟨h.1.le,h.2.1.le,h.2.2,by simp⟩
lemma patch_embed (i : Bool) :
    IsOpenEmbedding ((Subtype.val : ↥(region i false) → FreePlug.Plane) ∘ chart i false) := by
  have hr : IsOpen (region i false) := by simpa [region] using patch_open i
  exact hr.isOpenEmbedding_subtypeVal.comp (chart i false).isOpenEmbedding
lemma strict_of_away (i : Bool) (w : ↥(Bag false))
    (h : q (point i false w) ∈ away (seams face)) : w.val ∈ strictBag := by
  have bound (k : Fin 3) : ‖lift i w.val k‖ < 2 := by
    refine lt_of_le_of_ne (((frame_iff _).mp (point i false w).prop).1 k) ?_
    exact fun e => h ((face_seams_range _).mpr ⟨k,e⟩)
  have a := bound (lead i)
  have b := bound 0
  rw [lift_zero] at b
  exact ⟨by nlinarith [lead_norm i false w,norm_nonneg (lift i w.val (lead i))],
    b,w.prop.2.2.1⟩
lemma strict_chart (x : ↥strictBag) : HasChart x := by
  let e : Cap.Model ≃L[ℝ] Pair := ContinuousLinearEquiv.ofFinrankEq (by
    simp [Cap.Model,Pair,finrank_prod,Complex.finrank_real_complex])
  let : ChartedSpace Cap.Model Pair := e.toHomeomorph.chartedSpace
  exact chart_part strict_open x.prop ⟨chartAt Cap.Model x.val,mem_chart_source _ _⟩
lemma strict_forward (i : Bool) (w : ↥(Bag false)) (h : w.val ∈ strictBag) :
    HasChart (q (point i false w)) := by
  have j := IsOpenEmbedding.inclusion strict_sub (strict_open.preimage continuous_subtypeVal)
  have hc := chart_down j.isLocalHomeomorph (strict_chart ⟨w.val,h⟩)
  change HasChart (((Subtype.val : ↥(region i false) → FreePlug.Plane) ∘ chart i false) w)
  exact chart_down (patch_embed i).isLocalHomeomorph hc
lemma planeChart (p : FreePlug.Plane) (hp : p ∈ away (seams face)) : HasChart p := by
  have cover : ∃ i, p ∈ region i false := by
    have h : p ∈ patch false ∪ patch true := patch_cover.symm ▸ mem_univ p
    rcases h with h|h
    · exact ⟨false,h,by simp⟩
    · exact ⟨true,h,by simp⟩
  obtain ⟨i,hi⟩ := cover
  obtain ⟨w,hw⟩ := (chart i false).surjective ⟨p,hi⟩
  have eq : q (point i false w) = p := congrArg Subtype.val hw
  have h := strict_of_away i w (eq.symm ▸ hp)
  rw [← eq]
  exact strict_forward i w h
end
section
open Set LensTower GlueCover Cap CapHomology.RealHandle
variable {W : Type} [TopologicalSpace W] (B : Adjunction W L9 1)
lemma end_open (a : I) : IsOpen (B.collar '' {z | z.2 < a}) := by
  rw [← B.quotient.isOpen_preimage,isOpen_sum_iff]
  change IsOpen (B.collar ⁻¹' (B.collar '' {z | z.2 < a})) ∧
    IsOpen (B.handle ⁻¹' (B.collar '' {z | z.2 < a}))
  rw [preimage_image_eq _ B.embedded]
  refine ⟨isOpen_lt continuous_snd continuous_const,?_⟩
  rw [show B.handle ⁻¹' (B.collar '' {z | z.2 < a}) = ∅ by
    apply eq_empty_of_forall_notMem
    rintro ⟨z,t⟩ ⟨p,hp,e⟩
    have h : p.2 = 1 := congrArg Prod.snd ((B.seam _ z t).mp e).1
    exact (not_lt.mpr unitInterval.le_one') (show (1 : I) < a from h ▸ hp)]
  exact isOpen_empty
lemma scaled_times {a : I} (ha : 0 < a) (t : I) :
    (∃ s : I, s ≠ 1 ∧ a * s = t) ↔ t < a := by
  constructor
  · rintro ⟨s,hs,rfl⟩
    have u := lt_of_le_of_ne s.prop.2 (fun e => hs (Subtype.ext e))
    exact show a.val * s.val < a.val from by
      simpa only [mul_one] using mul_lt_mul_of_pos_left u (show 0 < a.val from ha)
  · intro h
    have u := (div_lt_one (show 0 < a.val from ha)).mpr h
    let s : I := ⟨t.val / a.val,div_nonneg t.prop.1 a.prop.1,u.le⟩
    exact ⟨s,(show s < 1 from u).ne,Subtype.ext (mul_div_cancel₀ _ (show 0 < a.val from ha).ne')⟩
def shortEnd (a : I) (ha : 0 < a) : Sleeve B.incoming where
  map := ⟨fun z => B.collar (z.1,a*z.2),by fun_prop⟩
  injective := by
    rintro ⟨x,s⟩ ⟨y,t⟩ e
    obtain ⟨p,q⟩ := Prod.mk.inj (B.embedded e)
    exact Prod.ext p (Subtype.ext (mul_left_cancel₀ (show 0 < a.val from ha).ne'
      (show a.val * s.val = a.val * t.val from congrArg Subtype.val q)))
  zero := by
    intro x
    change B.collar (x,a*0) = B.collar (x,0)
    rw [mul_zero]
  opened := by
    convert end_open B a using 1
    ext w
    constructor
    · rintro ⟨x,t,ht,rfl⟩
      exact ⟨(x,a*t),(scaled_times ha _).mp ⟨t,ht,rfl⟩,rfl⟩
    · rintro ⟨⟨x,t⟩,ht,rfl⟩
      obtain ⟨s,hs,rfl⟩ := (scaled_times ha t).mpr ht
      exact ⟨x,s,hs,rfl⟩
lemma short_inside {U : Set W} (hu : IsOpen U) (h : range B.incoming ⊆ U) :
    ∃ c : Sleeve B.incoming, range c.map ⊆ U := by
  have h0 : (univ : Set L9) ×ˢ ({0} : Set I) ⊆ B.collar ⁻¹' U := by
    rintro ⟨x,t⟩ ⟨_,ht⟩
    change t = 0 at ht
    subst t
    exact h ⟨x,rfl⟩
  obtain ⟨u,v,_,hv,hu',hv',e⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    (hu.preimage B.collar.continuous) h0
  obtain ⟨b,hb,hs⟩ := exists_Ico_subset_of_mem_nhds'
    (hv.mem_nhds (hv' (mem_singleton (0 : I)))) zero_lt_one
  obtain ⟨a,ha,hab⟩ := exists_between hb.1
  refine ⟨shortEnd B a ha,?_⟩
  rintro _ ⟨⟨x,t⟩,rfl⟩
  exact e (show (x,a*t) ∈ u ×ˢ v from ⟨hu' (mem_univ _),
    hs ⟨unitInterval.nonneg',unitInterval.mul_le_left.trans_lt hab⟩⟩)
variable {L : Type} [TopologicalSpace L] {f : Fin 2 → C(L,W)}
def combine (c : ∀ i, Sleeve (f i))
    (h : Disjoint (range (c 0).map) (range (c 1).map)) : Sleeve (both f) where
  map := ⟨fun z => (c z.1.1).map (z.1.2,z.2),
    (both (fun i => (c i).map)).continuous.comp (Homeomorph.prodAssoc (Fin 2) L I).continuous⟩
  injective := by
    rintro ⟨⟨i,x⟩,s⟩ ⟨⟨j,y⟩,t⟩ e
    change (c i).map (x,s) = (c j).map (y,t) at e
    by_cases u : i = j
    · subst j
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((c i).injective e)
      rfl
    fin_cases i <;> fin_cases j
    · exact (u rfl).elim
    · exact (disjoint_left.mp h ⟨_,rfl⟩ ⟨_,e.symm⟩).elim
    · exact (disjoint_left.mp h ⟨_,rfl⟩ ⟨_,e⟩).elim
    · exact (u rfl).elim
  zero := fun x => (c x.1).zero x.2
  opened := by
    convert isOpen_iUnion (fun i => (c i).opened) using 1
    ext w
    simp only [mem_ofPred_eq,mem_iUnion]
    exact ⟨fun ⟨⟨i,x⟩,t,ht,e⟩ => ⟨i,x,t,ht,e⟩,fun ⟨i,x,t,ht,e⟩ => ⟨(i,x),t,ht,e⟩⟩
lemma traceSleeve (M : Dual.Pair) : Nonempty (Sleeve (both (bottom M.trace))) := by
  obtain ⟨u,v,ou,ov,hu,hv,hd⟩ := SeparatedNhds.of_isCompact_isCompact
    (isCompact_range M.first.incoming.continuous) (isCompact_range M.second.incoming.continuous)
    (endsSeparate M)
  obtain ⟨a,ha⟩ := short_inside M.first ou hu
  obtain ⟨b,hb⟩ := short_inside M.second ov hv
  let c : ∀ i, Sleeve (bottom M.trace i) :=
    Fin.cases a (fun j => Fin.cases b (fun k => Fin.elim0 k) j)
  exact ⟨combine c (hd.mono ha hb)⟩
end
section
open Set CapHomology CapHomology.RealHandle CapHomology.RealHandle.Ordinary
variable {W X : Type} [TopologicalSpace W] [TopologicalSpace X] {j : C(S1 × S1,X)}
  (B : Dual.Block j W)
def radii : C(Dual.Forward.Params,↥Core × ↥Core) :=
  ⟨fun z => (polar z.1 z.2.2.1,polar z.2.1 z.2.2.2),by unfold polar; fun_prop⟩
lemma radii_quot : IsQuotientMap radii := by
  apply IsQuotientMap.of_surjective_continuous _ radii.continuous
  rintro ⟨x,y⟩
  obtain ⟨s,a,rfl⟩ := polar_onto x
  obtain ⟨t,b,rfl⟩ := polar_onto y
  exact ⟨(s,t,a,b),rfl⟩
lemma same_point (u v : Dual.Forward.Params) : B.h u = B.h v ↔ radii u = radii v := by
  rcases u with ⟨s,t,a,b⟩
  rcases v with ⟨s',t',a',b'⟩
  change _ ↔ (polar s a,polar t b) = (polar s' a',polar t' b')
  rw [B.eq,Prod.mk.injEq,polar_eq,polar_eq]
  tauto
def blockMap : C(↥Core × ↥Core,W) :=
  radii_quot.lift B.h (fun _ _ => (same_point B _ _).mpr)
lemma on_radii (u : Dual.Forward.Params) : blockMap B (radii u) = B.h u :=
  congr_fun (radii_quot.lift_comp B.h (fun _ _ => (same_point B _ _).mpr)) u
lemma block_inj : Injective (blockMap B) := by
  intro x y e
  obtain ⟨u,rfl⟩ := radii_quot.surjective x
  obtain ⟨v,rfl⟩ := radii_quot.surjective y
  rw [on_radii,on_radii] at e
  exact (same_point B u v).mp e
def inside : Set (↥Core × ↥Core) := {p | ‖p.1.val‖ < 1 ∧ ‖p.2.val‖ < 1}
lemma inside_open : IsOpen inside :=
  (isOpen_lt (continuous_subtypeVal.comp continuous_fst).norm continuous_const).inter
    (isOpen_lt (continuous_subtypeVal.comp continuous_snd).norm continuous_const)
lemma in_block (u : Dual.Forward.Params) :
    B.h u ∈ blockMap B '' inside ↔ u.2.2.1 < 1 ∧ u.2.2.2 < 1 := by
  rw [← on_radii,← mem_preimage,preimage_image_eq _ (block_inj B)]
  change ‖(polar u.1 u.2.2.1).val‖ < 1 ∧ ‖(polar u.2.1 u.2.2.2).val‖ < 1 ↔ _
  rw [norm_polar,norm_polar]
  rfl
lemma block_open [CompactSpace X] [T2Space W] : IsOpen (blockMap B '' inside) := by
  have hq : IsQuotientMap (Sum.elim B.p B.h) := by
    refine IsQuotientMap.of_surjective_continuous ?_ (B.p.continuous.sumElim B.h.continuous)
    intro w
    rcases B.cover w with ⟨v,rfl⟩|⟨v,rfl⟩
    · exact ⟨.inl v,rfl⟩
    · exact ⟨.inr v,rfl⟩
  rw [← hq.isOpen_preimage,isOpen_sum_iff]
  change IsOpen (B.p ⁻¹' (blockMap B '' inside)) ∧ IsOpen (B.h ⁻¹' (blockMap B '' inside))
  have h : B.p ⁻¹' (blockMap B '' inside) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro ⟨x,u⟩ ⟨p,hp,e⟩
    obtain ⟨⟨s,t,a,b⟩,rfl⟩ := radii_quot.surjective p
    rw [on_radii] at e
    have eq := ((B.seam x u s t a b).mp e.symm).2.1
    have lt : ‖(polar s a).val‖ < 1 := hp.1
    rw [norm_polar,eq] at lt
    exact lt_irrefl (1 : ℝ) lt
  rw [h,show B.h ⁻¹' (blockMap B '' inside) = radii ⁻¹' inside by
    rw [show (B.h : Dual.Forward.Params → W) = blockMap B ∘ radii from
      (funext (on_radii B)).symm]
    exact congrArg (fun s => radii ⁻¹' s) (preimage_image_eq inside (block_inj B))]
  exact ⟨isOpen_empty,inside_open.preimage radii.continuous⟩
abbrev BiPlane := SphereCuts.R 2 × SphereCuts.R 2
def coord (x : ↥inside) : BiPlane := (x.val.1.val,x.val.2.val)
lemma coord_open : IsOpenEmbedding coord := by
  have hc : IsEmbedding coord :=
    (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal).comp IsEmbedding.subtypeVal
  refine ⟨hc,?_⟩
  have eq : range coord = {z : BiPlane | ‖z.1‖ < 1 ∧ ‖z.2‖ < 1} := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact x.prop
    · rintro ⟨hx,hy⟩
      exact ⟨⟨(⟨z.1,mem_closedBall_zero_iff.mpr hx.le⟩,
        ⟨z.2,mem_closedBall_zero_iff.mpr hy.le⟩),hx,hy⟩,rfl⟩
  rw [eq]
  exact (isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const)
lemma block_chart [CompactSpace X] [T2Space W] (u : Dual.Forward.Params)
    (h : u.2.2.1 < 1 ∧ u.2.2.2 < 1) : HasChart (B.h u) := by
  let e : Cap.Model ≃L[ℝ] BiPlane := ContinuousLinearEquiv.ofFinrankEq
    (by simp [Cap.Model,BiPlane,SphereCuts.R,finrank_prod])
  let model : ChartedSpace Cap.Model BiPlane := e.toHomeomorph.chartedSpace
  let charts := Cap.liftCharts coord_open.isLocalHomeomorph
  have he : IsOpenEmbedding (blockMap B ∘ (Subtype.val : ↥inside → _)) := by
    refine ⟨((blockMap B).continuous.isClosedEmbedding (block_inj B)).isEmbedding.comp
      IsEmbedding.subtypeVal,?_⟩
    rw [range_comp,Subtype.range_val]
    exact block_open B
  obtain ⟨p,hp,eq⟩ := (in_block B u).mpr h
  rw [← eq]
  exact chart_down he.isLocalHomeomorph (w := ⟨p,hp⟩) ⟨chartAt Cap.Model _,mem_chart_source _ _⟩
end
section
open Set LensTower FreePlug
lemma slice_open {A : Type} [TopologicalSpace A] {n : ℕ} (i : Fin n) :
    IsOpenEmbedding (fun x : A => (i,x)) := by
  refine ⟨IsEmbedding.of_comp (continuous_const.prodMk continuous_id) continuous_snd
    IsEmbedding.id,?_⟩
  rw [show range (fun x : A => (i,x)) = Prod.fst ⁻¹' ({i} : Set (Fin n)) by
    ext p
    exact ⟨fun ⟨x,h⟩ => congrArg Prod.fst h.symm,fun h => ⟨p.2,Prod.ext (Eq.symm h) rfl⟩⟩]
  exact (isOpen_discrete _).preimage continuous_fst
lemma copyCharts (n : ℕ) (A : Type) [TopologicalSpace A] [ChartedSpace Model3 A] :
    Nonempty (ChartedSpace Model3 (Fin n × A)) := by
  have h : IsLocalHomeomorph (Prod.snd : Fin n × A → A) := by
    rintro ⟨i,x⟩
    let j : A → Fin n × A := fun a => (i,a)
    have idloc : IsLocalHomeomorphOn (Prod.snd ∘ j) univ :=
      IsOpenEmbedding.id.isLocalHomeomorph.isLocalHomeomorphOn
    exact (idloc.of_comp_right (slice_open i).isLocalHomeomorph.isLocalHomeomorphOn)
      (i,x) ⟨x,mem_univ x,rfl⟩
  let via : ChartedSpace A (Fin n × A) :=
    { atlas := univ
      chartAt := fun x => (h.localInverseAt x).symm
      mem_chart_source := fun _ => h.self_mem_localInverseAt_target
      chart_mem_atlas := fun _ => Set.mem_univ _ }
  exact ⟨ChartedSpace.comp Model3 A _⟩
lemma sphereCharts : Nonempty (ChartedSpace Model3 S3) := by
  have : Fact (finrank ℝ LensTower.V = 3 + 1) := ⟨dimV⟩
  exact ⟨EuclideanSpace.instChartedSpaceSphere⟩
lemma lens9Charts : Nonempty (ChartedSpace Model3 L9) := by
  obtain ⟨c⟩ := sphereCharts
  exact ⟨covering9.isCoveringMap.isLocalHomeomorph.chartedSpace
    covering9.toIsQuotientMap.surjective⟩
end
section
open Set CapHomology CapHomology.RealHandle LensTower DoubleCyl GlueCover Cap
lemma time_open : IsOpenEmbedding (fun t : J => t.val.val) := by
  refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal,?_⟩
  rw [show range (fun t : J => t.val.val) = Ioo (0 : ℝ) 1 by
    ext t
    exact ⟨fun ⟨x,h⟩ => h ▸ (show x.val.val ∈ Ioo (0 : ℝ) 1 from x.prop),
      fun h => ⟨⟨⟨t,h.1.le,h.2.le⟩,h⟩,rfl⟩⟩]
  exact isOpen_Ioo
variable {W : Type} [TopologicalSpace W] [T2Space W] (B : Adjunction W L9 1)
lemma collar_chart (l : L9) (t : I) (ht : 0 < t) (hu : t < 1) :
    HasChart (B.collar (l,t)) := by
  obtain ⟨c⟩ := lens9Charts
  let j : L9 × J → W := fun z => B.collar (z.1,z.2.val)
  have he : IsOpenEmbedding j := by
    refine ⟨(B.collar.continuous.isClosedEmbedding B.embedded).isEmbedding.comp
      (IsEmbedding.id.prodMap IsEmbedding.subtypeVal),?_⟩
    have h : range j = B.collar '' {z | z.2 < 1} \ range B.incoming := by
      ext w
      constructor
      · rintro ⟨⟨u,s⟩,rfl⟩
        refine ⟨⟨(u,s.val),s.prop.2,rfl⟩,?_⟩
        rintro ⟨v,hv⟩
        exact s.prop.1.ne (congrArg Prod.snd (B.embedded hv))
      · rintro ⟨⟨⟨u,s⟩,hs,rfl⟩,h⟩
        have hp : s ≠ 0 := by
          rintro rfl
          exact h ⟨u,rfl⟩
        exact ⟨(u,⟨s,lt_of_le_of_ne unitInterval.nonneg' hp.symm,hs⟩),rfl⟩
    rw [h]
    exact (end_open B 1).sdiff (isCompact_range B.incoming.continuous).isClosed
  exact chart_down he.isLocalHomeomorph (product_charts time_open (l,⟨t,ht,hu⟩))
variable (M : Dual.Pair)
lemma at_collar (y : L9) (u : I) (h : u < 1)
    (hw : M.first.collar (y,u) ∈ away (both (bottom M.trace))) :
    HasChart (M.first.collar (y,u)) := by
  have hp : u ≠ 0 := by
    rintro rfl
    exact hw ⟨(0,y),rfl⟩
  exact collar_chart M.first y u (lt_of_le_of_ne unitInterval.nonneg' hp.symm) h
lemma at_handle (s t : S1) (a b : I)
    (hw : M.common.h (s,t,a,b) ∈ away (both (bottom M.trace))) :
    HasChart (M.common.h (s,t,a,b)) := by
  have hb : b ≠ 1 := by
    rintro rfl
    exact hw ⟨(0,_),(Dual.Forward.block_torus M.F M.first rfl s t a).symm⟩
  by_cases ha : a = 1
  · subst a
    rcases Dual.splitRad b with ⟨r,rfl⟩|⟨u,rfl⟩
    · exact (hw ⟨(1,M.G.a ((0,Dual.standard.q (t,r)),s)),
        (Dual.opposite_torus M.F M.G M.first rfl t s r).trans
          (Dual.Forward.block_lo M.F M.first rfl s t 1 r).symm⟩).elim
    · have eq := Dual.Forward.block_hi M.F M.first rfl s t 1 u
      change M.common.h (s,t,1,Dual.hi u) = _ at eq
      rw [eq] at hw ⊢
      have hu : u ≠ 1 := by
        rintro rfl
        have ex := M.F.seam (M.j (s,t)) s t 1
        rw [← ex.mpr ⟨rfl,rfl⟩] at hw
        exact hw ⟨(1,M.G.i (M.j (s,t))),
          Dual.opposite_exterior M.F M.G M.first rfl (M.j (s,t))⟩
      exact at_collar M _ _ (lt_of_le_of_ne unitInterval.le_one' hu) hw
  exact block_chart M.common (s,t,a,b) ⟨lt_of_le_of_ne unitInterval.le_one' ha,
    lt_of_le_of_ne unitInterval.le_one' hb⟩
lemma traceChart (w : M.W) (hw : w ∈ away (both (bottom M.trace))) :
    HasChart w := by
  rcases M.common.cover w with ⟨⟨x,u⟩,rfl⟩|⟨⟨s,t,a,b⟩,rfl⟩
  · have hu : u ≠ 1 := by
      rintro rfl
      exact hw ⟨(1,M.G.i x),Dual.opposite_exterior M.F M.G M.first rfl x⟩
    exact at_collar M (M.F.i x) u (lt_of_le_of_ne unitInterval.le_one' hu) hw
  · exact at_handle M s t a b hw
end
section
open Set DoubleCyl LensTower FreePlug GlueCover Cap
def lensTime : C(L3 × I,L9 × I) := lens.prodMap (idMap I)
lemma lensTime_quot : IsQuotientMap lensTime := by
  refine IsQuotientMap.of_surjective_continuous ?_ lensTime.continuous
  rintro ⟨x,t⟩
  obtain ⟨y,rfl⟩ := quotProject.surjective x
  exact ⟨(y,t),rfl⟩
def projected : C(L3 × I,Lower) :=
  FreePlug.π.comp ⟨fun x => left _ _ (outerCollar x),(left_cont _ _).comp outerCollar.continuous⟩
lemma projected_factors : FactorsThrough projected lensTime := by
  rintro ⟨x,s⟩ ⟨y,t⟩ e
  obtain ⟨a,rfl⟩ := Prod.mk.inj (show (project x,s) = (project y,t) from e)
  obtain ⟨k,rfl⟩ := lensCover.apply_eq_iff_mem_orbit.mp a
  obtain ⟨g,rfl⟩ := mk_surjective k
  obtain ⟨h,he⟩ := cube_lift ((g.val : ℂ)^3) (by
    rw [← pow_mul]
    exact (mem_rootsOfUnity' _ _).mp g.prop)
  change FreePlug.π (left _ _ (outerCollar (rotate g y,s))) =
    FreePlug.π (left _ _ (outerCollar (y,s)))
  rw [← outerCollar_equiv g h he,← smul_left]
  exact quot_smul H _ _ _ _
def lowerBand : C(L9 × I,Lower) := lensTime_quot.lift projected projected_factors
lemma lower_apply (x : L3) (s : I) : lowerBand (project x,s) = projected (x,s) :=
  congr_fun (lensTime_quot.lift_comp projected projected_factors) (x,s)
lemma lower_inj : Injective lowerBand := by
  rintro ⟨a,s⟩ ⟨b,t⟩ e
  obtain ⟨x,rfl⟩ := quotProject.surjective a
  obtain ⟨y,rfl⟩ := quotProject.surjective b
  rw [lower_apply,lower_apply] at e
  obtain ⟨h,he⟩ := (quot_eq H (seams inner) (seams face)
    (left _ _ (outerCollar (x,s))) (left _ _ (outerCollar (y,t)))).mp e
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (root h) (by decide : 0 < 3)
  let g : G := rootsOfUnity.mkOfPowEq z (by
    rw [show 9 = 3 * 3 from rfl,pow_mul,hz,root_cube])
  rw [smul_left,outerCollar_equiv g h hz.symm] at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (outerCollar_closed.injective (Sum.inl.inj he))
  exact Prod.ext (lensCover.map_smul (g : LensTower.C)).symm rfl
lemma lower_open : IsOpen {a | ∃ x t, t ≠ 1 ∧ lowerBand (x,t) = a} := by
  have h : {p : Shell | ∃ x t, t ≠ 1 ∧ outerCollar (x,t) = p} ⊆ away (seams inner) := by
    rintro p hp ⟨⟨i,x⟩,rfl⟩
    have e := (outerCollar_iff _).mp hp
    change (2 : ℝ) / 3 < (0 : ℝ) at e
    norm_num at e
  have ho := FreePlug.covering.isOpenMap _ (left_open (seams face) _ outerCollar_open h)
  convert ho using 1
  ext a
  constructor
  · rintro ⟨u,t,ht,rfl⟩
    obtain ⟨x,rfl⟩ := quotProject.surjective u
    exact ⟨_,⟨_,⟨x,t,ht,rfl⟩,rfl⟩,(lower_apply x t).symm⟩
  · rintro ⟨_,⟨_,⟨x,t,ht,rfl⟩,rfl⟩,rfl⟩
    exact ⟨project x,t,ht,lower_apply x t⟩
def lowerSleeve : Sleeve lowRim where
  map := lowerBand
  injective := lower_inj
  zero := by
    intro a
    obtain ⟨x,rfl⟩ := quotProject.surjective a
    rw [lower_apply]
    change FreePlug.π (left _ _ (outerCollar (x,0))) = lowRim (lens x)
    rw [outerCollar_zero,capComm]
    rfl
  opened := lower_open
def innerSleeve : Sleeve (seams inner) :=
  ⟨innerCollar,innerCollar_closed.injective,innerCollar_zero,innerCollar_open⟩
def ShellCharts : Prop :=
  ∀ x : Shell, 0 < height x → height x < 1 → HasChart x
lemma upperChart
    (hf : Sleeve (seams face)) (hs : ShellCharts)
    (x : Upper) (hx : x ∈ away rim) : HasChart x := by
  obtain ⟨c⟩ := sphereCharts
  obtain ⟨p⟩ := copyCharts 3 S3
  let : ChartedSpace Model3 Seams := p
  refine pieces innerSleeve hf (fun y => y ∈ away rim) ?_ (fun p hp _ => planeChart p hp) x hx
  intro p hp h
  have hz : height p ≠ 0 := by
    intro e
    obtain ⟨i,y,he⟩ := (mem_inner_iff p).mpr e
    exact hp ⟨(i,y),he⟩
  have ho : height p ≠ 1 := by
    intro e
    obtain ⟨z,rfl⟩ := (mem_outer_iff p).mpr e
    exact h ⟨z,rfl⟩
  exact hs p (lt_of_le_of_ne unitInterval.nonneg' hz.symm)
    (lt_of_le_of_ne unitInterval.le_one' ho)
lemma lowerChart
    (hf : Sleeve (seams face)) (hs : ShellCharts)
    (x : Lower) (hx : x ∈ away lowRim) : HasChart x := by
  obtain ⟨p,rfl⟩ := (quotCover inner_map face_map).toIsQuotientMap.surjective x
  apply chart_down FreePlug.covering.isLocalHomeomorph (w := p)
  apply upperChart hf hs
  rintro ⟨l,rfl⟩
  exact hx ⟨lens l,capComm l⟩
def doubled {L A : Type} [TopologicalSpace L] [TopologicalSpace A] {f : C(L,A)}
    (c : Sleeve f) : Sleeve (two f) where
  map := ⟨fun z => (z.1.1,c.map (z.1.2,z.2)),by fun_prop⟩
  injective := by
    rintro ⟨⟨i,x⟩,s⟩ ⟨⟨j,y⟩,t⟩ e
    obtain ⟨rfl,u⟩ := Prod.mk.inj (show (i,c.map (x,s)) = (j,c.map (y,t)) from e)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (c.injective u)
    rfl
  zero := fun x => Prod.ext rfl (c.zero x.2)
  opened := by
    convert c.opened.preimage (continuous_snd (X := Fin 2)) using 1
    ext p
    constructor
    · rintro ⟨⟨i,x⟩,t,ht,rfl⟩
      exact ⟨x,t,ht,rfl⟩
    · rintro ⟨x,t,ht,e⟩
      exact ⟨(p.1,x),t,ht,Prod.ext rfl e⟩
lemma assemble
    (cap : ∀ x ∈ away lowRim, HasChart x) : Links.ManifoldStep := by
  intro R
  obtain ⟨h⟩ := lens9Charts
  obtain ⟨l⟩ := copyCharts 2 L9
  have := traceHaus R
  have := lowerHaus
  obtain ⟨c⟩ := traceSleeve R.surgery
  apply charts_of_local
  intro p
  refine pieces c (doubled lowerSleeve) (fun _ => True)
    (fun w hw _ => traceChart R.surgery w hw) ?_ p trivial
  rintro ⟨i,x⟩ hx _
  exact chart_down (slice_open i).isLocalHomeomorph
    (cap x (by rintro ⟨l,rfl⟩; exact hx ⟨(i,l),rfl⟩))
end
section
open Set DoubleCyl LensTower FreePlug Links
lemma cube_patch {K : Type} [NontriviallyNormedField K] [CharZero K] (z : K) (hz : z ≠ 0) :
    ∃ U : Set K, IsOpen U ∧ z ∈ U ∧ InjOn (fun w => w ^ 3) U := by
  have ho : IsOpen {p : K × K | p.1^2 + p.1*p.2 + p.2^2 ≠ 0} :=
    isOpen_ne_fun (by fun_prop) continuous_const
  have h : z^2 + z*z + z^2 ≠ 0 := by
    rw [show z^2 + z*z + z^2 = 3*z^2 by ring]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hz)
  obtain ⟨u,v,hu,hv,a,b,sub⟩ := isOpen_prod_iff.mp ho z z h
  refine ⟨u ∩ v,hu.inter hv,⟨a,b⟩,?_⟩
  intro x hx y hy eq
  have hn : x^2 + x*y + y^2 ≠ 0 := sub (show (x,y) ∈ u ×ˢ v from ⟨hx.1,hy.2⟩)
  apply sub_eq_zero.mp
  apply Or.resolve_right (mul_eq_zero.mp (show (x-y)*(x^2+x*y+y^2) = 0 by
    rw [show (x-y)*(x^2+x*y+y^2) = x^3 - y^3 by ring,sub_eq_zero.mpr eq]))
  exact hn
lemma regular_chart (x : Shell) (ht : 0 < height x) (hu : height x < 1)
    (hz : x.val.2.2 ≠ 0) : HasChart x := by
  obtain ⟨U,ho,hx,inj⟩ := cube_patch _ hz
  let S := {p : Shell | p.val.2.2 ∈ U}
  have hS : IsOpen S := ho.preimage (by fun_prop : Continuous fun p : Shell => p.val.2.2)
  have hb : IsOpenEmbedding (forgetRoot ∘ (Subtype.val : ↥S → Shell)) := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (root_cont.comp continuous_subtypeVal) ?_ (root_open.comp hS.isOpenMap_subtypeVal)
    intro p q e
    have a : p.val.val.1 = q.val.val.1 := congrArg (fun a : S3 × I => a.1) e
    have b : p.val.val.2.1 = q.val.val.2.1 := congrArg (fun a : S3 × I => a.2) e
    refine Subtype.ext (Subtype.ext (Prod.ext a (Prod.ext b (inj p.prop q.prop ?_))))
    change p.val.val.2.2^3 = q.val.val.2.2^3
    rw [p.val.prop,q.val.prop,a,b]
  obtain ⟨s⟩ := sphereCharts
  have j : IsOpenEmbedding (Subtype.val : J → I) := isOpen_Ioo.isOpenEmbedding_subtypeVal
  apply chart_down hS.isOpenEmbedding_subtypeVal.isLocalHomeomorph (w := ⟨x,hx⟩)
  apply chart_up hb
  exact chart_down ((IsOpenEmbedding.id (X := S3)).prodMap j).isLocalHomeomorph
    (product_charts time_open (x.val.1,⟨height x,ht,hu⟩))
end
section
open Set DoubleCyl LensTower FreePlug
abbrev Params := (Circle × ℂ) × J
lemma param_chart (p : Params) : HasChart p := by
  let line := EuclideanSpace ℝ (Fin 1)
  have : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  let : ChartedSpace line Circle := EuclideanSpace.instChartedSpaceSphere
  let e : Model3 ≃L[ℝ] (line × ℂ) := ContinuousLinearEquiv.ofFinrankEq
    (by simp [Model3,line,finrank_prod,Complex.finrank_real_complex])
  let : ChartedSpace Model3 (line × ℂ) := e.toHomeomorph.chartedSpace
  let charts : ChartedSpace (line × ℂ) (Circle × ℂ) := prodChartedSpace line Circle ℂ ℂ
  let : ChartedSpace Model3 (Circle × ℂ) := ChartedSpace.comp Model3 (line × ℂ) _
  exact product_charts time_open p
def active : Set Params := {p | 0 < cutoff p.2.val}
lemma active_open : IsOpen active := isOpen_lt continuous_const (by (have := FreePlug.cutoff_cont; fun_prop))
def desired (p : ↥active) : ℂ :=
  (p.val.1.2^3 - 1 + (cutoff p.val.2.val : ℂ)) / (cutoff p.val.2.val : ℂ)
lemma active_ne (p : ↥active) : (cutoff p.val.2.val : ℂ) ≠ 0 := by
  exact_mod_cast (show 0 < cutoff p.val.2.val from p.prop).ne'
lemma desired_cont : Continuous desired := Continuous.div (by (have := FreePlug.cutoff_cont; fun_prop)) (by (have := FreePlug.cutoff_cont; fun_prop)) active_ne
lemma desired_eq (p : ↥active) (x y : ℂ) :
    desired p = x * y ↔ p.val.1.2^3 =
      1 - (cutoff p.val.2.val : ℂ) + (cutoff p.val.2.val : ℂ) * (x*y) := by
  rw [desired,div_eq_iff (active_ne p)]
  constructor <;> intro h <;> linear_combination h
def window : Set ↥active := {p | 4 * ‖desired p‖ ^ 2 < 1}
lemma window_open : IsOpen window :=
  isOpen_lt (continuous_const.mul (desired_cont.norm.pow 2)) continuous_const
lemma window_chart (p : ↥window) : HasChart p :=
  chart_part window_open p.prop (chart_part active_open p.val.prop (param_chart p.val.val))
def radius (w : ℂ) := sqrt ((1 + sqrt (1 - 4 * ‖w‖ ^ 2))/2)
lemma radius_cont : Continuous radius := by unfold radius; fun_prop
lemma radius_pos (w : ℂ) : 0 < radius w := by unfold radius; positivity
lemma radius_sq (w : ℂ) : radius w ^ 2 = (1 + sqrt (1 - 4 * ‖w‖ ^ 2))/2 :=
  sq_sqrt (by positivity)
lemma radius_ident {w : ℂ} (h : 4 * ‖w‖ ^ 2 < 1) :
    radius w ^ 2 + (‖w‖ / radius w)^2 = 1 ∧ 1 < 2 * radius w ^ 2 := by
  have a := sub_pos.mpr h
  constructor
  · rw [div_pow,← eq_sub_iff_add_eq',div_eq_iff (pow_ne_zero _ (radius_pos w).ne'),radius_sq]
    nlinarith [sq_sqrt a.le]
  · rw [radius_sq]
    linarith [sqrt_pos.mpr a]
lemma radius_recover (x : S3) (h : 1 < 2 * ‖x.val 0‖ ^ 2) :
    4 * ‖x.val 0 * x.val 1‖ ^ 2 < 1 ∧ radius (x.val 0 * x.val 1) = ‖x.val 0‖ := by
  have a := (Puncture.sphere_iff _).mp x.prop
  have b : 1 - 4 * ‖x.val 0 * x.val 1‖ ^ 2 = (2 * ‖x.val 0‖ ^ 2 - 1)^2 := by
    rw [norm_mul,mul_pow,show ‖x.val 1‖ ^ 2 = 1 - ‖x.val 0‖ ^ 2 by linarith]
    ring
  have c := sub_pos.mpr h
  refine ⟨sub_pos.mp (b.symm ▸ sq_pos_of_pos c),?_⟩
  rw [radius,b,sqrt_sq c.le,show (1 + (2 * ‖x.val 0‖ ^ 2 - 1))/2 = ‖x.val 0‖ ^ 2 by ring,
    sqrt_sq (norm_nonneg _)]
end
section
open Set LensTower FreePlug
def wide : Set Shell := {p | height p ∈ Ioo (0 : I) 1 ∧ 0 < cutoff (height p) ∧
  1 < 2 * ‖p.val.1.val 0‖ ^ 2}
lemma wide_open : IsOpen wide := by
  refine (isOpen_Ioo.preimage height_cont).inter
    ((isOpen_lt (continuous_const (y := (0 : ℝ))) (cutoff_cont.comp height_cont)).inter
      (isOpen_lt (continuous_const (y := (1 : ℝ))) (by fun_prop : Continuous fun p : Shell => 2 * ‖p.val.1.val 0‖ ^ 2)))
abbrev major (p : ↥wide) := p.val.val.1.val 0
lemma major_pos (p : ↥wide) : 0 < ‖major p‖ := by
  apply norm_pos_iff.mpr
  intro e
  have h : 1 < 2 * ‖major p‖ ^ 2 := p.prop.2.2
  norm_num [e] at h
lemma major_scale (p : ↥wide) : (‖major p‖ : ℂ) ≠ 0 :=
  by exact_mod_cast (major_pos p).ne'
def readPhase (p : ↥wide) : Circle :=
  ⟨major p / (‖major p‖ : ℂ),mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div,Complex.norm_of_nonneg (major_pos p).le,div_self (major_pos p).ne'])⟩
def readParams (p : ↥wide) : ↥active :=
  ⟨((readPhase p,p.val.val.2.2),⟨height p.val,p.prop.1⟩),p.prop.2.1⟩
lemma read_desired (p : ↥wide) :
    desired (readParams p) = major p * p.val.val.1.val 1 :=
  (desired_eq _ _ _).mpr p.val.prop
def readWindow (p : ↥wide) : ↥window := ⟨readParams p,by
  change 4 * ‖desired (readParams p)‖ ^ 2 < 1
  rw [read_desired]
  exact (radius_recover _ p.prop.2.2).1⟩
lemma readWindow_cont : Continuous readWindow := by
  have c : Continuous readPhase := subtype_mk
    (Continuous.div (by unfold major; fun_prop) (by unfold major; fun_prop) major_scale) _
  apply subtype_mk
  apply subtype_mk
  exact (c.prodMk (by fun_prop)).prodMk (subtype_mk (by (have := FreePlug.height_cont; fun_prop)) _)
def leading (p : ↥window) : ℂ := p.val.val.1.1.val * (radius (desired p.val) : ℂ)
lemma leading_norm (p : ↥window) : ‖leading p‖ = radius (desired p.val) := by
  rw [leading,norm_mul,mem_sphere_zero_iff_norm.mp p.val.val.1.1.prop,one_mul,
    Complex.norm_of_nonneg (radius_pos _).le]
lemma leading_ne (p : ↥window) : leading p ≠ 0 :=
  norm_pos_iff.mp ((leading_norm p).symm ▸ radius_pos _)
lemma leading_cont : Continuous leading :=
  Continuous.mul (by fun_prop) (continuous_ofReal.comp
    (radius_cont.comp (desired_cont.comp continuous_subtypeVal)))
def spherePair (p : ↥window) : S3 :=
  ⟨!₂[leading p,desired p.val / leading p],(Puncture.sphere_iff _).mpr (by
    change ‖leading p‖ ^ 2 + ‖desired p.val / leading p‖ ^ 2 = 1
    rw [norm_div,leading_norm]
    exact (radius_ident p.prop).1)⟩
lemma spherePair_cont : Continuous spherePair := by
  apply subtype_mk
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact leading_cont
  · have c : Continuous (fun p : ↥window => desired p.val) := desired_cont.comp continuous_subtypeVal
    have d := c.div leading_cont leading_ne
    exact d
def writeWindow (p : ↥window) : ↥wide := by
  refine ⟨⟨(spherePair p,p.val.val.2.val,p.val.val.1.2),?_⟩,
    p.val.val.2.prop,p.val.prop,?_⟩
  · exact (desired_eq p.val (leading p) (desired p.val / leading p)).mp
      (mul_div_cancel₀ _ (leading_ne p)).symm
  · change 1 < 2 * ‖leading p‖ ^ 2
    rw [leading_norm]
    exact (radius_ident p.prop).2
lemma writeWindow_cont : Continuous writeWindow := by
  apply subtype_mk
  apply subtype_mk
  exact spherePair_cont.prodMk ((by fun_prop : Continuous fun p : ↥window => p.val.val.2.val).prodMk
    (by fun_prop))
lemma leading_read (p : ↥wide) : leading (readWindow p) = major p := by
  change major p / (‖major p‖ : ℂ) * (radius (desired (readParams p)) : ℂ) = _
  rw [read_desired,(radius_recover _ p.prop.2.2).2]
  exact div_mul_cancel₀ _ (major_scale p)
lemma write_read (p : ↥wide) : writeWindow (readWindow p) = p := by
  refine Subtype.ext (Subtype.ext (Prod.ext (s3_eq (leading_read p) ?_) rfl))
  change desired (readParams p) / leading (readWindow p) = p.val.val.1.val 1
  rw [read_desired,leading_read,mul_div_cancel_left₀ _ (norm_pos_iff.mp (major_pos p))]
lemma read_write (p : ↥window) : readWindow (writeWindow p) = p := by
  refine Subtype.ext (Subtype.ext (Prod.ext (Prod.ext (Subtype.ext ?_) rfl) rfl))
  change leading p / (‖leading p‖ : ℂ) = p.val.val.1.1.val
  rw [leading_norm,leading,mul_div_cancel_right₀ _ (show (radius (desired p.val) : ℂ) ≠ 0 by
    exact_mod_cast (radius_pos _).ne')]
def phaseHomeo : ↥wide ≃ₜ ↥window where
  toFun := readWindow
  invFun := writeWindow
  left_inv := write_read
  right_inv := read_write
  continuous_toFun := readWindow_cont
  continuous_invFun := writeWindow_cont
lemma wide_chart (p : Shell) (h : p ∈ wide) : HasChart p :=
  chart_down wide_open.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    (chart_up phaseHomeo.isOpenEmbedding ⟨p,h⟩ (window_chart _))
end
section
open Set LensTower FreePlug FreePlug.A2
lemma affine_chart (x : X) : HasChart x := by
  let e : Cap.Model ≃L[ℝ] LensTower.V :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Cap.Model,dimV])
  let : ChartedSpace Cap.Model LensTower.V := e.toHomeomorph.chartedSpace
  have hp (y : P) : HasChart y :=
    chart_part isClosed_singleton.isOpen_compl y.prop ⟨chartAt Cap.Model y.val,mem_chart_source _ _⟩
  have ha (r : H) (h : x ∈ panel r) : HasChart x :=
    chart_down (panel_open r).isOpenEmbedding_subtypeVal.isLocalHomeomorph
      (chart_up (A2.chart r).isOpenEmbedding ⟨x,h⟩ (hp _))
  have h : x ∈ (panel (label 0) ∪ panel (label 1)) ∪ panel (label 2) := by
    rw [panels_cover]; exact mem_univ _
  rcases h with (h|h)|h <;> exact ha _ h
lemma middle_chart (p : Shell) (h : p ∈ middle) : HasChart p :=
  chart_down middle_open.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    (chart_up middleHomeo.isOpenEmbedding ⟨p,h⟩ (affine_chart _))
end
section
open Set LensTower FreePlug
def exchange (x : S3) : S3 := ⟨!₂[x.val 1,x.val 0],(Puncture.sphere_iff _).mpr
  ((add_comm _ _).trans ((Puncture.sphere_iff _).mp x.prop))⟩
lemma exchange_cont : Continuous exchange := by unfold exchange; fun_prop
def exchangePair (p : Shell) : Shell := ⟨(exchange p.val.1,p.val.2),by
  change p.val.2.2 ^ 3 = 1 - (cutoff (height p) : ℂ) +
    (cutoff (height p) : ℂ) * (p.val.1.val 1 * p.val.1.val 0)
  rw [mul_comm (p.val.1.val 1)]
  exact p.prop⟩
def swapShell : Shell ≃ₜ Shell where
  toFun := exchangePair
  invFun := exchangePair
  left_inv _ := Subtype.ext (Prod.ext (s3_eq rfl rfl) rfl)
  right_inv _ := Subtype.ext (Prod.ext (s3_eq rfl rfl) rfl)
  continuous_toFun := subtype_mk
    ((exchange_cont.comp continuous_subtypeVal.fst).prodMk continuous_subtypeVal.snd) _
  continuous_invFun := subtype_mk
    ((exchange_cont.comp continuous_subtypeVal.fst).prodMk continuous_subtypeVal.snd) _
lemma shellCharts : ShellCharts := by
  intro p ht hu
  by_cases hz : p.val.2.2 = 0
  · have he : (0 : ℂ) = 1 - (cutoff (height p) : ℂ) +
        (cutoff (height p) : ℂ) * (p.val.1.val 0 * p.val.1.val 1) := by
      simpa only [rhs,hz,zero_pow (by decide : 3 ≠ 0)] using
        (show p.val.2.2 ^ 3 = rhs p.val.1 (height p) from p.prop)
    obtain ⟨a,b⟩ := cutoff_bounds (height p)
    have hs := lt_of_le_of_ne a (by
      intro e
      simp [e.symm] at he)
    rcases b.eq_or_lt with e|h
    · simp only [e,ofReal_one,sub_self,one_mul,zero_add] at he
      have norm := (Puncture.sphere_iff _).mp p.val.1.prop
      rcases mul_eq_zero.mp he.symm with h|h
      · apply chart_up swapShell.isOpenEmbedding
        refine wide_chart _ ⟨⟨ht,hu⟩,hs,?_⟩
        change 1 < 2 * ‖p.val.1.val 1‖ ^ 2
        rw [h,norm_zero] at norm
        linarith
      · refine wide_chart _ ⟨⟨ht,hu⟩,hs,?_⟩
        rw [h,norm_zero] at norm
        linarith
    · exact middle_chart p ⟨hs,h⟩
  · exact regular_chart p ht hu hz
end
section
open Set LensTower FreePlug PlanePatch
def weight (i : Fin 3) (t : I) (j : Fin 3) : ℝ :=
  if j = i then sqrt (4 - t.val) / 2 else sqrt (1 + t.val)
lemma weight_pos (i : Fin 3) (t : I) (j : Fin 3) : 0 < weight i t j := by
  have : 0 < 4 - t.val := by linarith [t.prop.2]
  have : 0 < 1 + t.val := by linarith [t.prop.1]
  unfold weight
  split <;> positivity
lemma axial (i : Fin 3) (t : I) : weight i t i ^ 2 = (4 - t.val) / 4 := by
  rw [weight,ite_eq_left rfl,div_pow,sq_sqrt (by linarith [t.prop.2])]
  norm_num
lemma off_axis (i j : Fin 3) (h : j ≠ i) (t : I) : weight i t j ^ 2 = 1 + t.val := by
  rw [weight,ite_eq_right h,sq_sqrt (by linarith [t.prop.1])]
lemma frame_sum (v : Frame) (i : Fin 3) :
    ‖v.val i‖ ^ 2 + ∑ j ∈ Finset.univ.erase i, ‖v.val j‖ ^ 2 = 5 := by
  rw [Finset.add_sum_erase _ (fun j => ‖v.val j‖ ^ 2) (Finset.mem_univ i)]
  exact ((frame_iff _).mp v.prop).2
lemma frame_bound (v : Frame) (i j : Fin 3) (h : j ≠ i) :
    ‖v.val i‖ ^ 2 + ‖v.val j‖ ^ 2 ≤ 5 := by
  rw [← frame_sum v i]
  exact add_le_add le_rfl (Finset.single_le_sum (f := fun k => ‖v.val k‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_erase.mpr ⟨h,Finset.mem_univ j⟩))
def stretch (i : Fin 3) (t : I) (v : F) : F := fun j => (weight i t j : ℂ) * v j
lemma stretch_sq (i : Fin 3) (t : I) (v : F) (j : Fin 3) :
    ‖stretch i t v j‖ ^ 2 = weight i t j ^ 2 * ‖v j‖ ^ 2 := by
  rw [stretch,norm_mul,norm_real,norm_of_nonneg (weight_pos i t j).le,mul_pow]
lemma stretched (i : Fin 3) (t : I) (v : Frame) (hv : ‖v.val i‖ ^ 2 = 4) :
    stretch i t v.val ∈ FrameSet := by
  apply (frame_iff _).mpr
  constructor
  · intro j
    suffices h : ‖stretch i t v.val j‖ ^ 2 ≤ 4 by nlinarith
    rw [stretch_sq]
    by_cases h : j = i
    · subst j
      rw [axial,hv]
      linarith [t.prop.1]
    rw [off_axis i j h]
    have r := frame_bound v i j h
    nlinarith [t.prop.2,t.prop.1]
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),stretch_sq,axial,hv]
    have e : ∑ j ∈ Finset.univ.erase i, ‖stretch i t v.val j‖ ^ 2 =
        (1 + t.val) * ∑ j ∈ Finset.univ.erase i, ‖v.val j‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj => by
        rw [stretch_sq,off_axis i j (Finset.mem_erase.mp hj).1]
    rw [e,show ∑ j ∈ Finset.univ.erase i, ‖v.val j‖ ^ 2 = 1 by linarith [frame_sum v i]]
    ring
lemma face_sq (i : Fin 3) (x : S3) : ‖(faceRep i x).val i‖ ^ 2 = 4 := by
  change ‖faceVec i x i‖ ^ 2 = 4
  rw [face_main]
  norm_num
def moved (i : Fin 3) (x : S3) (t : I) : Frame :=
  ⟨_,stretched i t (faceRep i x) (face_sq i x)⟩
lemma moved_mag (i : Fin 3) (x : S3) (t : I) :
    mag i (q (moved i x t)) ^ 2 = 4 - t.val := by
  change ‖stretch i t (faceRep i x).val i‖ ^ 2 = _
  rw [stretch_sq,axial,face_sq]
  ring
def shrink (i : Fin 3) (t : I) (v : Frame) : F := fun j => v.val j / (weight i t j : ℂ)
lemma shrink_sq (i : Fin 3) (t : I) (v : Frame) (j : Fin 3) :
    ‖shrink i t v j‖ ^ 2 = ‖v.val j‖ ^ 2 / weight i t j ^ 2 := by
  rw [shrink,norm_div,norm_real,norm_of_nonneg (weight_pos i t j).le,div_pow]
lemma shrink_axial (i : Fin 3) (t : I) (v : Frame) (h : ‖v.val i‖ ^ 2 = 4 - t.val) :
    ‖shrink i t v i‖ = 2 := by
  have s : ‖shrink i t v i‖ ^ 2 = 4 := by
    rw [shrink_sq,axial,h,div_eq_iff (by linarith [t.prop.2])]
    ring
  nlinarith [norm_nonneg (shrink i t v i)]
lemma shrunk (i : Fin 3) (t : I) (v : Frame) (h : ‖v.val i‖ ^ 2 = 4 - t.val) :
    shrink i t v ∈ FrameSet := by
  have d : 0 < 1 + t.val := by linarith [t.prop.1]
  apply (frame_iff _).mpr
  constructor
  · intro j
    by_cases e : j = i
    · subst j
      exact (shrink_axial i t v h).le
    suffices k : ‖shrink i t v j‖ ^ 2 ≤ 1 by nlinarith
    rw [shrink_sq,off_axis i j e,div_le_iff₀ d]
    linarith [frame_bound v i j e]
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),shrink_axial i t v h]
    have eq : ∑ j ∈ Finset.univ.erase i, ‖shrink i t v j‖ ^ 2 =
        (∑ j ∈ Finset.univ.erase i, ‖v.val j‖ ^ 2) / (1 + t.val) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j hj => by
        rw [shrink_sq,off_axis i j (Finset.mem_erase.mp hj).1]
    rw [eq,show ∑ j ∈ Finset.univ.erase i, ‖v.val j‖ ^ 2 = 1 + t.val by
      linarith [frame_sum v i],div_self d.ne']
    norm_num
lemma move_cont (i : Fin 3) : Continuous (fun z : S3 × I => moved i z.1 z.2) := by
  apply subtype_mk
  apply continuous_pi
  intro j
  have hw : Continuous (fun t : I => weight i t j) := by
    unfold weight
    split <;> fun_prop
  apply Continuous.mul (continuous_ofReal.comp (hw.comp continuous_snd))
  change Continuous (fun z : S3 × I => faceVec i z.1 j)
  unfold faceVec
  generalize j-i = k
  fin_cases k <;> simp <;> fun_prop
def faceBand : C(Seams × I,FreePlug.Plane) where
  toFun z := q (moved z.1.1 z.1.2 z.2)
  continuous_toFun := by
    let b : Fin 3 × S3 × I → Frame := fun p => moved p.1 p.2.1 p.2.2
    have h : Continuous b := continuous_prod_of_discrete_left.mpr move_cont
    exact FreePlug.quotient.continuous.comp
      (h.comp (Homeomorph.prodAssoc (Fin 3) S3 I).continuous)
lemma face_initial (z : Seams) : faceBand (z,0) = seams face z := by
  apply congrArg q (show moved z.1 z.2 0 = faceRep z.1 z.2 from ?_)
  apply Subtype.ext
  funext j
  have e : weight z.1 0 j = 1 := by
    by_cases h : j = z.1
    · rw [h]
      have a := axial z.1 0
      change _ = (4 - (0 : ℝ)) / 4 at a
      nlinarith [weight_pos z.1 0 z.1]
    have a := off_axis z.1 j h 0
    change _ = 1 + (0 : ℝ) at a
    nlinarith [weight_pos z.1 0 j]
  change (weight z.1 0 j : ℂ) * _ = _
  rw [e,ofReal_one,one_mul]
lemma face_unique (i : Fin 3) (x : S3) (t : I) (j : Fin 3)
    (h : 3 ≤ mag j (q (moved i x t)) ^ 2) : j = i := by
  by_contra e
  have b : mag i (q (moved i x t)) ^ 2 + mag j (q (moved i x t)) ^ 2 ≤ 5 :=
    frame_bound _ _ _ e
  linarith [moved_mag i x t,t.prop.2]
lemma weight_nonzero (i : Fin 3) (t : I) (j : Fin 3) : (weight i t j : ℂ) ≠ 0 :=
  ofReal_ne_zero.mpr (weight_pos i t j).ne'
lemma face_inj : Injective faceBand := by
  rintro ⟨⟨i,x⟩,s⟩ ⟨⟨j,y⟩,t⟩ e
  change q (moved i x s) = q (moved j y t) at e
  have u := face_unique i x s j (by rw [e,moved_mag]; linarith [t.prop.2])
  subst j
  have a : s = t := by
    have v := moved_mag i x s
    rw [e,moved_mag] at v
    exact Subtype.ext (by linarith)
  subst t
  obtain ⟨g,h⟩ := (qeq _ _).mp e
  refine Prod.ext (face_seams_inj ?_) rfl
  apply (qeq (faceRep i x) (faceRep i y)).mpr
  refine ⟨g,Subtype.ext ?_⟩
  funext k
  apply mul_left_cancel₀ (weight_nonzero i s k)
  change (weight i s k : ℂ) * ((g : ℂ) * _) = _
  rw [mul_left_comm]
  exact congrFun (congrArg Subtype.val h) k
lemma face_full (v : Frame) (i : Fin 3) (t : I) (h : ‖v.val i‖ ^ 2 = 4 - t.val) :
    ∃ x, q (moved i x t) = q v := by
  let w : Frame := ⟨_,shrunk i t v h⟩
  obtain ⟨x,hx⟩ := (face_range w i).mpr (shrink_axial i t v h)
  obtain ⟨g,hg⟩ := (qeq (faceRep i x) w).mp hx
  refine ⟨x,(qeq _ _).mpr ⟨g,Subtype.ext ?_⟩⟩
  funext k
  change (g : ℂ) * v.val k = (weight i t k : ℂ) * (faceRep i x).val k
  rw [← hg]
  change _ = (weight i t k : ℂ) * ((g : ℂ) * (v.val k / (weight i t k : ℂ)))
  rw [mul_left_comm,mul_div_cancel₀ _ (weight_nonzero i t k)]
lemma face_open : IsOpen {p | ∃ z t, t ≠ 1 ∧ faceBand (z,t) = p} := by
  have ho := isOpen_iUnion fun i : Fin 3 =>
    isOpen_lt (continuous_const (y := (3 : ℝ))) ((mag_cont i).pow 2)
  convert ho using 1
  ext p
  constructor
  · rintro ⟨⟨i,x⟩,t,ht,rfl⟩
    apply mem_iUnion.mpr
    refine ⟨i,show 3 < mag i (q (moved i x t)) ^ 2 from ?_⟩
    rw [moved_mag]
    have u := lt_of_le_of_ne t.prop.2 (fun e => ht (Subtype.ext e))
    linarith
  · intro hp
    obtain ⟨v,rfl⟩ := FreePlug.quotient.surjective p
    obtain ⟨i,hi⟩ := mem_iUnion.mp hp
    change 3 < ‖v.val i‖ ^ 2 at hi
    have b := ((frame_iff _).mp v.prop).1 i
    let t : I := ⟨4 - ‖v.val i‖ ^ 2,by constructor <;> nlinarith [norm_nonneg (v.val i)]⟩
    obtain ⟨x,e⟩ := face_full v i t (by change _ = 4 - (4 - _); ring)
    exact ⟨(i,x),t,(show t < 1 from (show 4 - ‖v.val i‖ ^ 2 < 1 by linarith)).ne,e⟩
def faceSleeve : Sleeve (seams face) := ⟨faceBand,face_inj,face_initial,face_open⟩
end
end Chiral.Joint
end
namespace Chiral.Joint
open Relative Cap Links LensTower.Cyclic
open CapHomology hiding Deck
lemma manifoldStep : Links.ManifoldStep :=
  assemble (lowerChart faceSleeve shellCharts)
end Chiral.Joint
end
