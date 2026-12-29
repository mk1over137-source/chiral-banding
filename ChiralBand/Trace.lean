import ChiralBand.Geometry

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
noncomputable section
open ChiralBand
open Filter Set
open CapHomology
namespace Chiral
abbrev H2 (X : Type) [TopologicalSpace X] := homologyOf X 2
end Chiral
end
noncomputable section
namespace Chiral.Relative
open CapHomology
section
variable {B Y : Type} [TopologicalSpace B] [TopologicalSpace Y] (i : C(B,Y))
abbrev inc := singular.map (ofHom i)
abbrev pushAt (n : ℕ) (f : C(B,Y)) := (homologyMap (inc f) n).hom
lemma inc_comp {Z : Type} [TopologicalSpace Z] (f : C(B,Y)) (g : C(Y,Z)) (n : ℕ) :
    homologyMap (inc f) n ≫ homologyMap (inc g) n = homologyMap (inc (g.comp f)) n := by
  unfold inc
  rw [← homologyMap_comp,← singular.map_comp]
  rfl
lemma pushAt_comp {Z : Type} [TopologicalSpace Z] {n : ℕ}
    (f : C(B,Y)) (g : C(Y,Z)) (x : homologyOf B n) :
    pushAt n g (pushAt n f x) = pushAt n (g.comp f) x := by
  change (homologyMap (inc f) n ≫ homologyMap (inc g) n).hom x = _
  rw [inc_comp]
lemma mono_inc (hi : Injective i) : Mono (inc i) := by
  have : Mono (ofHom i) := (TopCat.mono_iff_injective _).mpr hi
  exact inferInstanceAs (Mono (singular.map (ofHom i)))
end
section
variable {B Y : Type} [TopologicalSpace B] [TopologicalSpace Y]
def Rep (a : (chainOf Y).X 2 ⟶ Q) (φ : Module.Dual ℚ (H2 Y)) : Prop :=
  ∀ z : (chainOf Y).cycles 2, a ((chainOf Y).iCycles 2 z) =
    φ ((chainOf Y).homologyπ 2 z)
variable {a : (chainOf Y).X 2 ⟶ Q} {φ : Module.Dual ℚ (H2 Y)}
lemma Rep.equation (h : Rep a φ) :
    (chainOf Y).iCycles 2 ≫ a =
    (chainOf Y).homologyπ 2 ≫ ModuleCat.ofHom φ := by
  apply ModuleCat.hom_ext
  exact LinearMap.ext h
lemma Rep.closed (h : Rep a φ) : (chainOf Y).d 3 2 ≫ a = 0 := by
  erw [← toCycles_i,assoc,h.equation,← assoc,toCycles_comp_homologyπ,
    zero_comp]
lemma Rep.pull (h : Rep a φ) (i : C(B,Y)) :
    Rep ((inc i).f 2 ≫ a) ((homologyMap (inc i) 2).hom.dualMap φ) := by
  intro z
  have he : (chainOf B).iCycles 2 ≫ (inc i).f 2 ≫ a =
      (chainOf B).homologyπ 2 ≫ homologyMap (inc i) 2 ≫ ModuleCat.ofHom φ := by
    erw [← assoc,← cyclesMap_i,assoc,h.equation,← assoc,
      ← homologyπ_naturality,assoc]
  exact congr_hom he z
local instance rationalInjective (M : V) : CategoryTheory.Injective M :=
  Module.injective_object_of_injective_module ℚ M (inj := Module.injective_of_isSemisimpleRing ℚ M)
def classExt (B : Type) [TopologicalSpace B] (n : ℕ) :
    (chainOf B).X n ⟶ homologyOf B n :=
  CategoryTheory.Injective.factorThru ((chainOf B).homologyπ n)
    ((chainOf B).iCycles n)
lemma classExt_spec (n : ℕ) :
    (chainOf B).iCycles n ≫ classExt B n = (chainOf B).homologyπ n :=
  CategoryTheory.Injective.comp_factorThru _ _
lemma classExt_cycle (n : ℕ) (x : Q ⟶ (chainOf B).X (n+1))
    (hx : x ≫ (chainOf B).d (n+1) n = 0) :
    x ≫ classExt B (n+1) = (chainOf B).liftCycles x n (next_nat_succ n)
    hx ≫ (chainOf B).homologyπ (n+1) := by
  rw [← classExt_spec,← assoc,liftCycles_i]
def cochain (φ : Module.Dual ℚ (H2 Y)) : (chainOf Y).X 2 ⟶ Q :=
  classExt Y 2 ≫ ModuleCat.ofHom φ
lemma cochain_rep (φ : Module.Dual ℚ (H2 Y)) : Rep (cochain φ) φ :=
  fun z => congrArg φ (congr_hom (classExt_spec (B := Y) 2) z)
lemma exists_rep (φ : Module.Dual ℚ (H2 Y)) : ∃ a, Rep a φ :=
  ⟨_,cochain_rep φ⟩
end
section
variable {Y : Type} [TopologicalSpace Y] {a b : (chainOf Y).X 2 ⟶ Q}
    {φ : Module.Dual ℚ (H2 Y)}
lemma Rep.coboundary (ha : Rep a φ) (hb : Rep b φ) :
    ∃ v : (chainOf Y).X 1 ⟶ Q, (chainOf Y).d 2 1 ≫ v = a - b := by
  let K := chainOf Y
  have h : K.iCycles 2 ≫ (a-b) = 0 := by
    rw [comp_sub,ha.equation,hb.equation,sub_self]
  have ex : (ShortComplex.mk _ _ (K.iCycles_d 2 1)).Exact :=
    ShortComplex.exact_of_f_is_kernel _ (K.cyclesIsKernel 2 1 (next_nat_succ 1))
  have := rationalInjective Q
  exact ⟨_,ex.comp_descToInjective (a-b) h⟩
lemma Rep.iff_coboundary (ha : Rep a φ) :
    Rep b φ ↔ ∃ v : (chainOf Y).X 1 ⟶ Q,
      (chainOf Y).d 2 1 ≫ v = a - b := by
  refine ⟨ha.coboundary,?_⟩
  rintro ⟨v,hv⟩
  have he : (chainOf Y).iCycles 2 ≫ a = (chainOf Y).iCycles 2 ≫ b := by
    rw [← sub_eq_zero,← comp_sub,← hv,← assoc,iCycles_d,zero_comp]
  exact fun z => (congr_hom he.symm z).trans (ha z)
end
end Chiral.Relative
namespace Chiral
namespace AW
open AlgebraicTopology Simplicial
open CapHomology CapHomology.Mesh.Universal
variable {Y : TopCat.{0}}
lemma cap4_add (a b : (chains Y).X 2 ⟶ Q) : cap4 (a+b) = cap4 a + cap4 b := by
  apply gen_ext
  intro z
  rw [gen_cap4,comp_add,gen_cap4,gen_cap4,add_comp,
    comp_add]
lemma cap4_smul (r : ℚ) (a : (chains Y).X 2 ⟶ Q) : cap4 (r • a) = r • cap4 a := by
  apply gen_ext
  intro z
  rw [gen_cap4,comp_smul,gen_cap4,smul_comp,comp_smul]
end AW
namespace Relative
open CapHomology
variable {B : Type} [TopologicalSpace B]
lemma classExt_kills : (chainOf B).d 3 2 ≫ classExt B 2 = 0 := by
  rw [← toCycles_i,assoc,classExt_spec,toCycles_comp_homologyπ]
lemma classExt_eq (x y : Q ⟶ (chainOf B).X 2)
    (w : Q ⟶ (chainOf B).X 3)
    (hw : w ≫ (chainOf B).d 3 2 = x - y) :
    x ≫ classExt B 2 = y ≫ classExt B 2 := by
  rw [← sub_eq_zero,← sub_comp,← hw,assoc,classExt_kills,comp_zero]
lemma Rep.add {a b : (chainOf B).X 2 ⟶ Q} {φ ψ : Module.Dual ℚ (H2 B)}
    (ha : Rep a φ) (hb : Rep b ψ) : Rep (a+b) (φ+ψ) := by
  intro z
  exact congrArg₂ (· + ·) (ha z) (hb z)
lemma Rep.smul (r : ℚ) {a : (chainOf B).X 2 ⟶ Q}
    {φ : Module.Dual ℚ (H2 B)} (ha : Rep a φ) : Rep (r • a) (r • φ) := by
  intro z
  exact congrArg (fun v : ℚ => r • v) (ha z)
end Relative
end Chiral
namespace Chiral.AW
open AlgebraicTopology Simplicial
open CapHomology CapHomology.Mesh.Universal
section
variable {Y : TopCat.{0}}
lemma gen_d3 (z : simplices Y _⦋3⦌) :
    gen z ≫ (chains Y).d 3 2 =
      gen ((simplices Y).δ 0 z) - gen ((simplices Y).δ 1 z) +
      gen ((simplices Y).δ 2 z) - gen ((simplices Y).δ 3 z) := by
  erw [SSet.ιChainComplex_d]
  norm_num [Fin.sum_univ_succ]
  abel
lemma gen_d5 (z : simplices Y _⦋5⦌) :
    gen z ≫ (chains Y).d 5 4 =
      gen ((simplices Y).δ 0 z) - gen ((simplices Y).δ 1 z) +
      gen ((simplices Y).δ 2 z) - gen ((simplices Y).δ 3 z) +
      gen ((simplices Y).δ 4 z) - gen ((simplices Y).δ 5 z) := by
  erw [SSet.ιChainComplex_d]
  norm_num [Fin.sum_univ_succ]
  abel
lemma front_cocycle (a : (chains Y).X 2 ⟶ Q) (ha : (chains Y).d 3 2 ≫ a = 0)
    (z : simplices Y _⦋3⦌) :
    gen ((simplices Y).δ 0 z) ≫ a - gen ((simplices Y).δ 1 z) ≫ a +
      gen ((simplices Y).δ 2 z) ≫ a = gen ((simplices Y).δ 3 z) ≫ a := by
  have e : (gen z ≫ (chains Y).d 3 2) ≫ a = 0 := by
    rw [assoc,ha,comp_zero]
  rw [gen_d3,sub_comp,add_comp,sub_comp] at e
  exact sub_eq_zero.mp e
lemma cap_boundary (a : (chains Y).X 2 ⟶ Q) (ha : (chains Y).d 3 2 ≫ a = 0) :
    cap5 a ≫ (chains Y).d 3 2 = (chains Y).d 5 4 ≫ cap4 a := by
  apply gen_ext
  intro z
  rw [← assoc,gen_cap5,← assoc (gen z),gen_d5,assoc,assoc,
    gen_d3]
  simp only [add_comp,sub_comp,comp_add,
    comp_sub,gen_cap4,restrictions5]
  have e := congrArg (fun f => f ≫ gen ((simplices Y).δ 0 (back5 z))) (front_cocycle a ha (first z))
  simp only [add_comp,sub_comp,assoc] at e
  erw [e]
  rfl
end
section
variable {T : SSet.{0}} {Y : TopCat.{0}}
def front3 (z : T _⦋3⦌) : T _⦋2⦌ := T.δ 3 z
def back3 (z : T _⦋3⦌) : T _⦋1⦌ := T.δ 0 (T.δ 0 z)
def face4 (z : T _⦋4⦌) : T _⦋3⦌ := T.δ 4 z
lemma restrictions4 (z : T _⦋4⦌) (i : Fin 5) :
    front3 (T.δ i z) = T.δ (⟨min i.val 3,by omega⟩ : Fin 4) (face4 z) ∧
    back3 (T.δ i z) = T.δ (⟨i.val - 2,by omega⟩ : Fin 3) (back4 z) := by
  constructor
  all_goals
    simp only [front3, face4, back3, back4, SimplicialObject.δ, ← ConcreteCategory.comp_apply,
      ← Functor.map_comp, ← op_comp]
    congr 4
    ext x
    fin_cases i <;> fin_cases x <;> rfl
lemma gen_d2 (z : simplices Y _⦋2⦌) :
    gen z ≫ (chains Y).d 2 1 =
      gen ((simplices Y).δ 0 z) - gen ((simplices Y).δ 1 z) +
      gen ((simplices Y).δ 2 z) := by
  erw [SSet.ιChainComplex_d]
  norm_num [Fin.sum_univ_succ]
  abel
lemma gen_d4 (z : simplices Y _⦋4⦌) :
    gen z ≫ (chains Y).d 4 3 =
      gen ((simplices Y).δ 0 z) - gen ((simplices Y).δ 1 z) +
      gen ((simplices Y).δ 2 z) - gen ((simplices Y).δ 3 z) +
      gen ((simplices Y).δ 4 z) := by
  erw [SSet.ιChainComplex_d]
  norm_num [Fin.sum_univ_succ]
  abel
def cap3 (a : (chains Y).X 2 ⟶ Q) : (chains Y).X 3 ⟶ (chains Y).X 1 :=
  Sigma.desc (fun z : simplices Y _⦋3⦌ => gen (front3 z) ≫ a ≫ gen (back3 z))
lemma gen_cap3 (a : (chains Y).X 2 ⟶ Q) (z : simplices Y _⦋3⦌) :
    gen z ≫ cap3 a = gen (front3 z) ≫ a ≫ gen (back3 z) :=
  Sigma.ι_comp_desc (f := fun _ : simplices Y _⦋3⦌ => Q) _ z
end
section
variable {Y : TopCat.{0}}
lemma cap_boundary4 (a : (chains Y).X 2 ⟶ Q) (ha : (chains Y).d 3 2 ≫ a = 0) :
    cap4 a ≫ (chains Y).d 2 1 = (chains Y).d 4 3 ≫ cap3 a := by
  apply gen_ext
  intro z
  rw [← assoc,gen_cap4,← assoc (gen z),gen_d4,assoc,assoc,
    gen_d2]
  simp only [add_comp,sub_comp,comp_add,
    comp_sub,gen_cap3,restrictions4]
  have e := congrArg (fun f => f ≫ gen ((simplices Y).δ 0 (back4 z))) (front_cocycle a ha (face4 z))
  simp only [add_comp,sub_comp,assoc] at e
  erw [e]
  rfl
lemma cap4_closed (z : Q ⟶ (chains Y).X 4) (hz : z ≫ (chains Y).d 4 3 = 0)
    (a : (chains Y).X 2 ⟶ Q) (ha : (chains Y).d 3 2 ≫ a = 0) :
    (z ≫ cap4 a) ≫ (chains Y).d 2 1 = 0 := by
  rw [assoc,cap_boundary4 a ha,← assoc,hz,zero_comp]
lemma cap4_sub (a b : (chains Y).X 2 ⟶ Q) : cap4 (a - b) = cap4 a - cap4 b := by
  apply gen_ext
  intro z
  rw [gen_cap4,comp_sub,gen_cap4,gen_cap4,
    sub_comp,comp_sub]
end
section
variable {T : SSet.{0}} {Y : TopCat.{0}}
def edge3 (z : T _⦋3⦌) : T _⦋1⦌ := T.δ 2 (front3 z)
def edge4 (z : T _⦋4⦌) : T _⦋1⦌ := T.δ 2 (front4 z)
def tail3 (z : T _⦋3⦌) : T _⦋2⦌ := T.δ 0 z
def tail4 (z : T _⦋4⦌) : T _⦋3⦌ := T.δ 0 z
lemma edgeRestrictions (z : T _⦋4⦌) (i : Fin 5) :
    edge3 (T.δ i z) = T.δ (⟨min i.val 2,by omega⟩ : Fin 3) (front4 z) ∧
    tail3 (T.δ i z) = T.δ (⟨i.val - 1,by omega⟩ : Fin 4) (tail4 z) := by
  constructor
  all_goals
    simp only [edge3, front3, front4, tail3, tail4, SimplicialObject.δ, ← ConcreteCategory.comp_apply,
      ← Functor.map_comp, ← op_comp]
    congr 4
    ext x
    fin_cases i <;> fin_cases x <;> rfl
def primitive3 (b : (chains Y).X 1 ⟶ Q) : (chains Y).X 3 ⟶ (chains Y).X 2 :=
  Sigma.desc (fun z : simplices Y _⦋3⦌ => gen (edge3 z) ≫ b ≫ gen (tail3 z))
def primitive4 (b : (chains Y).X 1 ⟶ Q) : (chains Y).X 4 ⟶ (chains Y).X 3 :=
  Sigma.desc (fun z : simplices Y _⦋4⦌ => gen (edge4 z) ≫ b ≫ gen (tail4 z))
lemma gen_primitive3 (b : (chains Y).X 1 ⟶ Q) (z : simplices Y _⦋3⦌) :
    gen z ≫ primitive3 b = gen (edge3 z) ≫ b ≫ gen (tail3 z) :=
  Sigma.ι_comp_desc (f := fun _ : simplices Y _⦋3⦌ => Q) _ z
lemma gen_primitive4 (b : (chains Y).X 1 ⟶ Q) (z : simplices Y _⦋4⦌) :
    gen z ≫ primitive4 b = gen (edge4 z) ≫ b ≫ gen (tail4 z) :=
  Sigma.ι_comp_desc (f := fun _ : simplices Y _⦋4⦌ => Q) _ z
end
section
variable {Y : TopCat.{0}}
lemma primitive_htpy (b : (chains Y).X 1 ⟶ Q) :
    cap4 ((chains Y).d 2 1 ≫ b) =
      (chains Y).d 4 3 ≫ primitive3 b + primitive4 b ≫ (chains Y).d 3 2 := by
  apply gen_ext
  intro z
  rw [gen_cap4,assoc,← assoc,gen_d2,comp_add,
    ← assoc (gen z),gen_d4,← assoc (gen z),gen_primitive4,
    assoc,assoc,gen_d3]
  simp only [add_comp,sub_comp,comp_add,
    comp_sub,gen_primitive3,edgeRestrictions]
  let term (i : Fin 3) (j : Fin 4) :=
    gen ((simplices Y).δ i (front4 z)) ≫ b ≫ gen ((simplices Y).δ j (tail4 z))
  change term 0 0 - term 1 0 + term 2 0 =
    (term 0 0 - term 1 0 + term 2 1 - term 2 2 + term 2 3) +
    (term 2 0 - term 2 1 + term 2 2 - term 2 3)
  abel
lemma cap4_exact (z : Q ⟶ (chains Y).X 4) (hz : z ≫ (chains Y).d 4 3 = 0)
    (b : (chains Y).X 1 ⟶ Q) :
    ∃ w : Q ⟶ (chains Y).X 3, z ≫ cap4 ((chains Y).d 2 1 ≫ b) =
      w ≫ (chains Y).d 3 2 := by
  refine ⟨z ≫ primitive4 b,?_⟩
  rw [primitive_htpy,comp_add,← assoc,hz,zero_comp,
    zero_add,assoc]
end
end Chiral.AW
namespace Chiral.Relative
section
open CapHomology AW
section
variable {B : Type} [TopologicalSpace B] (t : Q ⟶ (chainOf B).X 4)
    (ht : t ≫ (chainOf B).d 4 3 = 0)
include ht in
lemma cap_representatives {a b : (chainOf B).X 2 ⟶ Q}
    {φ : Module.Dual ℚ (H2 B)} (ha : Rep a φ) (hb : Rep b φ) :
    (t ≫ cap4 a) ≫ classExt B 2 = (t ≫ cap4 b) ≫ classExt B 2 := by
  obtain ⟨v,hv⟩ := ha.coboundary hb
  obtain ⟨w,hw⟩ := cap4_exact t ht v
  apply classExt_eq _ _ w
  rw [← hw,hv,cap4_sub,comp_sub]
def capMap (ht : t ≫ (chainOf B).d 4 3 = 0) :
    Module.Dual ℚ (H2 B) →ₗ[ℚ] H2 B where
  toFun φ := ((t ≫ cap4 (cochain φ)) ≫ classExt B 2).hom (1 : ℚ)
  map_add' φ ψ := by
    rw [cap_representatives t ht (cochain_rep (φ+ψ))
      ((cochain_rep φ).add (cochain_rep ψ)),cap4_add,comp_add,
      add_comp]
    rfl
  map_smul' r φ := by
    rw [cap_representatives t ht (cochain_rep (r • φ)) ((cochain_rep φ).smul r),
      cap4_smul,comp_smul,smul_comp]
    rfl
lemma capMap_rep {a : (chainOf B).X 2 ⟶ Q} {φ : Module.Dual ℚ (H2 B)}
    (ha : Rep a φ) (hz : (t ≫ cap4 a) ≫ (chainOf B).d 2 1 = 0) :
    capMap t ht φ = ((chainOf B).liftCycles (t ≫ cap4 a) 1
      (next_nat_succ 1) hz ≫ (chainOf B).homologyπ 2) (1 : ℚ) := by
  change ((t ≫ cap4 (cochain φ)) ≫ classExt B 2).hom (1 : ℚ) = _
  rw [cap_representatives t ht (cochain_rep φ) ha,classExt_cycle 1 _ hz]
lemma capMap_eval {a b : (chainOf B).X 2 ⟶ Q}
    {φ ψ : Module.Dual ℚ (H2 B)} (ha : Rep a φ) (hb : Rep b ψ) :
    ψ (capMap t ht φ) = ((t ≫ cap4 a) ≫ b) (1 : ℚ) := by
  have hz := cap4_closed t ht a ha.closed
  let z := (chainOf B).liftCycles (t ≫ cap4 a) 1 (next_nat_succ 1) hz
  have he : z ≫ (chainOf B).iCycles 2 = t ≫ cap4 a := by
    unfold z
    rw [liftCycles_i]
  rw [capMap_rep t ht ha hz]
  exact (hb (z (1 : ℚ))).symm.trans (congrArg b.hom (congr_hom he (1 : ℚ)))
lemma capMap_congr (s : Q ⟶ (chainOf B).X 4)
    (hs : s ≫ (chainOf B).d 4 3 = 0)
    (w : Q ⟶ (chainOf B).X 5)
    (hw : w ≫ (chainOf B).d 5 4 = t - s) : capMap t ht = capMap s hs := by
  apply LinearMap.ext
  intro φ
  have h := cochain_rep φ
  have he : (t ≫ cap4 (cochain φ)) ≫ classExt B 2 = (s ≫ cap4 (cochain φ)) ≫ classExt B 2 := by
    apply classExt_eq _ _ (w ≫ cap5 (cochain φ))
    rw [assoc,cap_boundary _ h.closed,← assoc,hw,sub_comp]
  exact congr_hom he (1 : ℚ)
end
section
variable {B Y : Type} [TopologicalSpace B] [TopologicalSpace Y]
    (t : Q ⟶ (chainOf B).X 4) (ht : t ≫ (chainOf B).d 4 3 = 0)
def fourClass : Q ⟶ homologyOf B 4 :=
  (chainOf B).liftCycles t 3 (next_nat_succ 3) ht ≫
    (chainOf B).homologyπ 4
lemma capMap_homol (s : Q ⟶ (chainOf B).X 4)
    (hs : s ≫ (chainOf B).d 4 3 = 0)
    (h : fourClass t ht = fourClass s hs) : capMap t ht = capMap s hs := by
  let K := chainOf B
  obtain ⟨A,π,hπ,w,hw⟩ :=
    (K.liftCycles_comp_homologyπ_eq_iff_up_to_refinements 5 4 3
      (ChainComplex.prev ℕ 4) (next_nat_succ 3) t s ht hs).mp h
  let l := Projective.factorThru (𝟙 Q) π
  have hl : l ≫ π = 𝟙 Q := Projective.factorThru_comp _ _
  apply capMap_congr t ht s hs (l ≫ w)
  have eq := congrArg (fun f => l ≫ f) hw
  rw [comp_add,← assoc,hl,Category.id_comp,← assoc,hl,
    Category.id_comp,← assoc] at eq
  exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans eq.symm))
include ht in
lemma push_cycle (f : C(B,Y)) :
    (t ≫ (inc f).f 4) ≫ (chainOf Y).d 4 3 = 0 := by
  rw [assoc,(inc f).comm,← assoc,ht,zero_comp]
lemma capMap_natural (f : C(B,Y)) (φ : Module.Dual ℚ (H2 Y)) :
    capMap (t ≫ (inc f).f 4) (push_cycle t ht f) φ =
      (homologyMap (inc f) 2).hom (capMap t ht ((homologyMap (inc f) 2).hom.dualMap φ)) := by
  rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℚ]
  intro ψ
  rw [map_sub,sub_eq_zero]
  let F := (homologyMap (inc f) 2).hom
  change ψ (capMap _ _ φ) = (F.dualMap ψ) (capMap t ht (F.dualMap φ))
  obtain ⟨a,ha⟩ := exists_rep φ
  obtain ⟨b,hb⟩ := exists_rep ψ
  rw [capMap_eval _ _ ha hb,capMap_eval _ _ (ha.pull f) (hb.pull f)]
  unfold inc
  rw [assoc t,cap4_natural,← assoc t,assoc]
end
section
variable {B Y : Type} [TopologicalSpace B] [TopologicalSpace Y]
    (t : Q ⟶ (chainOf B).X 4) (ht : t ≫ (chainOf B).d 4 3 = 0)
    (s : Q ⟶ (chainOf B).X 4) (hs : s ≫ (chainOf B).d 4 3 = 0)
include ht hs in
lemma add_cycle : (t + s) ≫ (chainOf B).d 4 3 = 0 := by
  rw [add_comp,ht,hs,add_zero]
include ht in
lemma smul_cycle (r : ℚ) : (r • t) ≫ (chainOf B).d 4 3 = 0 := by
  rw [smul_comp,ht,smul_zero]
lemma capMap_add_cycle :
    capMap (t+s) (add_cycle t ht s hs) = capMap t ht + capMap s hs := by
  apply LinearMap.ext
  intro φ
  change (((t+s) ≫ cap4 (cochain φ)) ≫ classExt B 2).hom (1 : ℚ) = _
  rw [add_comp,add_comp]
  rfl
lemma capMap_smul_cycle (r : ℚ) :
    capMap (r • t) (smul_cycle t ht r) = r • capMap t ht := by
  apply LinearMap.ext
  intro φ
  change (((r • t) ≫ cap4 (cochain φ)) ≫ classExt B 2).hom (1 : ℚ) = _
  rw [smul_comp,smul_comp]
  rfl
end
end
section
open CapHomology
abbrev H4 (B : Type) [TopologicalSpace B] := homologyOf B 4
variable {B Y : Type} [TopologicalSpace B] [TopologicalSpace Y]
    (t : Q ⟶ (chainOf B).X 4) (ht : t ≫ (chainOf B).d 4 3 = 0)
    (s : Q ⟶ (chainOf B).X 4) (hs : s ≫ (chainOf B).d 4 3 = 0)
abbrev class4 : H4 B := (fourClass t ht).hom (1 : ℚ)
lemma class4_eq : class4 t ht = (t ≫ classExt B 4).hom (1 : ℚ) := by
  rw [classExt_cycle 3 t ht]
  rfl
lemma class4_add : class4 (t+s) (add_cycle t ht s hs) = class4 t ht + class4 s hs := by
  rw [class4_eq,class4_eq,class4_eq,add_comp]
  rfl
lemma class4_smul (r : ℚ) : class4 (r • t) (smul_cycle t ht r) = r • class4 t ht := by
  rw [class4_eq,class4_eq,smul_comp]
  rfl
abbrev push4 (f : C(B,Y)) : H4 B →ₗ[ℚ] H4 Y := (homologyMap (inc f) 4).hom
lemma push4_class4 (f : C(B,Y)) :
    push4 f (class4 t ht) = class4 (t ≫ (inc f).f 4) (push_cycle t ht f) := by
  have h : fourClass t ht ≫ homologyMap (inc f) 4 =
      fourClass (t ≫ (inc f).f 4) (push_cycle t ht f) := by
    rw [fourClass,assoc,homologyπ_naturality,← assoc,liftCycles_comp_cyclesMap]
    rfl
  exact congr_hom h (1 : ℚ)
lemma classExt_surj (n : ℕ) (u : homologyOf B (n+1)) :
    ∃ z : Q ⟶ (chainOf B).X (n+1), z ≫ (chainOf B).d (n+1) n = 0 ∧
      (z ≫ classExt B (n+1)).hom (1 : ℚ) = u := by
  let K := chainOf B
  let e : Q ⟶ K.homology (n+1) := ModuleCat.ofHom ((LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight u)
  let z := Projective.factorThru e (K.homologyπ (n+1))
  refine ⟨z ≫ K.iCycles (n+1),by rw [assoc,iCycles_d,comp_zero],?_⟩
  rw [assoc,classExt_spec,Projective.factorThru_comp]
  exact one_smul ℚ u
lemma exists_class4 (u : H4 B) :
    ∃ (t : Q ⟶ (chainOf B).X 4)
      (ht : t ≫ (chainOf B).d 4 3 = 0), class4 t ht = u := by
  obtain ⟨z,hz,e⟩ := classExt_surj 3 u
  exact ⟨z,hz,(class4_eq z hz).trans e⟩
def capOfClass (u : H4 B) : Module.Dual ℚ (H2 B) →ₗ[ℚ] H2 B :=
  capMap (exists_class4 u).choose (exists_class4 u).choose_spec.choose
lemma capOfClass_spec : capOfClass (class4 t ht) = capMap t ht := by
  unfold capOfClass
  apply capMap_homol
  exact ModuleCat.hom_ext (LinearMap.ext_ring (exists_class4 (class4 t ht)).choose_spec.choose_spec)
def capH4 (B : Type) [TopologicalSpace B] :
    H4 B →ₗ[ℚ] Module.Dual ℚ (H2 B) →ₗ[ℚ] H2 B where
  toFun := capOfClass
  map_add' x y := by
    obtain ⟨a,ha,rfl⟩ := exists_class4 x
    obtain ⟨b,hb,rfl⟩ := exists_class4 y
    rw [← class4_add,capOfClass_spec,capOfClass_spec,capOfClass_spec,capMap_add_cycle]
  map_smul' r x := by
    obtain ⟨a,ha,rfl⟩ := exists_class4 x
    rw [← class4_smul,capOfClass_spec,capOfClass_spec,capMap_smul_cycle]
    rfl
lemma capH4_class4 : capH4 B (class4 t ht) = capMap t ht := capOfClass_spec t ht
lemma capH4_natural (f : C(B,Y)) (u : H4 B) (φ : Module.Dual ℚ (H2 Y)) :
    capH4 Y (push4 f u) φ =
      pushAt 2 f (capH4 B u ((pushAt 2 f).dualMap φ)) := by
  obtain ⟨c,hc,rfl⟩ := exists_class4 u
  rw [push4_class4,capH4_class4,capH4_class4]
  exact capMap_natural c hc f φ
lemma capH4_push_eval (f : C(B,Y)) (u : H4 B) (φ ψ : Module.Dual ℚ (H2 Y)) :
    ψ (capH4 Y (push4 f u) φ) =
      (pushAt 2 f).dualMap ψ
        (capH4 B u ((pushAt 2 f).dualMap φ)) := by
  rw [capH4_natural]
  rfl
end
end Chiral.Relative
namespace DoubleCyl
open Set
section
variable {L W A : Type} [TopologicalSpace L] [TopologicalSpace W] [TopologicalSpace A]
    (f : C(L,W)) (g : C(L,A))
section
abbrev J := ↥(Ioo (0 : I) 1)
def D (_ : C(L,W)) (_ : C(L,A)) : Type := W ⊕ A ⊕ (L × J)
def left (w : W) : D f g := Sum.inl w
def right (a : A) : D f g := Sum.inr (.inl a)
def center (l : L) (t : J) : D f g := Sum.inr (.inr (l,t))
def mid (z : L × I) : D f g :=
  if h : z.2 = 0 then left f g (f z.1) else
    if k : z.2 = 1 then right f g (g z.1) else
      center f g z.1 ⟨z.2, lt_of_le_of_ne unitInterval.nonneg' (Ne.symm h),
        lt_of_le_of_ne unitInterval.le_one' k⟩
def π : W ⊕ A ⊕ (L × I) → D f g :=
  Sum.elim (left f g) (Sum.elim (right f g) (mid f g))
instance : TopologicalSpace (D f g) := TopologicalSpace.coinduced (π f g) inferInstance
@[simp] lemma mid_zero (l : L) : mid f g (l,0) = left f g (f l) := by simp [mid]
@[simp] lemma mid_one (l : L) : mid f g (l,1) = right f g (g l) := by simp [mid]
@[simp] lemma mid_center (l : L) (t : J) : mid f g (l,t.val) = center f g l t := by
  simp [mid,t.prop.1.ne',t.prop.2.ne]
lemma cases {P : D f g → Prop} (x : D f g)
    (hw : ∀ w, P (left f g w)) (ha : ∀ a, P (right f g a))
    (hz : ∀ l t, P (center f g l t)) : P x := by
  change W ⊕ A ⊕ (L × J) at x
  rcases x with w|a|⟨l,t⟩
  · exact hw w
  · exact ha a
  · exact hz l t
lemma quotient : IsQuotientMap (π f g) := by
  refine ⟨⟨rfl⟩,?_⟩
  intro x
  apply cases f g x
  · exact fun w => ⟨.inl w,rfl⟩
  · exact fun a => ⟨.inr (.inl a),rfl⟩
  · exact fun l t => ⟨.inr (.inr (l,t.val)),mid_center f g l t⟩
lemma left_cont : Continuous (left f g) := (quotient f g).continuous.comp continuous_inl
lemma right_cont : Continuous (right f g) :=
  (quotient f g).continuous.comp (continuous_inr.comp continuous_inl)
lemma mid_cont : Continuous (mid f g) :=
  (quotient f g).continuous.comp (continuous_inr.comp continuous_inr)
lemma center_cont : Continuous (fun z : L × J => center f g z.1 z.2) := by
  simpa only [Function.comp_def,mid_center] using
    (mid_cont f g).comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd) :
      Continuous (fun z : L × J => (z.1,z.2.val)))
instance compact [CompactSpace L] [CompactSpace W] [CompactSpace A] : CompactSpace (D f g) :=
  (quotient f g).surjective.compactSpace (quotient f g).continuous
variable {Z : Type} [TopologicalSpace Z]
lemma continuous_iff (h : D f g → Z) : Continuous h ↔
    Continuous (h ∘ left f g) ∧ Continuous (h ∘ right f g) ∧ Continuous (h ∘ mid f g) := by
  rw [(quotient f g).continuous_iff]
  rw [continuous_sum_dom,continuous_sum_dom]
  rfl
variable (a : C(W,Z)) (b : C(A,Z)) (c : C(L × I,Z))
    (h0 : ∀ l, c (l,0) = a (f l)) (h1 : ∀ l, c (l,1) = b (g l))
def eval : D f g → Z :=
  Sum.elim a (Sum.elim b (fun z : L × J => c (z.1,z.2.val)))
include h0 h1 in
lemma eval_mid (z : L × I) : eval f g a b c (mid f g z) = c z := by
  rcases z with ⟨l,t⟩
  by_cases h : t = 0
  · subst t; rw [mid_zero, h0]; rfl
  by_cases k : t = 1
  · subst t; rw [mid_one, h1]; rfl
  simp [mid,h,k,center,eval]
def desc (_h0 : ∀ l, c (l,0) = a (f l)) (_h1 : ∀ l, c (l,1) = b (g l)) : C(D f g,Z) :=
  ⟨eval f g a b c,by
    rw [continuous_iff]
    exact ⟨a.continuous,b.continuous,by
      rw [show eval f g a b c ∘ mid f g = c from funext (eval_mid f g a b c _h0 _h1)]
      exact c.continuous⟩⟩
@[simp] lemma desc_left (w : W) : desc f g a b c h0 h1 (left f g w) = a w := rfl
@[simp] lemma desc_right (y : A) : desc f g a b c h0 h1 (right f g y) = b y := rfl
@[simp] lemma desc_mid (z : L × I) : desc f g a b c h0 h1 (mid f g z) = c z :=
  eval_mid f g a b c h0 h1 z
end
def level : D f g → I :=
  desc f g (constMap _ 0) (constMap _ 1)
    ⟨Prod.snd,continuous_snd⟩ (fun _ => rfl) (fun _ => rfl)
lemma level_cont : Continuous (level f g) := ContinuousMap.continuous _
@[simp] lemma level_left (w : W) : level f g (left f g w) = 0 := rfl
@[simp] lemma level_right (a : A) : level f g (right f g a) = 1 := rfl
@[simp] lemma level_mid (z : L × I) : level f g (mid f g z) = z.2 := desc_mid _ _ _ _ _ _ _ _
@[simp] lemma level_center (l : L) (t : J) : level f g (center f g l t) = t.val := rfl
def U := {x | level f g x ≠ 1}
def V := {x | level f g x ≠ 0}
lemma openU : IsOpen (U f g) := isOpen_ne_fun (level_cont f g) continuous_const
lemma openV : IsOpen (V f g) := isOpen_ne_fun (level_cont f g) continuous_const
lemma union : U f g ∪ V f g = univ := by
  ext x
  simp only [U,V,mem_union,mem_ofPred_eq,mem_univ,iff_true]
  by_cases h : level f g x = 0
  · exact Or.inl (by rw [h]; exact zero_ne_one)
  · exact Or.inr h
@[simp] lemma left_mem (w : W) : left f g w ∈ U f g := zero_ne_one
@[simp] lemma right_mem (a : A) : right f g a ∈ V f g := one_ne_zero
@[simp] lemma right_not_mem (a : A) : right f g a ∉ U f g := fun h => h rfl
@[simp] lemma left_not_mem (w : W) : left f g w ∉ V f g := fun h => h rfl
@[simp] lemma mid_mem_U (z : L × I) : mid f g z ∈ U f g ↔ z.2 ≠ 1 := by simp [U]
@[simp] lemma mid_mem_V (z : L × I) : mid f g z ∈ V f g ↔ z.2 ≠ 0 := by simp [V]
lemma open_iff (s : Set (D f g)) : IsOpen s ↔ IsOpen (left f g ⁻¹' s) ∧
    IsOpen (right f g ⁻¹' s) ∧ IsOpen (mid f g ⁻¹' s) := by
  rw [← (quotient f g).isOpen_preimage,isOpen_sum_iff,isOpen_sum_iff]
  rfl
lemma preim_sub {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set Y} (hs : IsOpen S) {j : X → Y} (hj : Continuous j) {T : Set ↥S}
    (ht : IsOpen (S.restrictPreimage j ⁻¹' T)) : IsOpen (j ⁻¹' (Subtype.val '' T)) := by
  rw [← image_val_preimage_restrictPreimage]
  exact (hs.preimage hj).isOpenMap_subtypeVal _ ht
lemma cont_part {Z : Type} [TopologicalSpace Z] {S : Set (D f g)}
    (hs : IsOpen S) (a : ↥S → Z)
    (hl : Continuous (a ∘ S.restrictPreimage (left f g)))
    (hr : Continuous (a ∘ S.restrictPreimage (right f g)))
    (hm : Continuous (a ∘ S.restrictPreimage (mid f g))) :
    Continuous a := by
  apply continuous_def.mpr
  intro s h
  apply hs.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen.mpr
  exact (open_iff f g _).mpr ⟨preim_sub hs (left_cont f g) (h.preimage hl),
    preim_sub hs (right_cont f g) (h.preimage hr),
    preim_sub hs (mid_cont f g) (h.preimage hm)⟩
def rawU (x : ↥(U f g)) : W := by
  rcases x with ⟨x,h⟩
  change W ⊕ A ⊕ (L × J) at x
  rcases x with w|a|⟨l,t⟩
  · exact w
  · exact False.elim (right_not_mem f g a h)
  · exact f l
lemma rawU_mid (z : L × I) (h : mid f g z ∈ U f g) :
    rawU f g ⟨mid f g z,h⟩ = f z.1 := by
  have ht := (mid_mem_U f g z).mp h
  unfold mid
  split_ifs <;> rfl
def rU : C(↥(U f g),W) := ⟨rawU f g,by
  apply cont_part f g (openU f g)
  · exact continuous_subtypeVal
  · have : IsEmpty (↥(right f g ⁻¹' U f g)) := ⟨fun x => right_not_mem f g x.val x.prop⟩
    exact continuous_of_const fun x => isEmptyElim x
  · refine (f.continuous.comp (continuous_fst.comp continuous_subtypeVal)).congr ?_
    intro z
    exact (rawU_mid f g z.val z.prop).symm⟩
@[simp] lemma rU_left (x : W) (h : left f g x ∈ U f g) :
    rU f g ⟨left f g x,h⟩ = x := rfl
def sectionU : C(W,↥(U f g)) :=
  ⟨fun x => ⟨left f g x,left_mem f g x⟩,(left_cont f g).subtype_mk _⟩
def rawV (x : ↥(V f g)) : A := by
  rcases x with ⟨x,h⟩
  change W ⊕ A ⊕ (L × J) at x
  rcases x with w|a|⟨l,t⟩
  · exact False.elim (left_not_mem f g w h)
  · exact a
  · exact g l
lemma rawV_mid (z : L × I) (h : mid f g z ∈ V f g) :
    rawV f g ⟨mid f g z,h⟩ = g z.1 := by
  have ht := (mid_mem_V f g z).mp h
  unfold mid
  split_ifs <;> first | rfl | contradiction
def rV : C(↥(V f g),A) := ⟨rawV f g,by
  apply cont_part f g (openV f g)
  · have : IsEmpty (↥(left f g ⁻¹' V f g)) := ⟨fun x => left_not_mem f g x.val x.prop⟩
    exact continuous_of_const fun x => isEmptyElim x
  · exact continuous_subtypeVal
  · refine (g.continuous.comp (continuous_fst.comp continuous_subtypeVal)).congr ?_
    intro z
    exact (rawV_mid f g z.val z.prop).symm⟩
@[simp] lemma rV_right (x : A) (h : right f g x ∈ V f g) :
    rV f g ⟨right f g x,h⟩ = x := rfl
def sectionV : C(A,↥(V f g)) :=
  ⟨fun x => ⟨right f g x,right_mem f g x⟩,(right_cont f g).subtype_mk _⟩
def rawO (x : ↥(U f g ∩ V f g)) : L := by
  rcases x with ⟨x,h⟩
  change W ⊕ A ⊕ (L × J) at x
  rcases x with w|a|⟨l,t⟩
  · exact False.elim (left_not_mem f g w h.2)
  · exact False.elim (right_not_mem f g a h.1)
  · exact l
lemma rawO_mid (z : L × I) (h : mid f g z ∈ U f g ∩ V f g) :
    rawO f g ⟨mid f g z,h⟩ = z.1 := by
  have h₀ := (mid_mem_V f g _).mp h.2
  have h₁ := (mid_mem_U f g _).mp h.1
  simp only [mid, dite_eq_right h₀, dite_eq_right h₁]
  rfl
def rO : C(↥(U f g ∩ V f g),L) := ⟨rawO f g,by
  apply cont_part f g ((openU f g).inter (openV f g))
  · have : IsEmpty (↥(left f g ⁻¹' (U f g ∩ V f g))) :=
      ⟨fun x => left_not_mem f g x.val x.prop.2⟩
    exact continuous_of_const fun x => isEmptyElim x
  · have : IsEmpty (↥(right f g ⁻¹' (U f g ∩ V f g))) :=
      ⟨fun x => right_not_mem f g x.val x.prop.1⟩
    exact continuous_of_const fun x => isEmptyElim x
  · refine (continuous_fst.comp continuous_subtypeVal).congr ?_
    intro z
    exact (rawO_mid f g z.val z.prop).symm⟩
@[simp] lemma rO_mid (z : L × I) (h : mid f g z ∈ U f g ∩ V f g) :
    rO f g ⟨mid f g z,h⟩ = z.1 := rawO_mid f g z h
def band : ↥(U f g ∩ V f g) ≃ₜ (L × J) where
  toFun x := (rO f g x,⟨level f g x.val, lt_of_le_of_ne unitInterval.nonneg' (Ne.symm x.prop.2),
      lt_of_le_of_ne unitInterval.le_one' x.prop.1⟩)
  invFun z := ⟨center f g z.1 z.2,z.2.prop.2.ne,z.2.prop.1.ne'⟩
  left_inv := by
    rintro ⟨x,h⟩
    change W ⊕ A ⊕ (L × J) at x
    rcases x with w|a|⟨l,t⟩
    · exact False.elim (left_not_mem f g w h.2)
    · exact False.elim (right_not_mem f g a h.1)
    · rfl
  right_inv _ := rfl
  continuous_toFun := (rO f g).continuous.prodMk
    (((level_cont f g).comp continuous_subtypeVal).subtype_mk _)
  continuous_invFun := (center_cont f g).subtype_mk _
private def interval : J ≃ₜ ↥(Ioo (0 : ℝ) 1) where
  toFun t := ⟨t.val.val,t.prop⟩
  invFun t := ⟨⟨t.val,t.prop.1.le,t.prop.2.le⟩,t.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
def overlap : ↥(U f g ∩ V f g) ≃ₕ L := by
  have : ContractibleSpace ↥(Ioo (0 : ℝ) 1) :=
    (convex_Ioo _ _).contractibleSpace (nonempty_Ioo.mpr zero_lt_one)
  have : ContractibleSpace J := interval.contractibleSpace
  exact (band f g).toHomotopyEquiv.trans
    (CapHomology.contractRight _ _)
private def sep {X : Type} [TopologicalSpace X] (x y : X) : Prop :=
  ∃ u v, IsOpen u ∧ IsOpen v ∧ x ∈ u ∧ y ∈ v ∧ Disjoint u v
private lemma separate {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {x y : X} {a : X → Y} (h : Continuous a) (hne : a x ≠ a y) : sep x y := by
  obtain ⟨u,v,hu,hv,hx,hy,hd⟩ := t2_separation hne
  exact ⟨a ⁻¹' u,a ⁻¹' v,hu.preimage h,hv.preimage h,hx,hy,
    Set.disjoint_left.mpr (fun _ ha hb => Set.disjoint_left.mp hd ha hb)⟩
private lemma separatePart {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {x y : X} {S : Set X} (hs : IsOpen S) (hx : x ∈ S) (hy : y ∈ S) (a : C(↥S,Y))
    (hne : a ⟨x,hx⟩ ≠ a ⟨y,hy⟩) : sep x y := by
  obtain ⟨u,v,hu,hv,hxu,hyv,hd⟩ := separate a.continuous hne
  exact ⟨_,_,hs.isOpenMap_subtypeVal _ hu,hs.isOpenMap_subtypeVal _ hv,
    ⟨_,hxu,rfl⟩,⟨_,hyv,rfl⟩,disjoint_image_of_injective Subtype.val_injective hd⟩
instance hausdorff [T2Space W] [T2Space L] [T2Space A] : T2Space (D f g) := by
  apply (t2Space_iff _).mpr
  intro x y hne
  by_cases eq : level f g x = level f g y
  · revert hne eq
    apply cases f g x
    · intro w
      apply cases f g y
      · intro w' h _
        exact separatePart (openU f g) (left_mem f g w) (left_mem f g w') (rU f g)
          (fun e => h (congrArg (left f g) e))
      · exact fun _ _ e => False.elim (zero_ne_one e)
      · exact fun _ t _ e => False.elim (t.prop.1.ne e)
    · intro a
      apply cases f g y
      · exact fun _ _ e => False.elim (one_ne_zero e)
      · intro a' h _
        exact separatePart (openV f g) (right_mem f g a) (right_mem f g a') (rV f g)
          (fun e => h (congrArg (right f g) e))
      · exact fun _ t _ e => False.elim (t.prop.2.ne' e)
    · intro l t
      apply cases f g y
      · exact fun _ _ e => False.elim (t.prop.1.ne' e)
      · exact fun _ _ e => False.elim (t.prop.2.ne e)
      · intro l' t' h e
        have et : t = t' := Subtype.ext e
        subst t'
        exact separatePart (x := center f g l t) (y := center f g l' t)
          ((openU f g).inter (openV f g)) ⟨t.prop.2.ne,t.prop.1.ne'⟩
          ⟨t.prop.2.ne,t.prop.1.ne'⟩ (rO f g)
          (fun eq => h (congrArg (fun b => center f g b t) eq))
  · exact separate (level_cont f g) eq
section
variable (θ : C(I × I,I))
def pathMap : C(L × I,C(I,D f g)) :=
  ContinuousMap.curry (⟨fun z => mid f g (z.1.1,θ (z.2,z.1.2)),
    (mid_cont f g).comp ((continuous_fst.comp continuous_fst).prodMk
      (θ.continuous.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))⟩ :
        C((L × I) × I,D f g))
def slide : D f g → C(I,D f g) := eval f g
  ⟨fun w => constMap I (left f g w),ContinuousMap.continuous_const'.comp (left_cont f g)⟩
  ⟨fun a => constMap I (right f g a),ContinuousMap.continuous_const'.comp (right_cont f g)⟩
  (pathMap f g θ)
@[simp] lemma slide_left (w : W) (s : I) : slide f g θ (left f g w) s = left f g w := rfl
@[simp] lemma slide_right (a : A) (s : I) : slide f g θ (right f g a) s = right f g a := rfl
lemma slide_center (l : L) (t : J) (s : I) :
    slide f g θ (center f g l t) s = mid f g (l,θ (s,t.val)) := rfl
lemma slide_cont {S : Set (D f g)} (hs : IsOpen S)
    (h₀ : ∀ l, left f g (f l) ∈ S → ∀ s, θ (s,0) = 0)
    (h₁ : ∀ l, right f g (g l) ∈ S → ∀ s, θ (s,1) = 1) :
    Continuous (fun x : ↥S => slide f g θ x.val) := by
  apply cont_part f g hs
  · exact ContinuousMap.continuous_const'.comp ((left_cont f g).comp continuous_subtypeVal)
  · exact ContinuousMap.continuous_const'.comp ((right_cont f g).comp continuous_subtypeVal)
  · refine ((pathMap f g θ).continuous.comp continuous_subtypeVal).congr ?_
    rintro ⟨⟨l,t⟩,h⟩
    change mid f g (l,t) ∈ S at h
    apply map_ext
    intro s
    change mid f g (l,θ (s,t)) = slide f g θ (mid f g (l,t)) s
    by_cases ht : t = 0
    · subst t
      rw [mid_zero] at h
      rw [h₀ l h s, mid_zero, slide_left]
    by_cases ht' : t = 1
    · subst t
      rw [mid_one] at h
      rw [h₁ l h s, mid_one, slide_right]
    simp only [mid, dite_eq_right ht, dite_eq_right ht']
    rfl
lemma slide_id (hθ : ∀ t, θ (1,t) = t) (x : D f g) : slide f g θ x 1 = x := by
  apply cases f g x
  · intro w; rfl
  · intro a; rfl
  · intro l t; rw [slide_center,hθ,mid_center]
def deform {S : Set (D f g)} (r : C(↥S,↥S))
    (hc : Continuous (fun x : ↥S => slide f g θ x.val))
    (hm : ∀ (x : ↥S) (s : I), slide f g θ x.val s ∈ S)
    (hθ : ∀ t, θ (1,t) = t)
    (hr : ∀ x : ↥S, slide f g θ x.val 0 = (r x).val) :
    r.Homotopy (idMap ↥S) where
  toFun z := ⟨slide f g θ z.2.val z.1, hm z.2 z.1⟩
  continuous_toFun := ((hc.comp continuous_snd).eval continuous_fst).subtype_mk _
  map_zero_left x := Subtype.ext (hr x)
  map_one_left x := Subtype.ext (slide_id f g θ hθ x.val)
def towardU : C(I × I,I) := ⟨fun p => p.1 * p.2, continuous_fst.mul continuous_snd⟩
def towardV : C(I × I,I) := ⟨fun p => σ (p.1 * σ p.2), unitInterval.continuous_symm.comp
  (continuous_fst.mul (unitInterval.continuous_symm.comp continuous_snd))⟩
@[simp] lemma towardU_apply (s t : I) : towardU (s,t) = s * t := rfl
@[simp] lemma towardV_apply (s t : I) : towardV (s,t) = σ (s * σ t) := rfl
def homotopyU : ((sectionU f g).comp (rU f g)).Homotopy (idMap _) := by
  refine deform f g towardU _ (slide_cont f g _ (openU f g)
    (fun _ _ s => by simp) (fun l h => False.elim (right_not_mem f g (g l) h))) ?_
    (fun t => by simp) ?_
  · rintro ⟨x,h⟩ s
    revert h
    change x ∈ U f g → slide f g towardU x s ∈ U f g
    apply cases f g x
    · exact fun w _ => left_mem f g w
    · exact fun a h => False.elim (right_not_mem f g a h)
    · intro l t _
      rw [slide_center,mid_mem_U]
      exact (lt_of_le_of_lt unitInterval.mul_le_right t.prop.2).ne
  · rintro ⟨x,h⟩
    change W ⊕ A ⊕ (L × J) at x
    rcases x with w|a|⟨l,t⟩
    · rfl
    · exact False.elim (right_not_mem f g a h)
    · change slide f g towardU (center f g l t) 0 = left f g (f l)
      simp [slide_center]
def eU : ↥(U f g) ≃ₕ W where
  toFun := rU f g
  invFun := sectionU f g
  left_inv := ⟨homotopyU f g⟩
  right_inv := Homotopic.refl _
def homotopyV : ((sectionV f g).comp (rV f g)).Homotopy (idMap _) := by
  refine deform f g towardV _ (slide_cont f g _ (openV f g)
    (fun l h => False.elim (left_not_mem f g (f l) h)) (fun _ _ s => by simp)) ?_
    (fun t => by simp) ?_
  · rintro ⟨x,h⟩ s
    revert h
    change x ∈ V f g → slide f g towardV x s ∈ V f g
    apply cases f g x
    · exact fun w h => False.elim (left_not_mem f g w h)
    · exact fun a _ => right_mem f g a
    · intro l t _
      rw [slide_center,mid_mem_V]
      change σ (s * σ t.val) ≠ 0
      rw [Ne,unitInterval.symm_eq_zero]
      exact (lt_of_le_of_lt unitInterval.mul_le_right
        (show σ t.val < 1 by
          simpa only [unitInterval.symm_zero] using unitInterval.strictAnti_symm t.prop.1)).ne
  · rintro ⟨x,h⟩
    change W ⊕ A ⊕ (L × J) at x
    rcases x with w|a|⟨l,t⟩
    · exact False.elim (left_not_mem f g w h)
    · rfl
    · change slide f g towardV (center f g l t) 0 = right f g (g l)
      simp [slide_center]
def eV : ↥(V f g) ≃ₕ A where
  toFun := rV f g
  invFun := sectionV f g
  left_inv := ⟨homotopyV f g⟩
  right_inv := Homotopic.refl _
end
end
end DoubleCyl
namespace CapHomology
open AlgebraicTopology Simplicial
open Cuts
namespace Components
variable {X : Type} [TopologicalSpace X] {k n : ℕ}
def label (x : S (Fin k × X) _⦋n⦌) : Fin k :=
  (value x (Convexity.StdSimplex.single 0)).1
lemma label_eq (x : S (Fin k × X) _⦋n⦌) (u : Mesh.Delta n) :
    label x = (value x u).1 :=
  (continuous_fst.comp (value x).continuous).isConst_of_preconnectedSpace _ _

lemma label_face (x : S (Fin k × X) _⦋n+1⦌) (i : Fin (n+2)) :
    label ((S (Fin k × X)).δ i x) = label x :=
  (label_eq x (Convexity.StdSimplex.map i.succAbove (Convexity.StdSimplex.single 0))).symm
abbrev space (k : ℕ) (X : Type) [TopologicalSpace X] := TopCat.of (Fin k × X)
def incl (X : Type) [TopologicalSpace X] (i : Fin k) : TopCat.of X ⟶ space k X :=
  ofHom ⟨fun a => (i,a),continuous_const.prodMk continuous_id⟩
def proj (k : ℕ) (X : Type) [TopologicalSpace X] : space k X ⟶ TopCat.of X :=
  ofHom ⟨Prod.snd,continuous_snd⟩
def cutF (X : Type) [TopologicalSpace X] (i : Fin k) (n : ℕ) :
    (chains (space k X)).X n ⟶ (chains (space k X)).X n :=
  Sigma.desc (fun x : S (Fin k × X) _⦋n⦌ =>
    if label x = i then (S (Fin k × X)).ιChainComplex x else 0)
lemma ι_cutF (i : Fin k) (x : S (Fin k × X) _⦋n⦌) :
    (S (Fin k × X)).ιChainComplex x ≫ cutF X i n =
      if label x = i then (S (Fin k × X)).ιChainComplex x else 0 :=
  Sigma.ι_comp_desc (f := fun _ : S (Fin k × X) _⦋n⦌ => Q) _ x
lemma cut_comm (X : Type) [TopologicalSpace X] (i : Fin k) (n : ℕ) :
    cutF X i (n+1) ≫ (chains (space k X)).d (n+1) n =
    (chains (space k X)).d (n+1) n ≫ cutF X i n := by
  apply SSet.chainComplex_hom_ext (X := S (Fin k × X)) (R := Q)
  intro x
  erw [← assoc,ι_cutF,← assoc,SSet.ιChainComplex_d,sum_comp]
  by_cases h : label x = i
  · rw [ite_eq_left h]
    erw [SSet.ιChainComplex_d]
    apply Finset.sum_congr rfl
    intro j _
    erw [Preadditive.zsmul_comp,ι_cutF,label_face,ite_eq_left h]
    rfl
  · erw [ite_eq_right h,zero_comp]
    symm
    apply Finset.sum_eq_zero
    intro j _
    erw [Preadditive.zsmul_comp,ι_cutF,label_face,ite_eq_right h]
    exact zsmul_zero _
def cut (X : Type) [TopologicalSpace X] (i : Fin k) :
    chains (space k X) ⟶ chains (space k X) where
  f := cutF X i
  comm' m n h := by
    rw [ComplexShape.down_Rel] at h
    subst m
    exact cut_comm X i n
def take (X : Type) [TopologicalSpace X] (i : Fin k) :
    chains (space k X) ⟶ chainOf X := cut X i ≫ singular.map (proj k X)
lemma proj_incl (x : S (Fin k × X) _⦋n⦌) :
    (TopCat.toSSet.map (incl X (label x))).app _
      ((TopCat.toSSet.map (proj k X)).app _ x) = x := by
  apply ((space k X).toSSetObjEquiv _).injective
  apply map_ext
  intro z
  exact Prod.ext (label_eq x z) rfl
lemma ι_take (i : Fin k) (x : S (Fin k × X) _⦋n⦌) :
    (S (Fin k × X)).ιChainComplex x ≫ (take X i ≫ singular.map (incl X i)).f n =
    if label x = i then (S (Fin k × X)).ιChainComplex x else 0 := by
  unfold take
  erw [comp_f,comp_f,← assoc,← assoc,ι_cutF]
  by_cases h : label x = i
  · subst i
    rw [ite_eq_left rfl]
    erw [SSet.ι_chainComplexMap_f,SSet.ι_chainComplexMap_f,proj_incl]
  · erw [ite_eq_right h,zero_comp,zero_comp]
    rfl
lemma reassemble (k : ℕ) (X : Type) [TopologicalSpace X] :
    ∑ i : Fin k, take X i ≫ singular.map (incl X i) = 𝟙 (chains (space k X)) := by
  apply HomologicalComplex.Hom.ext
  funext m
  let ev := HomologicalComplex.eval V (.down ℕ) m
  change ev.map (∑ i : Fin k, take X i ≫ singular.map (incl X i)) = ev.map (𝟙 _)
  rw [ev.map_sum,ev.map_id]
  apply SSet.chainComplex_hom_ext (X := S (Fin k × X)) (R := Q)
  intro x
  erw [Preadditive.comp_sum, Category.comp_id]
  change ∑ i : Fin k, (S (Fin k × X)).ιChainComplex x ≫
    (take X i ≫ singular.map (incl X i)).f m = _
  simp only [ι_take]
  have he : ∑ i : Fin k, (if label x = i then (S (Fin k × X)).ιChainComplex (R := Q) x else 0) =
      (S (Fin k × X)).ιChainComplex x := by simp
  exact he
lemma homol_reassemble (k : ℕ) (X : Type) [TopologicalSpace X] (n : ℕ) :
    ∑ i : Fin k, homologyMap (take X i) n ≫ homologyMap (singular.map (incl X i)) n =
      𝟙 ((chains (space k X)).homology n) := by
  let H := homologyFunctor V (.down ℕ) n
  have h := congrArg H.map (reassemble k X)
  rw [H.map_sum,H.map_id] at h
  simp only [← homologyMap_comp]
  exact h
lemma rank_of_splitting {A B : V} (k : ℕ) (p : Fin k → (A ⟶ B))
    (q : Fin k → (B ⟶ A)) (hr : ∑ i : Fin k, p i ≫ q i = 𝟙 A)
    (hb : AtMost B 1) : AtMost A k := by
  have := hb.finite
  let f : A →ₗ[ℚ] (Fin k → B) := LinearMap.pi (fun i => (p i).hom)
  have inj : Injective f := by
    intro a b h
    have h₁ := congr_hom hr a
    have h₂ := congr_hom hr b
    change (∑ i, p i ≫ q i).hom a = a at h₁
    change (∑ i, p i ≫ q i).hom b = b at h₂
    rw [ModuleCat.hom_sum, LinearMap.sum_apply] at h₁ h₂
    refine h₁.symm.trans (Eq.trans ?_ h₂)
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (q i).hom (congrFun h i)
  refine ⟨Module.Finite.of_injective f inj,
    (LinearMap.finrank_le_finrank_of_injective inj).trans ?_⟩
  rw [Module.finrank_pi_fintype]
  simpa using (Finset.sum_le_sum (s := Finset.univ)
    (f := fun _ : Fin k => finrank ℚ B) (g := fun _ => 1)
    (fun _ _ => hb.rank))
lemma bound (k n : ℕ) (X : Type) [TopologicalSpace X]
    (h : AtMost (homologyOf X n) 1) :
    AtMost ((chains (space k X)).homology n) k :=
  rank_of_splitting k (fun i => homologyMap (take X i) n)
    (fun i => homologyMap (singular.map (incl X i)) n) (homol_reassemble k X n) h
end Components
lemma componentBound (k : ℕ) :
    AtMost (homologyOf (Fin k × S1) 1) k := by
  exact Components.bound k 1 S1 Mesh.circleBound
end CapHomology
end
noncomputable section
open LensTower DiskCaps
open Set
namespace Filling
section Covering
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {p : X → Y}
lemma closedMapFiniteCover (hp : IsCoveringMap p)
    (hf : ∀ y, (p ⁻¹' {y}).Finite) : IsClosedMap p := by
  intro S hS
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro y hy
  obtain ⟨_,U,hyU,hu,_,e,he⟩ := hp y
  have : Finite (p ⁻¹' {y}) := hf y
  let R := (fun a : U × (p ⁻¹' {y}) => (e.symm a).val) ⁻¹' S
  have hr := hS.preimage (continuous_subtypeVal.comp e.symm.continuous)
  have hc := isClosedMap_fst_of_compactSpace _ hr
  have hiff (w : U) : w ∈ Prod.fst '' R ↔ w.val ∈ p '' S := by
    constructor
    · rintro ⟨a,ha,rfl⟩
      refine ⟨(e.symm a).val,ha,?_⟩
      rw [← he,e.apply_symm_apply]
    · rintro ⟨x,hx,hpx⟩
      let z : p ⁻¹' U := ⟨x,by rw [mem_preimage,hpx]; exact w.prop⟩
      refine ⟨e z,?_,Subtype.ext ((he z).trans hpx)⟩
      change (e.symm (e z)).val ∈ S
      rw [e.symm_apply_apply]
      exact hx
  refine ⟨Subtype.val '' (Prod.fst '' R)ᶜ,?_,
    hu.isOpenMap_subtypeVal _ hc.isOpen_compl,
    ⟨⟨y,hyU⟩,fun h => hy ((hiff _).mp h),rfl⟩⟩
  rintro _ ⟨w,hw,rfl⟩ h
  exact hw ((hiff w).mpr h)
lemma properFiniteCover (hp : IsCoveringMap p) (hf : ∀ y, (p ⁻¹' {y}).Finite) :
    IsProperMap p :=
  isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨hp.continuous, closedMapFiniteCover hp hf, fun y => (hf y).isCompact⟩
lemma cptFiniteCover [CompactSpace Y] (hp : IsCoveringMap p)
    (hf : ∀ y, (p ⁻¹' {y}).Finite) : CompactSpace X :=
  ⟨by simpa using (properFiniteCover hp hf).isCompact_preimage isCompact_univ⟩
end Covering
variable {W L A : Type} [TopologicalSpace W] [TopologicalSpace L] [TopologicalSpace A]
    (i : Bool → C(L,W)) (j : L → A)
end Filling
end
noncomputable section
open unitInterval
namespace CapHomology.RealHandle
abbrev Disk := I × I
abbrev Face (k : ℕ) := (Fin k × Disk) × S1
structure Adjunction (W L : Type) [TopologicalSpace W] [TopologicalSpace L] (k : ℕ) where
  collar : C(L × I, W)
  attach : C(Face k,L)
  handle : C(Face k × I,W)
  quotient : IsQuotientMap (Sum.elim collar handle)
  embedded : Injective collar
  solidTori : IsEmbedding attach
  seam : ∀ x z r, collar x = handle (z,r) ↔ x = (attach z, 1) ∧ r = 1
  polar : ∀ z r z' r', handle (z,r) = handle (z',r') ↔
    r = r' ∧ z.1 = z'.1 ∧ (r = 0 ∨ z.2 = z'.2)
section
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
lemma restrQuot {f : X → Y} (hf : IsQuotientMap f)
    {S : Set Y} {q : Z → S} (hc : Continuous q)
    (j : Z → X) (hj : IsOpenMap j) (comm : ∀ z, f (j z) = q z)
    (full : ∀ x, f x ∈ S → ∃ z, j z = x) : IsQuotientMap q := by
  constructor
  · refine .of_isOpen_preimage_iff_isOpen fun s => ⟨fun hs => ?_, fun hs => hs.preimage hc⟩
    have eq : f ⁻¹' (Subtype.val '' s) = j '' (q ⁻¹' s) := by
      ext x
      constructor
      · rintro ⟨y,hy,he⟩
        obtain ⟨z,rfl⟩ := full x (he ▸ y.property)
        have h := Subtype.ext ((comm z).symm.trans he.symm)
        exact ⟨z,show q z ∈ s from h.symm ▸ hy, rfl⟩
      · rintro ⟨z,hz,rfl⟩
        exact ⟨q z,hz,(comm z).symm⟩
    have ho := hf.isCoinducing.isOpen_preimage.mp (eq.symm ▸ hj _ hs :
      IsOpen (f ⁻¹' (Subtype.val '' s)))
    simpa using ho.preimage (continuous_subtypeVal : Continuous (Subtype.val : S → Y))
  · intro y
    obtain ⟨x,hx⟩ := hf.surjective y
    obtain ⟨z,rfl⟩ := full x (hx.symm ▸ y.property)
    exact ⟨z,Subtype.ext ((comm z).symm.trans hx)⟩
lemma lift_apply {q : C(X,Y)} (hq : IsQuotientMap q) (g : C(X,Z))
    (hf : FactorsThrough g q) (x : X) : hq.lift g hf (q x) = g x :=
  congr_fun (hq.lift_comp g hf) x
end
namespace Adjunction
variable {W L : Type} [TopologicalSpace W] [TopologicalSpace L] {k : ℕ} (A : Adjunction W L k)
def glue : C((L × I) ⊕ (Face k × I),W) :=
  ⟨_, A.collar.continuous.sumElim A.handle.continuous⟩
lemma quotGlue : IsQuotientMap A.glue := A.quotient
def preRadius (L : Type) [TopologicalSpace L] (k : ℕ) :
    C((L × I) ⊕ (Face k × I),I) :=
  ⟨Sum.elim (fun _ => 1) Prod.snd, continuous_const.sumElim continuous_snd⟩
lemma radiusFactors : FactorsThrough (preRadius L k) A.glue := by
  rintro (x|⟨z,r⟩) (y|⟨w,s⟩) h
  · rfl
  · exact ((A.seam x w s).mp h).2.symm
  · exact ((A.seam y z r).mp h.symm).2
  · exact ((A.polar z r w s).mp h).1
def radius : C(W,I) := A.quotGlue.lift _ A.radiusFactors
@[simp] lemma radius_collar (x : L × I) : A.radius (A.collar x) = 1 :=
  lift_apply A.quotGlue _ A.radiusFactors (Sum.inl x)
@[simp] lemma radius_handle (z : Face k) (r : I) : A.radius (A.handle (z,r)) = r :=
  lift_apply A.quotGlue _ A.radiusFactors (Sum.inr (z,r))
def U : Set W := {x | 0 < A.radius x}
def V : Set W := {x | A.radius x < 1}
lemma openU : IsOpen A.U := isOpen_lt continuous_const A.radius.continuous
lemma openV : IsOpen A.V := isOpen_lt A.radius.continuous continuous_const
lemma union : A.U ∪ A.V = Set.univ := by
  ext x
  refine iff_true_intro ?_
  rcases lt_or_ge 0 (A.radius x) with h|h
  · exact Or.inl h
  · exact Or.inr (h.trans_lt zero_lt_one)
end Adjunction
lemma deform {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {q : C(X,Y)} (hq : IsQuotientMap q) (f g : C(Y,Y)) (H : C(X,C(I,Y)))
    (hc : FactorsThrough H q)
    (a : ∀ x, H x 0 = f (q x)) (b : ∀ x, H x 1 = g (q x)) :
    ∃ h : ContinuousMap.Homotopy f g, ∀ t x, h (t,q x) = H x t := by
  let K := hq.lift H hc
  have hk : ∀ x, K (q x) = H x := lift_apply hq H hc
  refine ⟨⟨⟨fun p => K p.2 p.1,
    (ContinuousMap.continuous_uncurry_of_continuous K).comp continuous_swap⟩, ?_, ?_⟩, ?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := hq.surjective y
    exact (congr_fun (hk x) 0).trans (a x)
  · intro y
    obtain ⟨x,rfl⟩ := hq.surjective y
    exact (congr_fun (hk x) 1).trans (b x)
  · exact fun t x => congr_fun (hk x) t
namespace Adjunction
variable {W L : Type} [TopologicalSpace W] [TopologicalSpace L] {k : ℕ} (A : Adjunction W L k)
abbrev Pos := Set.Ioi (0 : I)
def top : Pos := ⟨1,show (0:I) < 1 from zero_lt_one⟩
def base : C(L × I,A.U) := by
  refine ⟨fun x => ⟨A.collar x, ?_⟩, ?_⟩
  · change 0 < A.radius (A.collar x)
    simp
  · exact A.collar.continuous.subtype_mk _
def shell : C(Face k × Pos,A.U) := by
  refine ⟨fun x => ⟨A.handle (x.1,x.2), ?_⟩, ?_⟩
  · change 0 < A.radius (A.handle (x.1,x.2))
    rw [radius_handle]
    exact x.2.property
  · exact (A.handle.continuous.comp
      (continuous_fst.prodMk continuous_snd.subtypeVal)).subtype_mk _
lemma wall (z : Face k) : A.shell (z,top) = A.base (A.attach z,1) :=
  Subtype.ext ((A.seam _ _ _).mpr ⟨rfl,rfl⟩).symm
def qU : C((L × I) ⊕ (Face k × Pos),A.U) :=
  ⟨_, A.base.continuous.sumElim A.shell.continuous⟩
lemma quotientU : IsQuotientMap A.qU := by
  refine restrQuot A.quotGlue A.qU.continuous
    (Sum.map id (Prod.map id Subtype.val))
    (IsOpenMap.id.sumMap (IsOpenMap.id.prodMap isOpen_Ioi.isOpenMap_subtypeVal))
    (by rintro (x|x) <;> rfl) ?_
  rintro (x|⟨z,r⟩) h
  · exact ⟨.inl x,rfl⟩
  · change 0 < A.radius (A.handle (z,r)) at h
    rw [radius_handle] at h
    exact ⟨.inr (z,⟨r,h⟩), rfl⟩
lemma matchU {T : Type} (g : (L × I) ⊕ (Face k × Pos) → T)
    (h : ∀ z, g (.inr (z,top)) = g (.inl (A.attach z,1))) :
    FactorsThrough g A.qU := by
  rintro (x|⟨z,r⟩) (y|⟨w,s⟩) he
  · exact congrArg (fun u => g (.inl u)) (A.embedded (congrArg Subtype.val he))
  · obtain ⟨rfl,hs⟩ := (A.seam x w s).mp (congrArg Subtype.val he)
    rw [show s = top from Subtype.ext hs, h]
  · obtain ⟨rfl,hr⟩ := (A.seam y z r).mp (congrArg Subtype.val he.symm)
    rw [show r = top from Subtype.ext hr, h]
  · obtain ⟨hrs,hzw,h'⟩ := (A.polar z r w s).mp (congrArg Subtype.val he)
    have hθ := h'.resolve_left (ne_of_gt (show (0:I) < r.val from r.property))
    rw [show r = s from Subtype.ext hrs, show z = w from Prod.ext hzw hθ]
def preBack : C((L × I) ⊕ (Face k × Pos), L × I) :=
  ⟨Sum.elim id (fun x => (A.attach x.1,1)), continuous_id.sumElim
    ((A.attach.continuous.comp continuous_fst).prodMk continuous_const)⟩
def back : C(A.U,L × I) :=
  A.quotientU.lift A.preBack (A.matchU _ (fun _ => rfl))
@[simp] lemma back_base (x : L × I) : A.back (A.base x) = x :=
  lift_apply A.quotientU _ (A.matchU A.preBack (fun _ => rfl)) (.inl x)
@[simp] lemma back_shell (z : Face k) (r : Pos) :
    A.back (A.shell (z,r)) = (A.attach z,1) :=
  lift_apply A.quotientU _ (A.matchU A.preBack (fun _ => rfl)) (.inr (z,r))
def slide (p : Pos × I) : Pos :=
  ⟨max p.1.val (σ p.2),show (0:I) < max p.1.val (σ p.2) from
    lt_of_lt_of_le (show (0:I) < p.1.val from p.1.property) (le_max_left _ _)⟩
lemma cont_slide : Continuous slide :=
  by unfold slide; fun_prop
@[simp] lemma slide_top (t : I) : slide (top,t) = top :=
  Subtype.ext (max_eq_left le_one')
@[simp] lemma slide_zero (r : Pos) : slide (r,0) = top :=
  Subtype.ext (by change max r.val (σ 0) = 1; rw [symm_zero, max_eq_right le_one'])
@[simp] lemma slide_one (r : Pos) : slide (r,1) = r :=
  Subtype.ext (by change max r.val (σ 1) = r.val; rw [symm_one, max_eq_left nonneg'])
def expand : C((L × I) ⊕ (Face k × Pos), C(I,A.U)) := by
  let F : C((L × I) × I,A.U) := ⟨fun p => A.base p.1, A.base.continuous.comp continuous_fst⟩
  let G : C((Face k × Pos) × I,A.U) :=
    ⟨fun p => A.shell (p.1.1,slide (p.1.2,p.2)), A.shell.continuous.comp
      (continuous_fst.fst.prodMk (cont_slide.comp
        (continuous_fst.snd.prodMk continuous_snd)))⟩
  exact ⟨_, F.curry.continuous.sumElim G.curry.continuous⟩
lemma retractU :
    ∃ H : ContinuousMap.Homotopy (A.base.comp A.back) (idMap A.U),
      ∀ t x, H (t,A.base x) = A.base x := by
  have h : FactorsThrough A.expand A.qU := by
    apply A.matchU
    intro z
    ext1 t
    change A.shell (z,slide (top,t)) = A.base (A.attach z,1)
    rw [slide_top, wall]
  have a : ∀ x, A.expand x 0 = A.base (A.back (A.qU x)) := by
    rintro (x|⟨z,r⟩)
    · change A.base x = A.base (A.back (A.base x))
      rw [back_base]
    · change A.shell (z,slide (r,0)) = A.base (A.back (A.shell (z,r)))
      rw [slide_zero,wall,back_shell]
  have b : ∀ x, A.expand x 1 = A.qU x := by
    rintro (x|⟨z,r⟩)
    · rfl
    · change A.shell (z,slide (r,1)) = A.shell (z,r)
      rw [slide_one]
  obtain ⟨H,hH⟩ := deform A.quotientU (A.base.comp A.back) (.id _) A.expand h a b
  exact ⟨H,fun t x => hH t (.inl x)⟩
def spine : C(L,A.U) :=
  ⟨fun x => A.base (x,0),A.base.continuous.comp (continuous_id.prodMk continuous_const)⟩
def proj : C(A.U,L) := ⟨fun x => (A.back x).1,A.back.continuous.fst⟩
@[simp] lemma back_spine (x : L) : A.back (A.spine x) = (x,0) := A.back_base _
@[simp] lemma proj_spine (x : L) : A.proj (A.spine x) = x :=
  congrArg Prod.fst (A.back_spine x)
lemma spineRetract :
    ∃ H : ContinuousMap.Homotopy (A.spine.comp A.proj) (idMap A.U),
      ∀ t x, H (t,A.spine x) = A.spine x := by
  obtain ⟨G,hG⟩ := A.retractU
  let F : ContinuousMap.Homotopy (A.spine.comp A.proj) (A.base.comp A.back) :=
    ⟨⟨fun p => A.base ((A.back p.2).1,p.1 * (A.back p.2).2), by fun_prop⟩,
       fun x => by simp [spine, proj], fun x => by simp⟩
  have hF (u : I) (x : L) : F (u,A.spine x) = A.spine x := by
    change A.base ((A.back (A.spine x)).1,u * (A.back (A.spine x)).2) = A.spine x
    rw [back_spine, show u * (x,(0 : I)).2 = 0 from mul_zero u]
    rfl
  refine ⟨F.trans G,fun t x => ?_⟩
  rw [ContinuousMap.Homotopy.trans_apply]
  split
  · exact hF _ x
  · exact hG _ (x,0)
end Adjunction
def forget {X T : Type} [TopologicalSpace X] [TopologicalSpace T] [ContractibleSpace T] :
    (X × T) ≃ₕ X :=
  contractRight _ _
lemma contractDisk : ContractibleSpace Disk := by
  let : ContractibleSpace I :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0,le_rfl,zero_le_one⟩
  infer_instance
def point : S1 := Classical.choice
  (NormedSpace.sphere_nonempty (x := (0 : SphereCuts.R 2)) |>.mpr zero_le_one).coe_sort
namespace Adjunction
variable {W L : Type} [TopologicalSpace W] [TopologicalSpace L] {k : ℕ} (A : Adjunction W L k)
abbrev Inner := Set.Iio (1 : I)
abbrev Middle := Set.Ioo (0 : I) 1
def middleReal : Middle ≃ₜ Set.Ioo (0 : ℝ) 1 where
  toFun x := ⟨x.val.val,x.property.1,x.property.2⟩
  invFun x := ⟨⟨x.val,x.property.1.le,x.property.2.le⟩,x.property.1,x.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
lemma contractMiddle : ContractibleSpace Middle := by
  let : ContractibleSpace (Set.Ioo (0 : ℝ) 1) :=
    (convex_Ioo (0 : ℝ) 1).contractibleSpace (Set.nonempty_Ioo.mpr zero_lt_one)
  exact middleReal.toHomotopyEquiv.contractibleSpace
def qV : C(Face k × Inner,A.V) := by
  refine ⟨fun p => ⟨A.handle (p.1,p.2),?_⟩,?_⟩
  · change A.radius (A.handle (p.1,p.2)) < 1
    rw [radius_handle]
    exact p.2.property
  · exact (A.handle.continuous.comp
      (continuous_fst.prodMk continuous_snd.subtypeVal)).subtype_mk _
lemma quotientV : IsQuotientMap A.qV := by
  refine restrQuot A.quotGlue A.qV.continuous (Sum.inr ∘ Prod.map id Subtype.val)
    (isOpenMap_inr.comp (IsOpenMap.id.prodMap isOpen_Iio.isOpenMap_subtypeVal))
    (fun _ => rfl) ?_
  rintro (x|⟨z,r⟩) h
  · change A.radius (A.collar x) < 1 at h
    simp at h
  · change A.radius (A.handle (z,r)) < 1 at h
    rw [radius_handle] at h
    exact ⟨(z,⟨r,h⟩),rfl⟩
def zero : Inner := ⟨0,show (0:I) < 1 from zero_lt_one⟩
def preCenter (k : ℕ) : C(Face k × Inner,Fin k × Disk) :=
  ⟨fun p => p.1.1,continuous_fst.fst⟩
lemma factorsCenter : FactorsThrough (preCenter k) A.qV := by
  rintro ⟨z,r⟩ ⟨w,s⟩ h
  exact ((A.polar z r w s).mp (congrArg Subtype.val h)).2.1
def center : C(A.V,Fin k × Disk) := A.quotientV.lift _ A.factorsCenter
def sectionV : C(Fin k × Disk,A.V) :=
  ⟨fun x => A.qV ((x,point),zero),
    A.qV.continuous.comp ((continuous_id.prodMk continuous_const).prodMk continuous_const)⟩
@[simp] lemma center_qV (z : Face k) (r : Inner) :
    A.center (A.qV (z,r)) = z.1 := lift_apply A.quotientV _ A.factorsCenter (z,r)
def shrink (p : Inner × I) : Inner :=
  ⟨p.2 * p.1.val,show p.2 * p.1.val < (1:I) from
    lt_of_le_of_lt unitInterval.mul_le_right p.1.property⟩
def radial : C(Face k × Inner,C(I,A.V)) := by
  let F : C((Face k × Inner) × I,A.V) :=
    ⟨fun p => A.qV (p.1.1,shrink (p.1.2,p.2)), by unfold shrink; fun_prop⟩
  exact F.curry
lemma retractV : (A.sectionV.comp A.center).Homotopic (idMap A.V) := by
  have h : FactorsThrough A.radial A.qV := by
    rintro ⟨z,r⟩ ⟨w,s⟩ he
    obtain ⟨hrs,hzw,hθ⟩ := (A.polar z r w s).mp (congrArg Subtype.val he)
    rw [show r = s from Subtype.ext hrs]
    ext1 t
    apply Subtype.ext
    apply (A.polar z (shrink (s,t)) w (shrink (s,t))).mpr
    refine ⟨rfl,hzw,hθ.imp_left (fun hr => ?_)⟩
    change t * s.val = 0
    rw [← hrs,hr,mul_zero]
  have a : ∀ x, A.radial x 0 = A.sectionV (A.center (A.qV x)) := by
    rintro ⟨z,r⟩
    rw [center_qV]
    exact Subtype.ext ((A.polar z (shrink (r,0)) (z.1,point) zero).mpr
      ⟨zero_mul _,rfl,Or.inl (zero_mul _)⟩)
  have b : ∀ x, A.radial x 1 = A.qV x := by
    rintro ⟨z,r⟩
    change A.qV (z,shrink (r,1)) = A.qV (z,r)
    rw [show shrink (r,1) = r from Subtype.ext (one_mul _)]
  obtain ⟨H,_⟩ := deform A.quotientV (A.sectionV.comp A.center) (.id _) A.radial h a b
  exact ⟨H⟩
def interiorEquiv : A.V ≃ₕ (Fin k) := by
  let e : A.V ≃ₕ (Fin k × Disk) :=
    ⟨A.center,A.sectionV,A.retractV,by
      have h : A.center.comp A.sectionV = idMap _ := by
        ext1 x
        exact A.center_qV (x,point) zero
      rw [h]⟩
  letI := contractDisk
  exact e.trans forget
def qM : C(Face k × Middle,↥(A.U ∩ A.V : Set W)) := by
  refine ⟨fun p => ⟨A.handle (p.1,p.2),?_⟩,?_⟩
  · change 0 < A.radius (A.handle (p.1,p.2)) ∧ A.radius (A.handle (p.1,p.2)) < 1
    rw [radius_handle]
    exact p.2.property
  · exact (A.handle.continuous.comp
      (continuous_fst.prodMk continuous_snd.subtypeVal)).subtype_mk _
lemma quotientM : IsQuotientMap A.qM := by
  refine restrQuot A.quotGlue A.qM.continuous (Sum.inr ∘ Prod.map id Subtype.val)
    (isOpenMap_inr.comp (IsOpenMap.id.prodMap isOpen_Ioo.isOpenMap_subtypeVal))
    (fun _ => rfl) ?_
  rintro (x|⟨z,r⟩) h
  · have hh : A.radius (A.collar x) < 1 := h.2
    simp at hh
  · change 0 < A.radius (A.handle (z,r)) ∧ A.radius (A.handle (z,r)) < 1 at h
    rw [radius_handle] at h
    exact ⟨(z,⟨r,h⟩),rfl⟩
lemma injM : Injective A.qM := by
  rintro ⟨z,r⟩ ⟨w,s⟩ h
  obtain ⟨hrs,hzw,hθ⟩ := (A.polar z r w s).mp (congrArg Subtype.val h)
  exact Prod.ext (Prod.ext hzw (hθ.resolve_left (ne_of_gt r.property.1))) (Subtype.ext hrs)
def annulus : Face k × Middle ≃ₜ ↥(A.U ∩ A.V : Set W) :=
  (Equiv.ofBijective A.qM ⟨A.injM,A.quotientM.surjective⟩).toHomeomorphOfContinuousOpen
    A.qM.continuous (A.quotientM.isCoinducing.isOpenMap_of_injective A.injM)
def overlapEquiv : ↥(A.U ∩ A.V : Set W) ≃ₕ (Fin k × S1) := by
  letI := contractMiddle
  letI := contractDisk
  exact (A.annulus.symm.toHomotopyEquiv.trans forget).trans
    (forget.prodCongr (ContinuousMap.HomotopyEquiv.refl S1))
lemma collarEquiv : Nonempty (A.U ≃ₕ L) := by
  obtain ⟨H,_⟩ := A.spineRetract
  refine ⟨A.proj,A.spine,⟨H⟩,?_⟩
  have h : A.proj.comp A.spine = idMap _ := by
    ext1 x
    exact A.proj_spine x
  rw [h]
include A in
lemma cover : HandleCover W L k :=
  ⟨A.U,A.V,A.openU,A.openV,A.union,A.collarEquiv,⟨A.interiorEquiv⟩,⟨A.overlapEquiv⟩⟩
include A in
lemma rank (v : EndVanishing (chainOf L)) :
    AtMost (homologyOf W 2) k :=
  A.cover.handleRank v (componentBound k)
variable (B : Adjunction W L 1)
lemma contractV : ContractibleSpace B.V := B.interiorEquiv.contractibleSpace
def oneOverlap : ↥(B.U ∩ B.V : Set W) ≃ₕ S1 :=
  B.overlapEquiv.trans ((Homeomorph.prodComm _ _).trans
    (Homeomorph.prodUnique _ (Fin 1))).toHomotopyEquiv
end Adjunction
namespace Ordinary
abbrev Core := Metric.closedBall (0 : SphereCuts.R 2) 1
abbrev Handles (k : ℕ) := (Fin k × Disk) × Core
abbrev Pieces (L : Type) (k : ℕ) := (L × I) ⊕ Handles k
variable {L : Type} [TopologicalSpace L] {k : ℕ}
lemma normAngle (z : S1) : ‖z.val‖ = 1 := mem_sphere_zero_iff_norm.mp z.property
def polar (z : S1) (r : I) : Core :=
  ⟨r.val • z.val, mem_closedBall_zero_iff.mpr (by
    rw [norm_smul,norm_of_nonneg r.property.1,normAngle,mul_one]
    exact r.property.2)⟩
@[simp] lemma norm_polar (z : S1) (r : I) : ‖(polar z r).val‖ = r.val := by
  change ‖r.val • z.val‖ = _
  rw [norm_smul,norm_of_nonneg r.property.1,normAngle,mul_one]
@[simp] lemma polar_boundary (z : S1) : (polar z 1).val = z.val := one_smul ℝ _
lemma polar_eq (z w : S1) (r s : I) :
    polar z r = polar w s ↔ r = s ∧ (r = 0 ∨ z = w) := by
  constructor
  · intro h
    have hrs : r = s := Subtype.ext (by rw [← norm_polar z r,h,norm_polar])
    subst s
    refine ⟨rfl,or_iff_not_imp_left.mpr (fun hr => ?_)⟩
    have h0 : r.val ≠ 0 := fun hzero => hr (Subtype.ext hzero)
    exact Subtype.ext (smul_right_injective _ h0 (congrArg Subtype.val h))
  · rintro ⟨rfl,rfl|rfl⟩
    · exact Subtype.ext ((zero_smul ℝ z.val).trans (zero_smul ℝ w.val).symm)
    · rfl
lemma polar_onto (x : Core) : ∃ (z : S1) (r : I), polar z r = x := by
  by_cases h : x.val = 0
  · exact ⟨point,0,Subtype.ext ((zero_smul ℝ point.val).trans h.symm)⟩
  have hn := norm_ne_zero_iff.mpr h
  have hs : ‖x.val‖⁻¹ • x.val ∈ Metric.sphere (0 : SphereCuts.R 2) 1 := by
    rw [mem_sphere_zero_iff_norm,norm_smul,norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ hn]
  exact ⟨⟨_,hs⟩,⟨‖x.val‖,norm_nonneg _,mem_closedBall_zero_iff.mp x.property⟩,
    Subtype.ext (smul_inv_smul₀ hn x.val)⟩
def wrap (k : ℕ) : C(Face k × I,Handles k) :=
  ⟨fun x => (x.1.1,polar x.1.2 x.2), by unfold polar; fun_prop⟩
lemma wrapOnto (k : ℕ) : Surjective (wrap k) := by
  rintro ⟨u,x⟩
  obtain ⟨z,r,rfl⟩ := polar_onto x
  exact ⟨((u,z),r),rfl⟩
lemma wrapQuot (L : Type) [TopologicalSpace L] (k : ℕ) :
    IsQuotientMap (Sum.map (id : L × I → _) (wrap k)) :=
  (IsClosedMap.id.sumMap (wrap k).continuous.isClosedMap).isQuotientMap
    (continuous_id.sumMap (wrap k).continuous) (Function.surjective_id.sumMap (wrapOnto k))
variable (a : C(Face k,L))
def normal (x : Handles k) : Pieces L k :=
  if h : ‖x.2.val‖ = 1 then
    .inl (a (x.1,⟨x.2.val,mem_sphere_zero_iff_norm.mpr h⟩),1)
  else .inr x
lemma normal_inj (ha : Injective a) : Injective (normal a) := by
  intro x y h
  unfold normal at h
  split at h <;> split at h
  · have eq := ha (congrArg Prod.fst (Sum.inl.inj h))
    exact Prod.ext (congrArg (fun z : Face k => z.1) eq) (Subtype.ext (congrArg (fun z : Face k => z.2.val) eq))
  · contradiction
  · contradiction
  · exact Sum.inr.inj h
lemma normal_wall (z : Face k) : normal a (wrap k (z,1)) = .inl (a z,1) := by
  change normal a (z.1,polar z.2 1) = _
  unfold normal
  simp only [polar_boundary,normAngle,dite_eq_left]
lemma normal_seam (x : L × I) (z : Face k) (r : I) :
    Sum.inl x = normal a (wrap k (z,r)) ↔ x = (a z, 1) ∧ r = 1 := by
  by_cases h : r = 1
  · rw [h,normal_wall,Sum.inl.injEq]
    simp
  · have hr : ‖(wrap k (z,r)).2.val‖ ≠ 1 := by
      change ‖(polar z.2 r).val‖ ≠ 1
      rw [norm_polar]
      exact fun e => h (Subtype.ext e)
    rw [normal,dite_eq_right hr]
    simp [h]
def representative : Pieces L k → Pieces L k := Sum.elim Sum.inl (normal a)
abbrev Trace := Quotient (Setoid.ker (representative a))
def project : C(Pieces L k, Trace a) := ⟨Quotient.mk _,continuous_quotient_mk'⟩
lemma project_eq (x y : Pieces L k) :
    project a x = project a y ↔ representative a x = representative a y := Quotient.eq
lemma projectQuotient : IsQuotientMap (project a) := isQuotientMap_quotient_mk'
def adjunction (ha : IsEmbedding a) : Adjunction (Trace a) L k where
  collar := ⟨fun x => project a (.inl x), (project a).continuous.comp continuous_inl⟩
  handle := ⟨fun p => project a (.inr (wrap k p)),
    (project a).continuous.comp (continuous_inr.comp (wrap k).continuous)⟩
  attach := a
  solidTori := ha
  quotient := by
    convert (projectQuotient a).comp (wrapQuot L k) using 1
    funext p
    cases p <;> rfl
  embedded := by
    intro x y h
    exact Sum.inl.inj ((project_eq a (.inl x) (.inl y)).mp h)
  seam := fun x z r => (project_eq a (.inl x) (.inr (wrap k (z,r)))).trans (normal_seam a x z r)
  polar := by
    intro z r w s
    refine (project_eq a (.inr (wrap k (z,r))) (.inr (wrap k (w,s)))).trans ?_
    refine (normal_inj a ha.injective).eq_iff.trans ?_
    change (z.1,polar z.2 r) = (w.1,polar w.2 s) ↔ _
    rw [Prod.mk.injEq,polar_eq,and_left_comm]
end Ordinary
lemma hausdorffOfClosedKernel {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] {q : X → Y} (hq : IsQuotientMap q)
    (hk : IsClosed {p : X × X | q p.1 = q p.2}) : T2Space Y := by
  have hproper : IsProperMap q := by
    refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨hq.continuous,?_,?_⟩
    · intro s hs
      apply hq.isCoinducing.isClosed_preimage.mp
      have he : q ⁻¹' (q '' s) = Prod.snd '' ((Prod.fst ⁻¹' s) ∩
          {p : X × X | q p.1 = q p.2}) := by
        ext x
        constructor
        · rintro ⟨y,hy,e⟩
          exact ⟨(y,x),⟨hy,e⟩,rfl⟩
        · rintro ⟨⟨y,z⟩,⟨hy,e⟩,rfl⟩
          exact ⟨y,hy,e⟩
      rw [he]
      exact isClosedMap_snd_of_compactSpace _ ((hs.preimage continuous_fst).inter hk)
    · intro y
      obtain ⟨x,rfl⟩ := hq.surjective y
      exact (hk.preimage (continuous_id.prodMk (continuous_const (y := x)))).isCompact
  have hm := hproper.prodMap hproper
  have h := hm.isClosedMap.isQuotientMap hm.continuous (hq.surjective.prodMap hq.surjective)
  exact t2_iff_isClosed_diagonal.mpr (h.isCoinducing.isClosed_preimage.mp hk)
namespace Ordinary
variable {L : Type} [TopologicalSpace L] {k : ℕ} (a : C(Face k,L))
def pair : C(Face k,Pieces L k × Pieces L k) :=
  ⟨fun z => (.inl (a z,1),.inr (wrap k (z,1))),
    (continuous_inl.comp (a.continuous.prodMk continuous_const)).prodMk
      (continuous_inr.comp ((wrap k).continuous.comp (continuous_id.prodMk continuous_const)))⟩
lemma identifies (z : Face k) : project a (pair a z).1 = project a (pair a z).2 :=
  (project_eq a _ _).mpr (normal_wall a z).symm
lemma diagonal (ha : IsEmbedding a) :
    {p : Pieces L k × Pieces L k | project a p.1 = project a p.2} =
    Set.diagonal _ ∪ Set.range (pair a) ∪ Set.range (Prod.swap ∘ pair a) := by
  ext ⟨x,y⟩
  constructor
  · intro h
    have hxy := (project_eq a x y).mp h
    rcases x with x|x <;> rcases y with y|y
    · exact Or.inl (Or.inl (congrArg Sum.inl (Sum.inl.inj hxy)))
    · obtain ⟨⟨z,r⟩,rfl⟩ := wrapOnto k y
      obtain ⟨rfl,rfl⟩ := (normal_seam a x z r).mp hxy
      exact Or.inl (Or.inr ⟨z,rfl⟩)
    · obtain ⟨⟨z,r⟩,rfl⟩ := wrapOnto k x
      obtain ⟨rfl,rfl⟩ := (normal_seam a y z r).mp hxy.symm
      exact Or.inr ⟨z,rfl⟩
    · exact Or.inl (Or.inl (congrArg Sum.inr (normal_inj a ha.injective hxy)))
  · rintro ((h|⟨z,hz⟩)|⟨z,hz⟩)
    · exact congrArg (project a) (show x = y from h)
    · exact hz ▸ (show pair a z ∈ {p | project a p.1 = project a p.2} from identifies a z)
    · exact hz ▸ (show (Prod.swap ∘ pair a) z ∈ {p | project a p.1 = project a p.2}
        from (identifies a z).symm)
lemma hausdorff [CompactSpace L] [T2Space L] (ha : IsEmbedding a) : T2Space (Trace a) := by
  apply hausdorffOfClosedKernel (projectQuotient a)
  rw [diagonal a ha]
  exact (isClosed_diagonal.union (isCompact_range (pair a).continuous).isClosed).union
    (isCompact_range (continuous_swap.comp (pair a).continuous)).isClosed
lemma compact [CompactSpace L] : CompactSpace (Trace a) := inferInstance
end Ordinary
end CapHomology.RealHandle
end
noncomputable section
namespace Dual
section
open CapHomology CapHomology.RealHandle LensTower
structure Polar where
  q : C(S1 × I, Disk)
  onto : Surjective q
  eq : ∀ s a s' a', q (s,a) = q (s',a') ↔ a = a' ∧ (a = 0 ∨ s = s')
variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W]
structure Filling (D : Polar) (j : C(S1 × S1,X)) where
  i : C(X,L9)
  a : C(Face 1,L9)
  inj : Injective i
  emb : IsEmbedding a
  cover : ∀ y, (∃ x, i x = y) ∨ (∃ z, a z = y)
  seam : ∀ x s t r, i x = a ((0,D.q (s,r)),t) ↔ x = j (s,t) ∧ r = 1
end
section
open unitInterval
def lo (r : I) : I :=
  ⟨r.val / 2, ⟨by linarith [r.property.1], by linarith [r.property.2]⟩⟩
def hi (u : I) : I := σ (lo u)
lemma cont_lo : Continuous lo := by unfold lo; fun_prop
lemma cont_hi : Continuous hi := continuous_symm.comp cont_lo
lemma lo_inj : Injective lo := by
  intro r s h
  have e : r.val / 2 = s.val / 2 := congrArg Subtype.val h
  exact Subtype.ext (by linarith)
lemma hi_inj : Injective hi := symm_bijective.1.comp lo_inj
lemma lo_hi (r u : I) : lo r = hi u ↔ r = 1 ∧ u = 1 := by
  constructor
  · intro h
    have e : r.val / 2 = 1 - u.val / 2 := congrArg Subtype.val h
    have hr : r.val = 1 := by linarith [r.property.2,u.property.2]
    have hu : u.val = 1 := by linarith
    exact ⟨Subtype.ext hr,Subtype.ext hu⟩
  · rintro ⟨rfl,rfl⟩
    exact Subtype.ext (show (1 : ℝ) / 2 = 1 - 1 / 2 by norm_num)
lemma lo_zero : lo 0 = 0 := Subtype.ext (show (0 : ℝ) / 2 = 0 by norm_num)
lemma hi_ne (u : I) : hi u ≠ 0 := by
  intro h
  have e : 1 - u.val / 2 = 0 := congrArg Subtype.val h
  linarith [u.property.2]
lemma splitRad (b : I) : (∃ r, b = lo r) ∨ (∃ u, b = hi u) := by
  rcases le_total (2*b.val) 1 with h | h
  · left
    refine ⟨⟨2*b.val, ⟨by linarith [b.property.1], h⟩⟩, Subtype.ext ?_⟩
    change b.val = 2 * b.val / 2
    ring
  · right
    refine ⟨⟨2*(1-b.val), ⟨by linarith [b.property.2], by linarith⟩⟩, Subtype.ext ?_⟩
    change b.val = 1 - 2 * (1 - b.val) / 2
    ring
private def turn (a b : ℝ) : ℝ × ℝ :=
  (max b (min a (2*b)), min a (max (a/2) (3*a/2-b)))
private lemma upper {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) :
    turn a b = (b,a/2) := by
  unfold turn
  rw [max_eq_left ((min_le_left _ _).trans h), max_eq_left (by linarith : 3*a/2-b ≤ a/2),
    min_eq_right (by linarith : a/2 ≤ a)]
private lemma lower {a b : ℝ} (hb : 0 ≤ b) (h : b ≤ a/2) :
    turn a b = (2*b,a) := by
  unfold turn
  rw [min_eq_right (by linarith : 2*b ≤ a), max_eq_right (by linarith : b ≤ 2*b),
    min_eq_left (le_max_of_le_right (by linarith : a ≤ 3*a/2-b))]
private lemma middle {a b : ℝ} (h : a/2 ≤ b) (k : b ≤ a) :
    turn a b = (a,3*a/2-b) := by
  unfold turn
  rw [min_eq_left (by linarith : a ≤ 2*b), max_eq_right k,
    max_eq_right (by linarith : a/2 ≤ 3*a/2-b), min_eq_right (by linarith : 3*a/2-b ≤ a)]
private lemma twice (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    turn (turn a b).1 (turn a b).2 = (a,b) := by
  rcases le_total a b with h|h
  · rw [upper ha h]
    change turn b (a/2) = (a,b)
    rw [lower (by linarith) (by linarith), mul_div_cancel₀ _ (by norm_num)]
  rcases le_total b (a/2) with k|k
  · rw [lower hb k]
    change turn (2*b) a = (a,b)
    rw [upper (by linarith) (by linarith), mul_div_cancel_left₀ _ (by norm_num)]
  · rw [middle k h]
    change turn a (3*a/2-b) = (a,b)
    rw [middle (by linarith) (by linarith), sub_sub_cancel]
private def switch (z : I × I) : I × I :=
  (⟨(turn z.1.val z.2.val).1,
      le_max_of_le_left z.2.property.1, max_le z.2.property.2
        ((min_le_left _ _).trans z.1.property.2)⟩,
   ⟨(turn z.1.val z.2.val).2,
      le_min z.1.property.1 (le_max_of_le_left (div_nonneg z.1.property.1 (by norm_num))),
      (min_le_left _ _).trans z.1.property.2⟩)
private lemma cont_switch : Continuous switch := by
  unfold switch turn
  fun_prop
private lemma switch_twice (z : I × I) : switch (switch z) = z := by
  have h := twice z.1.val z.2.val z.1.property.1 z.2.property.1
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
def rev : I × I ≃ₜ I × I where
  toFun := switch
  invFun := switch
  left_inv := switch_twice
  right_inv := switch_twice
  continuous_toFun := cont_switch
  continuous_invFun := cont_switch
lemma rev_rev (z : I × I) : rev (rev z) = z := switch_twice z
lemma rev_fst (a b : I) : (rev (a,b)).1 = 0 ↔ b = 0 := by
  rw [← Set.Icc.coe_eq_zero, ← Set.Icc.coe_eq_zero (x := b)]
  change max b.val (min a.val (2*b.val)) = 0 ↔ b.val = 0
  constructor
  · intro e
    exact le_antisymm ((le_max_left _ _).trans_eq e) b.property.1
  · intro e
    rw [e, mul_zero, max_eq_left (min_le_right _ _)]
lemma rev_snd (a b : I) : (rev (a,b)).2 = 0 ↔ a = 0 := by
  have h := (rev_fst (rev (a,b)).1 (rev (a,b)).2).symm
  change (rev (a,b)).2 = 0 ↔ (rev (rev (a,b))).1 = 0 at h
  rw [rev_rev] at h
  exact h
lemma rev_side (u : I) : rev (1,hi u) = (1,hi (σ u)) := by
  have h : turn 1 (hi u).val = (1,(hi (σ u)).val) := by
    change turn 1 (1-u.val/2) = (1,1-(1-u.val)/2)
    rw [middle (by linarith [u.property.2]) (by linarith [u.property.1])]
    congr 1
    ring
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
end
section
open CapHomology CapHomology.RealHandle LensTower
section
variable {X : Type} [TopologicalSpace X]
structure Block (j : C(S1 × S1,X)) (W : Type) [TopologicalSpace W] where
  p : C(X × I,W)
  h : C(S1 × S1 × I × I,W)
  inj : Injective p
  cover : ∀ w, (∃ z, p z = w) ∨ (∃ z, h z = w)
  seam : ∀ x u s t a b, p (x,u) = h (s,t,a,b) ↔ x = j (s,t) ∧ a = 1 ∧ b = hi u
  eq : ∀ s t a b s' t' a' b', h (s,t,a,b) = h (s',t',a',b') ↔
    a = a' ∧ b = b' ∧ (a = 0 ∨ s = s') ∧ (b = 0 ∨ t = t')
end
section
variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W]
  {D : Polar} {j : C(S1 × S1, X)}
namespace Forward
abbrev Params := S1 × S1 × I × I
def half (f : I → I) (v : Params) : Params := (v.1,v.2.1,v.2.2.1,f v.2.2.2)
lemma half_cont {f : I → I} (hf : Continuous f) : Continuous (half f) := by
  unfold half
  fun_prop
def join : C(Params ⊕ Params,Params) :=
  ⟨_, (half_cont cont_lo).sumElim (half_cont cont_hi)⟩
lemma quotient : IsQuotientMap join := by
  apply join.continuous.isClosedMap.isQuotientMap join.continuous
  rintro ⟨s,t,a,b⟩
  rcases splitRad b with ⟨r,rfl⟩|⟨u,rfl⟩
  · exact ⟨.inl (s,t,a,r),rfl⟩
  · exact ⟨.inr (s,t,a,u),rfl⟩
def lower (D : Polar) (A : Adjunction W L9 1) : C(Params,W) :=
  ⟨fun z => A.handle (((0,D.q (z.1,z.2.2.1)),z.2.1),z.2.2.2),by fun_prop⟩
def upper (D : Polar) (A : Adjunction W L9 1) : C(Params,W) :=
  ⟨fun z => A.collar (A.attach ((0,D.q (z.1,z.2.2.1)),z.2.1),z.2.2.2),by fun_prop⟩
def both (D : Polar) (A : Adjunction W L9 1) : C(Params ⊕ Params,W) :=
  ⟨_, (lower D A).continuous.sumElim (upper D A).continuous⟩
lemma agrees (D : Polar) (A : Adjunction W L9 1) :
    FactorsThrough (both D A) join := by
  rintro (⟨s,t,a,r⟩|⟨s,t,a,u⟩) (⟨s',t',a',r'⟩|⟨s',t',a',u'⟩) he
  · change (s,t,a,lo r) = (s',t',a',lo r') at he
    simp only [Prod.mk.injEq,lo_inj.eq_iff] at he
    obtain ⟨rfl,rfl,rfl,rfl⟩ := he
    rfl
  · change (s,t,a,lo r) = (s',t',a',hi u') at he
    simp only [Prod.mk.injEq,lo_hi] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := he
    exact ((A.seam _ _ _).mpr ⟨rfl,rfl⟩).symm
  · change (s,t,a,hi u) = (s',t',a',lo r') at he
    have e := he.symm
    simp only [Prod.mk.injEq,lo_hi] at e
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := e
    exact (A.seam _ _ _).mpr ⟨rfl,rfl⟩
  · change (s,t,a,hi u) = (s',t',a',hi u') at he
    simp only [Prod.mk.injEq,hi_inj.eq_iff] at he
    obtain ⟨rfl,rfl,rfl,rfl⟩ := he
    rfl
def h (D : Polar) (A : Adjunction W L9 1) : C(Params,W) :=
  quotient.lift _ (agrees D A)
lemma h_lo (D : Polar) (A : Adjunction W L9 1) (s t : S1) (a r : I) :
    h D A (s,t,a,lo r) = A.handle (((0,D.q (s,a)),t),r) :=
  lift_apply quotient _ (agrees D A) (.inl (s,t,a,r))
lemma h_hi (D : Polar) (A : Adjunction W L9 1) (s t : S1) (a u : I) :
    h D A (s,t,a,hi u) = A.collar (A.attach ((0,D.q (s,a)),t),u) :=
  lift_apply quotient _ (agrees D A) (.inr (s,t,a,u))
lemma collar_radius (D : Polar) (A : Adjunction W L9 1) (y : L9) (u : I)
    (s t : S1) (a b : I) (e : A.collar (y,u) = h D A (s,t,a,b)) : b = hi u := by
  rcases splitRad b with ⟨r,rfl⟩|⟨v,rfl⟩
  · rw [h_lo,A.seam] at e
    exact (lo_hi r u).mpr ⟨e.2,congrArg Prod.snd e.1⟩
  · rw [h_hi] at e
    exact congrArg hi (congrArg Prod.snd (A.embedded e)).symm
lemma same_radius (D : Polar) (A : Adjunction W L9 1) (s t : S1) (a b : I)
    (s' t' : S1) (a' b' : I) (e : h D A (s,t,a,b) = h D A (s',t',a',b')) :
    b = b' := by
  rcases splitRad b with ⟨r,rfl⟩|⟨u,rfl⟩
  · rcases splitRad b' with ⟨r',rfl⟩|⟨u',rfl⟩
    · rw [h_lo,h_lo,A.polar] at e
      exact congrArg lo e.1
    · rw [h_hi] at e
      exact collar_radius D A _ _ _ _ _ _ e.symm
  · rw [h_hi] at e
    exact (collar_radius D A _ _ _ _ _ _ e).symm
lemma h_eq (D : Polar) (A : Adjunction W L9 1) (s t : S1) (a b : I)
    (s' t' : S1) (a' b' : I) :
    h D A (s,t,a,b) = h D A (s',t',a',b') ↔
      a = a' ∧ b = b' ∧ (a = 0 ∨ s = s') ∧ (b = 0 ∨ t = t') := by
  by_cases hb : b = b'
  · subst b'
    rcases splitRad b with ⟨r,rfl⟩|⟨u,rfl⟩
    · have hz : lo r = 0 ↔ r = 0 := by rw [← lo_zero,lo_inj.eq_iff,lo_zero]
      rw [h_lo,h_lo,A.polar]
      simp only [Prod.mk.injEq,D.eq,hz,true_and,and_assoc]
    · rw [h_hi,h_hi,A.embedded.eq_iff]
      simp only [Prod.mk.injEq,A.solidTori.injective.eq_iff,D.eq,hi_ne,true_and,
        false_or,and_true,and_assoc]
  · exact iff_of_false (fun e => hb (same_radius D A _ _ _ _ _ _ _ _ e)) (fun e => hb e.2.1)
variable (F : Filling D j) (A : Adjunction W L9 1) (ha : A.attach = F.a)
def p : C(X × I,W) := ⟨fun z => A.collar (F.i z.1,z.2),by fun_prop⟩
lemma inj : Injective (p F A) := by
  intro x y e
  have eq := A.embedded e
  exact Prod.ext (F.inj (congrArg Prod.fst eq)) (congrArg (fun z : L9 × I => z.2) eq)
include ha in
lemma seam (x : X) (u : I) (s t : S1) (a b : I) :
    p F A (x,u) = h D A (s,t,a,b) ↔ x = j (s,t) ∧ a = 1 ∧ b = hi u := by
  by_cases hb : b = hi u
  · subst b
    change A.collar (F.i x,u) = _ ↔ _
    rw [h_hi,ha,A.embedded.eq_iff,Prod.mk.injEq,F.seam]
    simp
  · exact iff_of_false (fun e => hb (collar_radius D A (F.i x) u _ _ _ _ e)) (fun e => hb e.2.2)
lemma faceOnto (D : Polar) (z : Face 1) :
    ∃ s t a, z = ((0,D.q (s,a)),t) := by
  rcases z with ⟨⟨m,d⟩,t⟩
  obtain ⟨⟨s,a⟩,rfl⟩ := D.onto d
  exact ⟨s,t,a,by rw [Subsingleton.elim m 0]⟩
include ha in
lemma cover (w : W) : (∃ z, p F A z = w) ∨ (∃ z, h D A z = w) := by
  obtain ⟨⟨y,u⟩|⟨z,r⟩,rfl⟩ := A.quotient.surjective w
  · rcases F.cover y with ⟨x,rfl⟩|⟨z,rfl⟩
    · exact Or.inl ⟨(x,u),rfl⟩
    · obtain ⟨s,t,a,rfl⟩ := faceOnto D z
      exact Or.inr ⟨(s,t,a,hi u),by rw [h_hi,ha]; rfl⟩
  · obtain ⟨s,t,a,rfl⟩ := faceOnto D z
    exact Or.inr ⟨(s,t,a,lo r),h_lo D A s t a r⟩
def block (ha : A.attach = F.a) : Block j W where
  p := p F A
  h := h D A
  inj := inj F A
  cover := cover F A ha
  seam := seam F A ha
  eq := h_eq D A
lemma block_p (x : X) (u : I) :
    (block F A ha).p (x,u) = A.collar (F.i x,u) := rfl
lemma block_lo (s t : S1) (a r : I) :
    (block F A ha).h (s,t,a,lo r) = A.handle (((0,D.q (s,a)),t),r) :=
  h_lo D A s t a r
lemma block_hi (s t : S1) (a u : I) :
    (block F A ha).h (s,t,a,hi u) = A.collar (F.a ((0,D.q (s,a)),t),u) := by
  change h D A _ = _
  rw [h_hi,ha]
lemma block_torus (s t : S1) (a : I) :
    (block F A ha).h (s,t,a,1) = A.collar (F.a ((0,D.q (s,a)),t),0) := by
  have hz : hi 0 = 1 := by rw [hi,lo_zero,unitInterval.symm_zero]
  rw [← hz]
  exact block_hi F A ha s t a 0
end Forward
end
namespace Backward
abbrev Params := S1 × S1 × I × I
def face (D : Polar) (s t : S1) (a : I) : Face 1 := ((0, D.q (s,a)), t)
lemma face_onto (D : Polar) (z : Face 1) : ∃ s t a, face D s t a = z := by
  obtain ⟨⟨i,d⟩,t⟩ := z
  obtain ⟨⟨s,a⟩, rfl⟩ := D.onto d
  exact ⟨s,t,a,Prod.ext (Prod.ext (Subsingleton.elim _ _) rfl) rfl⟩
def diskParam (D : Polar) : C(Params,Face 1 × I) :=
  ⟨fun z => (face D z.1 z.2.1 z.2.2.1,z.2.2.2), by unfold face; fun_prop⟩
lemma diskQuot (D : Polar) : IsQuotientMap (diskParam D) := by
  apply (diskParam D).continuous.isClosedMap.isQuotientMap (diskParam D).continuous
  rintro ⟨z,b⟩
  obtain ⟨s,t,a,rfl⟩ := face_onto D z
  exact ⟨(s,t,a,b), rfl⟩
variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W]
  {D : Polar} {j : C(S1 × S1,X)} (F : Filling D j) (B : Block j W)
lemma coreFactors (D : Polar) : FactorsThrough B.h (diskParam D) := by
  rintro ⟨s,t,a,b⟩ ⟨s',t',a',b'⟩ h
  change (face D s t a,b) = (face D s' t' a',b') at h
  have ha := congrArg (fun z => z.1.1.2) h
  have ht := congrArg (fun z => z.1.2) h
  exact (B.eq _ _ _ _ _ _ _ _).mpr
    ⟨((D.eq _ _ _ _).mp ha).1, congrArg Prod.snd h,
      ((D.eq _ _ _ _).mp ha).2, Or.inr ht⟩
def core (D : Polar) : C(Face 1 × I,W) :=
  (diskQuot D).lift B.h (coreFactors B D)
lemma core_apply (D : Polar) (s t : S1) (a b : I) :
    core B D (face D s t a,b) = B.h (s,t,a,b) :=
  lift_apply (diskQuot D) B.h (coreFactors B D) (s,t,a,b)
lemma core_eq (D : Polar) (z z' : Face 1) (b b' : I) :
    core B D (z,b) = core B D (z',b') ↔
      b = b' ∧ z.1 = z'.1 ∧ (b = 0 ∨ z.2 = z'.2) := by
  obtain ⟨s,t,a,rfl⟩ := face_onto D z
  obtain ⟨s',t',a',rfl⟩ := face_onto D z'
  rw [core_apply, core_apply, B.eq]
  simp only [face, Prod.mk.injEq, true_and, D.eq]
  tauto
lemma core_seam (x : X) (u : I) (z : Face 1) (b : I) :
    B.p (x,u) = core B D (z,b) ↔ F.i x = F.a z ∧ b = hi u := by
  obtain ⟨s,t,a,rfl⟩ := face_onto D z
  rw [core_apply, B.seam, face, F.seam, and_assoc]
def upper (D : Polar) : C(Face 1 × I,W) :=
  ⟨fun z => core B D (z.1, hi z.2),
    (core B D).continuous.comp (continuous_fst.prodMk (cont_hi.comp continuous_snd))⟩
lemma upper_inj (D : Polar) : Injective (upper B D) := by
  rintro ⟨z,u⟩ ⟨z',u'⟩ h
  obtain ⟨hu,hd,ht⟩ := (core_eq B D z z' (hi u) (hi u')).mp h
  exact Prod.ext (Prod.ext hd (ht.resolve_left (hi_ne u))) (hi_inj hu)
def base : C((X × I) ⊕ (Face 1 × I),L9 × I) :=
  ⟨Sum.elim (fun p => (F.i p.1,p.2)) (fun q => (F.a q.1,q.2)),
   ((F.i.continuous.comp continuous_fst).prodMk continuous_snd).sumElim
    ((F.a.continuous.comp continuous_fst).prodMk continuous_snd)⟩
lemma baseQuot [CompactSpace X] : IsQuotientMap (base F) := by
  apply (base F).continuous.isClosedMap.isQuotientMap (base F).continuous
  rintro ⟨y,u⟩
  rcases F.cover y with ⟨x,rfl⟩ | ⟨z,rfl⟩
  · exact ⟨.inl (x,u),rfl⟩
  · exact ⟨.inr (z,u),rfl⟩
def preCollar (D : Polar) : C((X × I) ⊕ (Face 1 × I),W) :=
  ⟨_, B.p.continuous.sumElim (upper B D).continuous⟩
lemma upper_seam (x : X) (u : I) (z : Face 1) (v : I) :
    B.p (x,u) = upper B D (z,v) ↔ (F.i x,u) = (F.a z,v) := by
  change B.p (x,u) = core B D (z,hi v) ↔ _
  rw [core_seam F, hi_inj.eq_iff, Prod.mk.injEq, eq_comm (a := v)]
lemma collar_eq (p q : (X × I) ⊕ (Face 1 × I)) :
    preCollar B D p = preCollar B D q ↔ base F p = base F q := by
  rcases p with ⟨x,u⟩|⟨z,u⟩ <;> rcases q with ⟨y,v⟩|⟨w,v⟩
  · change B.p (x,u) = B.p (y,v) ↔ (F.i x,u) = (F.i y,v)
    rw [B.inj.eq_iff, Prod.mk.injEq, Prod.mk.injEq, F.inj.eq_iff]
  · exact upper_seam F B x u w v
  · exact eq_comm.trans ((upper_seam F B y v z u).trans eq_comm)
  · change upper B D (z,u) = upper B D (w,v) ↔ (F.a z,u) = (F.a w,v)
    rw [(upper_inj B D).eq_iff]
    simp only [Prod.mk.injEq, F.emb.injective.eq_iff]
variable [CompactSpace X]
def collar : C(L9 × I,W) :=
  (baseQuot F).lift (preCollar B D) (fun _ _ h => (collar_eq F B _ _).mpr h)
lemma collar_apply (p : (X × I) ⊕ (Face 1 × I)) :
    collar F B (base F p) = preCollar B D p :=
  lift_apply (baseQuot F) (preCollar B D) (fun _ _ h => (collar_eq F B _ _).mpr h) p
lemma collar_i (x : X) (u : I) : collar F B (F.i x,u) = B.p (x,u) :=
  collar_apply F B (.inl (x,u))
lemma collar_a (z : Face 1) (u : I) : collar F B (F.a z,u) = core B D (z,hi u) :=
  collar_apply F B (.inr (z,u))
lemma collar_inj : Injective (collar F B) := by
  intro x y h
  obtain ⟨p,rfl⟩ := (baseQuot F).surjective x
  obtain ⟨q,rfl⟩ := (baseQuot F).surjective y
  rw [collar_apply, collar_apply] at h
  exact (collar_eq F B _ _).mp h
def handle (D : Polar) : C(Face 1 × I,W) :=
  ⟨fun z => core B D (z.1,lo z.2),
    (core B D).continuous.comp (continuous_fst.prodMk (cont_lo.comp continuous_snd))⟩
omit [CompactSpace X] in
lemma polar (D : Polar) (z : Face 1) (r : I) (z' : Face 1) (r' : I) :
    handle B D (z,r) = handle B D (z',r') ↔
    r = r' ∧ z.1 = z'.1 ∧ (r = 0 ∨ z.2 = z'.2) := by
  change core B D (z,lo r) = core B D (z',lo r') ↔ _
  rw [core_eq, lo_inj.eq_iff, show lo r = 0 ↔ r = 0 by rw [← lo_zero, lo_inj.eq_iff, lo_zero]]
lemma wall (z : Face 1) : collar F B (F.a z,1) = handle B D (z,1) := by
  rw [collar_a, ← (lo_hi 1 1).mpr ⟨rfl,rfl⟩]
  rfl
lemma seam (x : L9 × I) (z : Face 1) (r : I) :
    collar F B x = handle B D (z,r) ↔ x = (F.a z,1) ∧ r = 1 := by
  constructor
  · intro h
    have hr : r = 1 := by
      obtain ⟨y,u⟩ := x
      rcases F.cover y with ⟨w,rfl⟩ | ⟨v,rfl⟩
      · rw [collar_i] at h
        exact ((lo_hi r u).mp ((core_seam F B w u z (lo r)).mp h).2).1
      · rw [collar_a] at h
        exact ((lo_hi r u).mp ((core_eq B D v z (hi u) (lo r)).mp h).1.symm).1
    subst r
    exact ⟨collar_inj F B (h.trans (wall F B z).symm),rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact wall F B z
lemma onto : Surjective (Sum.elim (collar F B) (handle B D)) := by
  intro w
  rcases B.cover w with ⟨⟨x,u⟩,rfl⟩ | ⟨⟨s,t,a,b⟩,rfl⟩
  · exact ⟨.inl (F.i x,u),collar_i F B x u⟩
  · rcases splitRad b with ⟨r,rfl⟩ | ⟨u,rfl⟩
    · exact ⟨.inr (face D s t a,r),core_apply B D s t a (lo r)⟩
    · exact ⟨.inl (F.a (face D s t a),u),
        (collar_a F B _ _).trans (core_apply B D s t a (hi u))⟩
variable [T2Space W]
def adjunction : Adjunction W L9 1 where
  attach := F.a
  collar := collar F B
  handle := handle B D
  embedded := collar_inj F B
  solidTori := F.emb
  seam := seam F B
  polar := polar B D
  quotient := by
    have hc := (collar F B).continuous.sumElim (handle B D).continuous
    exact hc.isClosedMap.isQuotientMap hc (onto F B)
@[simp] lemma attach_eq : (adjunction F B).attach = F.a := rfl
lemma collar_exterior (x : X) (u : I) :
    (adjunction F B).collar (F.i x,u) = B.p (x,u) := collar_i F B x u
lemma collar_torus (s t : S1) (a u : I) :
    (adjunction F B).collar (F.a ((0,D.q (s,a)),t),u) = B.h (s,t,a,hi u) :=
  (collar_a F B _ _).trans (core_apply B D s t a (hi u))
end Backward
end
end Dual
namespace EdgeWeight
open LensTower.Cyclic Path.Homotopic.Quotient
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [PathConnectedSpace Y]
  {b : Y} (χ : FundamentalGroup Y b →* Deck) (f : C(X,Y))
def w (a : C(I,X)) : ZMod 3 :=
  (wt χ (mk (⟨f.comp a, rfl, rfl⟩ : Path (f (a 0)) (f (a 1))))).toAdd
lemma loop (a : C(I,X)) (h0 : f (a 0) = b) (h1 : f (a 1) = b) :
    w χ f a = (χ (.fromPath (mk (⟨f.comp a, h0, h1⟩ : Path b b)))).toAdd := by
  let p : Path b b := ⟨f.comp a, h0, h1⟩
  change (wt χ (mk (p.cast h0 h1))).toAdd = (χ (.fromPath (mk p))).toAdd
  rw [wt_cast, wt_loop]
lemma square (s : C(I × I,X)) :
    w χ f ⟨fun t => s (t,0),by fun_prop⟩ + w χ f ⟨fun t => s (1,t),by fun_prop⟩ =
    w χ f ⟨fun t => s (0,t),by fun_prop⟩ + w χ f ⟨fun t => s (t,1),by fun_prop⟩ := by
  let : ContractibleSpace I :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0,le_rfl,zero_le_one⟩
  let p : Path ((0,0) : I × I) (1,0) := ⟨⟨fun t => (t,0),by fun_prop⟩,rfl,rfl⟩
  let q : Path ((1,0) : I × I) (1,1) := ⟨⟨fun t => (1,t),by fun_prop⟩,rfl,rfl⟩
  let r : Path ((0,0) : I × I) (0,1) := ⟨⟨fun t => (0,t),by fun_prop⟩,rfl,rfl⟩
  let u : Path ((0,1) : I × I) (1,1) := ⟨⟨fun t => (t,1),by fun_prop⟩,rfl,rfl⟩
  let F := f.comp s
  have he := (SimplyConnectedSpace.paths_homotopic (p.trans q) (r.trans u)).map F
  have hh := congrArg (wt χ) (Path.Homotopic.Quotient.eq.mpr he)
  rw [Path.map_trans, Path.map_trans, mk_trans, mk_trans, wt_trans, wt_trans] at hh
  exact congrArg Multiplicative.toAdd hh
end EdgeWeight
namespace Exterior
open FreeAbelianGroup
variable {X : Type} [TopologicalSpace X]
abbrev Edge (X : Type) [TopologicalSpace X] := C(I,X)
abbrev Sq (X : Type) [TopologicalSpace X] := C(I × I,X)
def horiz (s : Sq X) (y : I) : Edge X := ⟨fun t ↦ s (t,y),by fun_prop⟩
def vert (s : Sq X) (x : I) : Edge X := ⟨fun t ↦ s (x,t),by fun_prop⟩
structure Weight (X : Type) [TopologicalSpace X] where
  w : Edge X → ZMod 3
  closed : ∀ s : Sq X, w (horiz s 0) + w (vert s 1) = w (vert s 0) + w (horiz s 1)
  zero : ∀ x, w (.const I x) = 0
namespace Weight
variable (a b : Weight X)
def cup (s : Sq X) : ZMod 3 :=
  a.w (horiz s 0) * b.w (vert s 1) - a.w (vert s 0) * b.w (horiz s 1)
end Weight
end Exterior
end
namespace LensTower
noncomputable section
lemma connectedLensCharacter (x : L9) :
    ∃ χ : FundamentalGroup L9 x →* Cyclic.Deck, Surjective χ := by
  obtain ⟨f, hf⟩ := lensMonodromy x
  let e : C ≃* Cyclic.Deck :=
    mulEquivOfCyclicCardEq (cardC.trans (Nat.card_zmod 3).symm)
  let s : Cᵐᵒᵖ ≃* C := MulOpposite.opMulEquiv.symm
  exact ⟨e.toMonoidHom.comp
    (s.toMonoidHom.comp f),
    e.surjective.comp (s.surjective.comp hf)⟩
end
end LensTower
noncomputable section
namespace EdgeWeight
open LensTower.Cyclic LensTower Path.Homotopic.Quotient
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
lemma of_path [PathConnectedSpace Y] {b : Y} (χ : FundamentalGroup Y b →* Deck)
    (f : C(X,Y)) (a : C(I,X)) (p : Path b b) (h : p.toContinuousMap = f.comp a) :
    w χ f a = (χ (.fromPath (mk p))).toAdd := by
  have h0 := (congr_fun h 0).symm.trans p.source
  have h1 := (congr_fun h 1).symm.trans p.target
  have he : (⟨f.comp a, h0, h1⟩ : Path b b) = p := by
    ext1
    funext t
    exact (congr_fun h t).symm
  rw [loop χ f a h0 h1, he]
lemma trivial [PathConnectedSpace Y] {b : Y} (χ : FundamentalGroup Y b →* Deck)
    (f : C(X,Y)) (a : C(I,X))
    (h : ∃ p : Path b b, p.toContinuousMap = f.comp a ∧ Path.Homotopic p (Path.refl b)) :
    w χ f a = 0 := by
  obtain ⟨p, hp, he⟩ := h
  rw [of_path χ f a p hp, Path.Homotopic.Quotient.eq.mpr he]
  change (χ 1).toAdd = 0
  rw [map_one]
  rfl
end EdgeWeight
namespace PiHandle
section
open Set Filter LensTower.Cyclic Path.Homotopic.Quotient
variable {W : Type*} [TopologicalSpace W] {U V : Set W} [PathConnectedSpace ↥U]
  {Γ : Type} [CommGroup Γ]
  {b : U} (χ : FundamentalGroup ↥U b →* Γ)
structure Coordinates (χ : FundamentalGroup ↥U b →* Γ) (V : Set W) where
  off : U → Γ
  transport : ∀ {x y : U} (p : Path x y), (∀ t, (p t).val ∈ V) →
    off y = off x * wt χ (Path.Homotopic.Quotient.mk p)
lemma coordinates (hUV : IsPathConnected (U ∩ V)) (hb : b.val ∈ V)
    (hk : ∀ p : Path b b, (∀ t, (p t).val ∈ V) → χ (.fromPath (Path.Homotopic.Quotient.mk p)) = 1) :
    Nonempty (Coordinates χ V) := by
  classical
  let D := (Subtype.val : U → W) ⁻¹' V
  have hD : IsPathConnected D := by
    rw [show D = (Subtype.val : U → W) ⁻¹' (U ∩ V) by
      ext x; exact ⟨fun h => ⟨x.prop, h⟩, fun h => h.2⟩]
    exact hUV.preimage_coe inter_subset_left
  let r (x : U) (hx : x ∈ D) := hD.joinedIn b hb x hx
  let off : U → Γ := fun x => if h : x ∈ D then wt χ (Path.Homotopic.Quotient.mk (r x h).somePath) else 1
  refine ⟨off, ?_⟩
  intro x y p hp
  have hx : x ∈ D := by simpa [D] using hp 0
  have hy : y ∈ D := by simpa [D] using hp 1
  let q := (r x hx).somePath
  let s := (r y hy).somePath
  have he : wt χ (Path.Homotopic.Quotient.mk ((q.trans p).trans s.symm)) = 1 := by
    rw [wt_loop]
    apply hk
    exact joined_mem (D := D) (joined_mem (r x hx).somePath_mem hp)
      (fun t => (r y hy).somePath_mem _)
  rw [mk_trans, mk_trans, wt_trans, wt_trans, mk_symm] at he
  simp only [off, dite_eq_left hx, dite_eq_left hy]
  apply mul_right_cancel (b := wt χ (symm (Path.Homotopic.Quotient.mk s)))
  rw [he, ← wt_trans, trans_symm, wt_refl]
namespace Coordinates
structure Space (c : Coordinates χ V) where
  point : W
  tag : Γ
variable {χ} (c : Coordinates χ V)
def left (z : Total χ) : Space χ c := ⟨z.point.val, z.tag / c.off z.point⟩
def right (z : V × Γ) : Space χ c := ⟨z.1.val, z.2⟩
def proj (z : Space χ c) : W := z.point
variable [TopologicalSpace Γ]
instance : TopologicalSpace (Space χ c) :=
  TopologicalSpace.coinduced (left c) inferInstance ⊔
  TopologicalSpace.coinduced (right c) inferInstance
lemma continuous_left : Continuous (left c) := ⟨fun _ h => h.1⟩
lemma continuous_right : Continuous (right c) := ⟨fun _ h => h.2⟩
lemma continuous_proj : Continuous (proj c) := by
  constructor
  intro S hS
  exact ⟨hS.preimage (continuous_subtypeVal.comp (cont_pr χ)),
    hS.preimage (continuous_subtypeVal.comp continuous_fst)⟩
def leftEquiv : Total χ ≃ proj c ⁻¹' U where
  toFun z := ⟨left c z, z.point.prop⟩
  invFun z := ⟨⟨z.val.point, z.prop⟩, z.val.tag * c.off ⟨z.val.point, z.prop⟩⟩
  left_inv := by rintro ⟨⟨x,hx⟩,a⟩; simp [left]
  right_inv := by rintro ⟨⟨x,a⟩,hx⟩; simp [left]
def rightEquiv : V × Γ ≃ proj c ⁻¹' V where
  toFun z := ⟨right c z, z.1.prop⟩
  invFun z := (⟨z.val.point,z.prop⟩, z.val.tag)
  left_inv _ := rfl
  right_inv _ := rfl
lemma open_right (hv : IsOpen V) : IsOpenMap (right c) := by
  intro S hS
  change IsOpen (left c ⁻¹' (right c '' S)) ∧ IsOpen (right c ⁻¹' (right c '' S))
  refine ⟨?_, ?_⟩
  · rw [open_iff]
    rintro z ⟨⟨v,a⟩, hs, he⟩
    have ex : v.val = z.point.val := congrArg Space.point he
    have ea : a = z.tag / c.off z.point := congrArg Space.tag he
    let f : V → V × Γ := fun y => (y, a)
    have hf : Continuous f := continuous_id.prodMk continuous_const
    let D := Subtype.val '' (f ⁻¹' S)
    have ho : IsOpen D := hv.isOpenMap_subtypeVal _ (hS.preimage hf)
    refine ⟨Subtype.val ⁻¹' D, ho.preimage continuous_subtypeVal,
      ⟨v, hs, ex⟩, fun y p hp => ?_⟩
    have hp' : ∀ t, (p t).val ∈ V := by
      intro t
      obtain ⟨w, _, hw⟩ := hp t
      exact hw ▸ w.prop
    have hy : y.val ∈ D := by simpa using hp 1
    obtain ⟨w, hw, ew⟩ := hy
    refine ⟨(w, a), hw, ?_⟩
    change Space.mk w.val a = Space.mk y.val (z.tag * wt χ (Path.Homotopic.Quotient.mk p) / c.off y)
    rw [ew, ea, c.transport p hp', mul_div_mul_right_eq_div]
  · have hi : Injective (right c) := by
      rintro ⟨⟨x,hx⟩,a⟩ ⟨⟨y,hy⟩,b⟩ e
      exact Prod.ext (Subtype.ext (congrArg Space.point e)) (congrArg Space.tag e)
    rwa [preimage_image_eq _ hi]
variable [DiscreteTopology Γ]
lemma open_left [LocallyPathConnectedSpace ↥U] (hu : IsOpen U) (hv : IsOpen V) :
    IsOpenMap (left c) := by
  intro S hS
  change IsOpen (left c ⁻¹' (left c '' S)) ∧ IsOpen (right c ⁻¹' (left c '' S))
  refine ⟨?_, ?_⟩
  · have hi : Injective (left c) := by
      intro x y e
      exact (leftEquiv c).injective (Subtype.ext e)
    rwa [preimage_image_eq _ hi]
  · rw [isOpen_iff_mem_nhds]
    rintro z ⟨w, hw, he⟩
    have ex : w.point.val = z.1.val := congrArg Space.point he
    have ea : w.tag / c.off w.point = z.2 := congrArg Space.tag he
    obtain ⟨D, hd, hx, hs⟩ := (open_iff χ _).mp hS w hw
    let B := pathComponentIn (D ∩ (Subtype.val : U → W) ⁻¹' V) w.point
    have hop : IsOpen B := (hd.inter (hv.preimage continuous_subtypeVal)).pathComponentIn _
    have hm : w.point ∈ B := mem_pathComponentIn_self ⟨hx, show w.point.val ∈ V from ex.symm ▸ z.1.prop⟩
    have h₁ : (fun y : V × Γ => y.1.val) ⁻¹' (Subtype.val '' B) ∈ 𝓝 z :=
      ((hu.isOpenMap_subtypeVal _ hop).preimage
        (continuous_subtypeVal.comp continuous_fst)).mem_nhds ⟨w.point, hm, ex⟩
    have h₂ : (Prod.snd : V × Γ → Γ) ⁻¹' {z.2} ∈ 𝓝 z :=
      ((isOpen_discrete _).preimage continuous_snd).mem_nhds rfl
    filter_upwards [h₁, h₂] with u hux hua
    obtain ⟨y, hy, ey⟩ := hux
    have j : JoinedIn (D ∩ (Subtype.val : U → W) ⁻¹' V) w.point y := hy
    refine ⟨_, hs y j.somePath (fun t => (j.somePath_mem t).1), ?_⟩
    change u.2 = z.2 at hua
    change y.val = u.1.val at ey
    change Space.mk y.val (w.tag * wt χ (Path.Homotopic.Quotient.mk j.somePath) / c.off y) = Space.mk u.1.val u.2
    rw [c.transport j.somePath (fun t => (j.somePath_mem t).2), mul_div_mul_right_eq_div,
      ey, ea, hua]
def rightHomeo (hv : IsOpen V) : V × Γ ≃ₜ proj c ⁻¹' V :=
  (rightEquiv c).toHomeomorphOfContinuousOpen
    ((continuous_right c).subtype_mk _) ((open_right c hv).subtype_mk _)
def leftHomeo [LocallyPathConnectedSpace ↥U] (hu : IsOpen U) (hv : IsOpen V) :
    Total χ ≃ₜ proj c ⁻¹' U :=
  (leftEquiv c).toHomeomorphOfContinuousOpen
    ((continuous_left c).subtype_mk _) ((open_left c hu hv).subtype_mk _)
lemma isCovering [LocallyPathConnectedSpace ↥U] (hu : IsOpen U) (hv : IsOpen V)
    (hcov : ∀ x, x ∈ U ∨ x ∈ V) (hχ : IsCoveringMap (pr χ)) :
    IsCoveringMap (proj c) := by
  intro x
  rcases hcov x with hx | hx
  · have h : IsCoveringMap (U.restrictPreimage (proj c)) := by
      rw [← IsCoveringMap.comp_homeomorph_iff (leftHomeo c hu hv)]
      exact hχ
    exact IsCoveringMapOn.of_isCoveringMap_restrictPreimage _ hu
      (hu.preimage (continuous_proj c)) h x hx
  · apply IsEvenlyCovered.to_isEvenlyCovered_preimage («I» := Γ)
    exact ⟨inferInstance, V, hx, hv, hv.preimage (continuous_proj c),
      (rightHomeo c hv).symm, fun _ => rfl⟩
omit [DiscreteTopology Γ] in
lemma ker (hp : IsCoveringMap (proj c)) :
    (FundamentalGroup.map (incl U) b).ker ≤ χ.ker := by
  intro γ e
  obtain ⟨p, hp'⟩ := mk_surjective (FundamentalGroup.toPath γ)
  let q := (lift χ 1 p).map (continuous_left c)
  have he : (Path.Homotopic.Quotient.mk q).map ⟨proj c, hp.continuous⟩ = refl b.val := by
    change (Path.Homotopic.Quotient.mk p).map (incl U) = refl b.val
    rw [hp']
    exact congrArg FundamentalGroup.toPath (MonoidHom.mem_ker.mp e)
  have h := hp.monodromy_map (Path.Homotopic.Quotient.mk q)
  erw [he, hp.monodromy_refl] at h
  have ht := congrArg (fun z : proj c ⁻¹' {b.val} => z.val.tag) h
  change 1 / c.off b = 1 * wt χ (Path.Homotopic.Quotient.mk p) / c.off b at ht
  rw [one_mul, hp', wt_loop] at ht
  exact (div_left_inj.mp ht).symm
end Coordinates
lemma extend_of_cover [LocallyPathConnectedSpace ↥U] (hu : IsOpen U) (hv : IsOpen V)
    (hcov : ∀ x, x ∈ U ∨ x ∈ V) (hV : IsSimplyConnected V)
    (hUV : IsPathConnected (U ∩ V)) (hb : b.val ∈ V)
    (χ : FundamentalGroup ↥U b →* Deck) (hχ : IsCoveringMap (pr χ))
    (hk : ∀ p : Path b b, (∀ t, (p t).val ∈ V) → χ (.fromPath (Path.Homotopic.Quotient.mk p)) = 1) :
    ∃ ψ : FundamentalGroup W b.val →* Deck, ψ.comp (FundamentalGroup.map (incl U) b) = χ := by
  obtain ⟨c⟩ := coordinates χ hUV hb hk
  have h := c.ker (c.isCovering hu hv hcov hχ)
  have hs := incl_surj U V hu hv hcov hV hUV b
  exact ⟨MonoidHom.liftOfSurjective _ hs ⟨χ, h⟩, MonoidHom.liftOfRightInverse_comp ..⟩
end
section
open Set LensTower.Cyclic LensTower Path.Homotopic.Quotient
variable {W : Type*} [TopologicalSpace W]
abbrev overlap (U V : Set W) : C(↥(U ∩ V), ↥U) :=
  ⟨fun x => ⟨x.val, x.prop.1⟩, continuous_subtypeVal.subtype_mk _⟩
lemma connected_of_equiv {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    (e : W ≃ₕ X) : PathConnectedSpace W := by
  have r (x : W) := e.left_inv.some.evalAt x
  exact ⟨⟨e.invFun (arbitrary X)⟩, fun x y =>
    ⟨((r x).symm.trans ((somePath (e x) (e y)).map
      e.invFun.continuous)).trans (r y)⟩⟩
lemma lens_character [LocallyPathConnectedSpace W] (U V : Set W)
    (hu : IsOpen U) (hv : IsOpen V) (hcov : ∀ x, x ∈ U ∨ x ∈ V)
    (hV : IsSimplyConnected V) (hUV : IsPathConnected (U ∩ V))
    (hU : ChartCondition ↥U)
    (e : ↥U ≃ₕ L9) (x : ↥(U ∩ V))
    (δ : FundamentalGroup ↥(U ∩ V) x) (hδ : ∀ γ, ∃ n : ℤ, δ ^ n = γ)
    (hk : ∃ χ : FundamentalGroup L9 (e (overlap U V x)) →* Deck, Surjective χ ∧
      χ (FundamentalGroup.map (e.toFun.comp (overlap U V)) x δ) = 1) :
    ∃ (b : W) (χ : FundamentalGroup W b →* Deck), Surjective χ := by
  let b := overlap U V x
  let := hu.locallyPathConnectedSpace
  let := connected_of_equiv e
  obtain ⟨χ,hχ,hk⟩ := hk
  let φ := χ.comp (FundamentalGroup.map e.toFun b)
  have hφ := hχ.comp (equiv_bij e b).2
  have hd : φ (FundamentalGroup.map (overlap U V) x δ) = 1 := by
    have h : FundamentalGroup.map (e.toFun.comp (overlap U V)) x δ =
        FundamentalGroup.map e.toFun b (FundamentalGroup.map (overlap U V) x δ) :=
      congrArg FundamentalGroup.fromPath Path.Homotopic.Quotient.map_comp
    exact (congrArg χ h).symm.trans hk
  have hk' (p : Path b b) (hp : ∀ t, (p t).val ∈ V) : φ (.fromPath (mk p)) = 1 := by
    let q : Path x x :=
      { toFun := fun t => ⟨(p t).val, (p t).prop, hp t⟩
        source' := Subtype.ext (congrArg (Subtype.val : U → W) p.source)
        target' := Subtype.ext (congrArg (Subtype.val : U → W) p.target) }
    obtain ⟨n, hn⟩ := hδ (.fromPath (mk q))
    change φ (FundamentalGroup.map (overlap U V) x (.fromPath (mk q))) = 1
    rw [← hn, map_zpow, map_zpow, hd, one_zpow]
  obtain ⟨ψ, hψ⟩ := extend_of_cover hu hv hcov hV hUV x.prop.2 φ (covering φ hU) hk'
  refine ⟨_, ψ, fun y => ?_⟩
  obtain ⟨γ, hγ⟩ := hφ y
  exact ⟨_, (congr_fun hψ γ).trans hγ⟩
end
section
open CapHomology Metric
open scoped ContinuousMap Real
def roundCircle : S1 ≃ₜ Circle := by
  let E := Complex.orthonormalBasisOneI.repr
  let e : S1 ≃ ↥(sphere (0 : ℂ) 1) :=
    { toFun := fun x => ⟨E.symm x, mem_sphere_zero_iff_norm.mpr
        ((E.symm.norm_map _).trans (mem_sphere_zero_iff_norm.mp x.prop))⟩
      invFun := fun z => ⟨E z, mem_sphere_zero_iff_norm.mpr
        ((E.norm_map _).trans (mem_sphere_zero_iff_norm.mp z.prop))⟩
      left_inv := fun _ => Subtype.ext (E.apply_symm_apply _)
      right_inv := fun _ => Subtype.ext (E.symm_apply_apply _) }
  exact (show S1 ≃ₜ ↥(sphere (0 : ℂ) 1) from
    ⟨e, (E.symm.continuous.comp continuous_subtypeVal).subtype_mk _,
      (E.continuous.comp continuous_subtypeVal).subtype_mk _⟩)
abbrev Period := ↥(AddSubgroup.zmultiples (2 * π))
def circlePi (x : Circle) : FundamentalGroup Circle x ≃* Multiplicative Period := by
  let h := Circle.isAddQuotientCoveringMap_exp
  let y := (h.toIsQuotientMap.surjective x).choose
  exact (h.fundamentalGroupEquiv (x := x)
    ⟨y, (h.toIsQuotientMap.surjective x).choose_spec⟩).trans MulOpposite.opMulEquiv.symm
variable {X : Type*} [TopologicalSpace X]
def winding (f : X ≃ₕ S1) (x : X) : FundamentalGroup X x ≃* Multiplicative Period := by
  let e := f.trans roundCircle.toHomotopyEquiv
  exact (MulEquiv.ofBijective _ (equiv_bij e x)).trans (circlePi (e x))
def turn : Multiplicative Period := Multiplicative.ofAdd
  ⟨2 * π, AddSubgroup.mem_zmultiples _⟩
def generator (f : X ≃ₕ S1) (x : X) : FundamentalGroup X x :=
  (winding f x).symm turn
lemma generates (f : X ≃ₕ S1) (x : X) :
    ∀ γ, ∃ n : ℤ, generator f x ^ n = γ := by
  intro γ
  obtain ⟨n, hn⟩ := (winding f x γ).toAdd.prop
  refine ⟨n, (winding f x).injective ?_⟩
  rw [map_zpow, generator, MulEquiv.apply_symm_apply]
  exact congrArg Multiplicative.ofAdd (Subtype.ext hn)
end
end PiHandle
end
namespace LensTower.Pull
variable {W E L : Type} [TopologicalSpace W] [TopologicalSpace E] [TopologicalSpace L]
  {p : E → W}
lemma lifted (hp : IsCoveringMap p) (g : I → L → W) (a : L → E)
    (hg : Continuous (fun z : I × L => g z.1 z.2)) (ha : Continuous a)
    (h₀ : ∀ x, g 0 x = p (a x)) :
    ∃ F : C(I × L,E), (∀ t x, p (F (t,x)) = g t x) ∧ ∀ x, F (0,x) = a x := by
  let G : C(I × L,W) := ⟨_,hg⟩
  let f : C(L,E) := ⟨a,ha⟩
  exact ⟨hp.liftHomotopy G f h₀,fun t x => congrFun (hp.liftHomotopy_lifts G f h₀) (t,x),
    hp.liftHomotopy_zero G f h₀⟩
lemma ofRetraction (hp : IsCoveringMap p)
    (U : Set W) (i : C(L, W)) (r : C(↥U, L)) (s : C(L, ↥U))
    (hi : ∀ x, (s x).val = i x) (hr : ∀ x, r (s x) = x)
    (H : ContinuousMap.Homotopy (s.comp r) (idMap ↥U))
    (hfix : ∀ t x, H (t, s x) = s x) :
    Nonempty (↥(p ⁻¹' U) ≃ₕ Pull i p) := by
  let q : C(↥(p ⁻¹' U), ↥U) := ⟨U.restrictPreimage p, hp.continuous.restrictPreimage⟩
  obtain ⟨F,hf,hf₀⟩ := lifted hp (fun t x => (H.symm (t,q x)).val) Subtype.val
    (by fun_prop) continuous_subtypeVal (fun x => congrArg Subtype.val (H.symm.apply_zero (q x)))
  have hf₁ (x) : i (r (q x)) = p (F (1, x)) := by
    rw [hf, H.symm.apply_one]
    exact (hi _).symm
  let f : C(↥(p ⁻¹' U), Pull i p) :=
    ⟨fun x ↦ ⟨(r (q x), F (1, x)), hf₁ x⟩, by fun_prop⟩
  have hm (y : Pull i p) : y.val.2 ∈ p ⁻¹' U := by
    rw [Set.mem_preimage, ← y.prop, ← hi]
    exact (s _).prop
  let g : C(Pull i p, ↥(p ⁻¹' U)) :=
    ⟨fun y ↦ ⟨y.val.2, hm y⟩, by fun_prop⟩
  refine ⟨⟨f, g, ?_, ?_⟩⟩
  · apply Homotopic.symm
    have hU (z : I × ↥(p ⁻¹' U)) : F z ∈ p ⁻¹' U := by
      rw [Set.mem_preimage, ← Prod.mk.eta (p := z), hf]
      exact (H.symm _).prop
    exact ⟨⟨⟨fun z ↦ ⟨F z, hU z⟩, by fun_prop⟩, fun x ↦ Subtype.ext (hf₀ x),
      fun _ ↦ rfl⟩⟩
  · have hg (y : Pull i p) : q (g y) = s y.val.1 :=
      Subtype.ext (y.prop.symm.trans (hi _).symm)
    have he : f.comp g = idMap (Pull i p) := by
      ext y : 1
      apply Subtype.ext
      refine Prod.ext ?_ ?_
      · change r (q (g y)) = y.val.1
        rw [hg, hr]
      · exact congrFun (hp.eq_of_comp_eq
          (g₁ := fun t : I ↦ F (t, g y)) (g₂ := fun _ ↦ y.val.2)
          (by fun_prop) continuous_const (by
            funext t
            rw [Function.comp_apply, Function.comp_apply, hf, hg]
            change (H (σ t, s y.val.1)).val = p y.val.2
            rw [hfix, hi, y.prop]) 0 (hf₀ _)) 1
    rw [he]
end LensTower.Pull
namespace TrivialLift
variable {W E : Type} [TopologicalSpace W] [TopologicalSpace E] {p : E → W}
lemma overSubset (hp : IsCoveringMap p)
    (B : Set W) (w : W) (H : C(I × B, W))
    (h₀ : ∀ b, H (0, b) = b.val) (h₁ : ∀ b, H (1, b) = w) :
    Nonempty (↥(p ⁻¹' B) ≃ₜ (↥(p ⁻¹' {w}) × ↥B)) := by
  let q : C(↥(p ⁻¹' B), ↥B) := ⟨B.restrictPreimage p, hp.continuous.restrictPreimage⟩
  obtain ⟨F,hf,hf₀⟩ := LensTower.Pull.lifted hp (fun t x => H (t,q x)) Subtype.val
    (by fun_prop) continuous_subtypeVal (fun x => h₀ (q x))
  obtain ⟨G,hg,hg₀⟩ := LensTower.Pull.lifted hp
    (fun t (y : ↥(p ⁻¹' {w}) × B) => H (σ t,y.2)) (fun y => y.1.val)
    (by fun_prop) (by fun_prop) (fun y => by rw [unitInterval.symm_zero,h₁]; exact y.1.prop.symm)
  have hg₁ (y) : p (G (1, y)) = y.2.val := by
    rw [hg, unitInterval.symm_one, h₀]
  have inverse (x : ↥(p ⁻¹' B)) (y : ↥(p ⁻¹' {w}) × ↥B) (eq : q x = y.2) :
      F (1, x) = y.1.val ↔ G (1, y) = x.val := by
    have uniq := hp.eq_of_comp_eq
      (g₁ := fun t : I ↦ F (t, x)) (g₂ := fun t : I ↦ G (σ t, y))
      (by fun_prop) (by fun_prop) (by
        funext t
        rw [Function.comp_apply, Function.comp_apply, hf, hg, unitInterval.symm_symm, eq])
    constructor
    · intro h
      have e := congrFun (uniq 1 (by rw [unitInterval.symm_one, hg₀, h])) 0
      rw [hf₀, unitInterval.symm_zero] at e
      exact e.symm
    · intro h
      have e := congrFun (uniq 0 (by rw [unitInterval.symm_zero, hf₀, h])) 1
      rw [unitInterval.symm_one, hg₀] at e
      exact e
  let f : ↥(p ⁻¹' B) → ↥(p ⁻¹' {w}) × ↥B :=
    fun x ↦ (⟨F (1, x), (hf 1 x).trans (h₁ (q x))⟩, q x)
  let g : ↥(p ⁻¹' {w}) × ↥B → ↥(p ⁻¹' B) :=
    fun y ↦ ⟨G (1, y), show p (G (1, y)) ∈ B by rw [hg₁]; exact y.2.property⟩
  refine ⟨{ toFun := f, invFun := g, left_inv := ?_, right_inv := ?_,
            continuous_toFun := ?_, continuous_invFun := ?_ }⟩
  · intro x
    exact Subtype.ext ((inverse x (f x) rfl).mp rfl)
  · intro y
    have e : q (g y) = y.2 := Subtype.ext (hg₁ y)
    exact Prod.ext (Subtype.ext ((inverse (g y) y e).mpr rfl)) e
  · unfold f
    fun_prop
  · unfold g
    fun_prop
lemma threeSheets (hp : IsCoveringMap p) (hd : ∀ w, card (p ⁻¹' {w}) = 3)
    {B V : Set W} (hv : ContractibleSpace ↥V) (h : B ⊆ V) :
    Nonempty (↥(p ⁻¹' B) ≃ₜ (Fin 3 × ↥B)) := by
  obtain ⟨w, ⟨H⟩⟩ := id_nullhomotopic ↥V
  let i : C(↥B, ↥V) := ⟨Set.inclusion h, continuous_inclusion h⟩
  let H' : C(I × ↥B, W) := ⟨fun z ↦ (H (z.1, i z.2)).val, by fun_prop⟩
  obtain ⟨e⟩ := overSubset hp B w.val H'
    (fun b ↦ congrArg Subtype.val (H.apply_zero (i b)))
    (fun b ↦ congrArg Subtype.val (H.apply_one (i b)))
  let : DiscreteTopology (p ⁻¹' {w.val}) := (hp w.val).discreteTopology_fiber
  let : Finite (p ⁻¹' {w.val}) := Nat.finite_of_card_ne_zero (by rw [hd]; decide)
  let d := (Finite.equivFinOfCardEq (hd w.val)).toHomeomorphOfDiscrete
  exact ⟨e.trans (d.prodCongr (.refl ↥B))⟩
lemma twoSets (hp : IsCoveringMap p) (hd : ∀ w, card (p ⁻¹' {w}) = 3)
    (U V : Set W) (hv : ContractibleSpace ↥V)
    (hc : Nonempty (↥(U ∩ V : Set W) ≃ₕ CapHomology.S1)) :
    Nonempty (↥(p ⁻¹' V) ≃ₕ (Fin 3)) ∧
    Nonempty (↥(p ⁻¹' U ∩ p ⁻¹' V : Set E) ≃ₕ
      (Fin 3 × CapHomology.S1)) := by
  obtain ⟨e⟩ := threeSheets hp hd hv (Set.Subset.refl V)
  obtain ⟨f⟩ := threeSheets hp hd hv (Set.inter_subset_right (s := U))
  obtain ⟨c⟩ := hc
  let i := ContinuousMap.HomotopyEquiv.refl (Fin 3)
  exact ⟨⟨e.toHomotopyEquiv.trans (CapHomology.contractRight _ _)⟩,
    ⟨f.toHomotopyEquiv.trans (i.prodCongr c)⟩⟩
end TrivialLift
noncomputable section
namespace CapHomology.RealHandle.Adjunction
section
open LensTower Chiral
variable {W E : Type} [TopologicalSpace W] [TopologicalSpace E]
  (A : Adjunction W L9 1)
def incoming : C(L9, W) := (PiHandle.incl A.U).comp A.spine
def ontoEnd : ↥A.U ≃ₕ L9 := by
  refine ⟨A.proj,A.spine,⟨A.spineRetract.choose⟩,?_⟩
  have h : A.proj.comp A.spine = idMap _ :=
    map_ext A.proj_spine
  rw [h]
lemma eitherSide (x : W) : x ∈ A.U ∨ x ∈ A.V :=
  show x ∈ A.U ∪ A.V by rw [A.union]; exact Set.mem_univ _
lemma handleSimplyConnected : IsSimplyConnected A.V := by
  have := A.contractV
  exact inferInstanceAs (SimplyConnectedSpace ↥A.V)
open Cuts SphereCuts in
lemma overlapConnected : IsPathConnected (A.U ∩ A.V) := by
  have := CapHomology.Mesh.connectedCircle
  exact isPathConnected_iff_pathConnectedSpace.mpr (PiHandle.connected_of_equiv A.oneOverlap)
lemma endOnto (x : L9) : Surjective (FundamentalGroup.map A.incoming x) :=
  PiHandle.end_surj A.U A.V A.openU A.openV A.eitherSide
    A.handleSimplyConnected A.overlapConnected A.ontoEnd.symm x
include A in
lemma pullHandle [PathConnectedSpace E] {p : E → W} (hp : IsCoveringMap p)
    (hd : ∀ w, card (p ⁻¹' {w}) = 3) : HandleCover E L3 3 := by
  obtain ⟨x⟩ := (inferInstance : Nonempty L9)
  obtain ⟨e,_⟩ := Pull.lensRestr A.incoming hp hd x (A.endOnto x)
  obtain ⟨H,fix⟩ := A.spineRetract
  obtain ⟨h⟩ := Pull.ofRetraction hp A.U A.incoming A.proj A.spine
    (fun _ ↦ rfl) A.proj_spine H fix
  obtain ⟨v,m⟩ := TrivialLift.twoSets hp hd A.U A.V A.contractV ⟨A.oneOverlap⟩
  exact ⟨p ⁻¹' A.U, p ⁻¹' A.V, A.openU.preimage hp.continuous, A.openV.preimage hp.continuous,
    by rw [← Set.preimage_union, A.union, Set.preimage_univ],
    ⟨h.trans e.symm.toHomotopyEquiv⟩, v, m⟩
include A in
lemma rankBounds [PathConnectedSpace E] {p : E → W} (hp : IsCoveringMap p)
    (hd : ∀ w, card (p ⁻¹' {w}) = 3) :
    AtMost (H2 W) 1 ∧ AtMost (H2 E) 3 :=
  ⟨A.rank Mesh.lens_nine, (A.pullHandle hp hd).handleRank Mesh.lens_three (componentBound 3)⟩
end
section
open LensTower LensTower.Cyclic unitInterval
def halfway : Middle := by
  refine ⟨⟨1 / 2,by norm_num,by norm_num⟩,?_,?_⟩
  · change (0 : ℝ) < 1 / 2
    norm_num
  · change (1 : ℝ) / 2 < 1
    norm_num
variable {W : Type} [TopologicalSpace W] (A : Adjunction W L9 1)
def attachingCircle (d : Disk) : C(S1,L9) :=
  ⟨fun z => A.attach ((0,d),z), A.attach.continuous.comp
    (continuous_const.prodMk continuous_id)⟩
def circleSection (d : Disk) : C(S1, ↥(A.U ∩ A.V : Set W)) :=
  ⟨fun z => A.annulus (((0,d),z),halfway),
    A.annulus.continuous.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)⟩
lemma angle_section (d : Disk) :
    A.oneOverlap.toFun.comp (A.circleSection d) = idMap S1 := by
  ext1 z
  change (A.annulus.symm (A.annulus (((0,d),z),halfway))).1.2 = z
  rw [Homeomorph.symm_apply_apply]
lemma project_section (d : Disk) (z : S1) :
    A.proj (PiHandle.overlap A.U A.V (A.circleSection d z)) = A.attach ((0,d),z) :=
  congrArg Prod.fst (A.back_shell ((0,d),z) ⟨halfway.val,halfway.property.1⟩)
lemma project_section_eq (d : Disk) :
    (A.ontoEnd.toFun.comp (PiHandle.overlap A.U A.V)).comp (A.circleSection d) =
      A.attachingCircle d := map_ext (A.project_section d)
def sectionEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) (s : C(Y,X)) (h : e.toFun.comp s = idMap _) : Y ≃ₕ X := by
  refine ⟨s,e.toFun,by rw [h],?_⟩
  have k := e.left_inv.comp (Homotopic.refl s)
  rw [ContinuousMap.comp_assoc,h,ContinuousMap.comp_id,ContinuousMap.id_comp] at k
  exact (k.symm.comp (Homotopic.refl e.toFun)).trans e.left_inv
lemma circleSection_surj (d : Disk) (t : S1) :
    Surjective (FundamentalGroup.map (A.circleSection d) t) :=
  (PiHandle.equiv_bij (sectionEquiv A.oneOverlap _ (A.angle_section d)) t).2
def sectionGenerator (d : Disk) (t : S1) :
    FundamentalGroup ↥(A.U ∩ A.V : Set W) (A.circleSection d t) :=
  FundamentalGroup.map (A.circleSection d) t
    (PiHandle.generator (ContinuousMap.HomotopyEquiv.refl S1) t)
lemma sectionGenerates (d : Disk) (t : S1) :
    ∀ γ, ∃ n : ℤ, A.sectionGenerator d t ^ n = γ := by
  intro γ
  obtain ⟨δ,rfl⟩ := A.circleSection_surj d t γ
  obtain ⟨n,rfl⟩ := PiHandle.generates (ContinuousMap.HomotopyEquiv.refl S1) t δ
  exact ⟨n,(map_zpow _ _ _).symm⟩
lemma characterOfAttachingCircle [LocallyPathConnectedSpace W]
    (hU : ChartCondition ↥A.U) (d : Disk) (t : S1)
    (hk : ∃ χ : FundamentalGroup L9 (A.attachingCircle d t) →* LensTower.Cyclic.Deck,
      Surjective χ ∧ χ (FundamentalGroup.map (A.attachingCircle d) t
        (PiHandle.generator (ContinuousMap.HomotopyEquiv.refl S1) t)) = 1) :
    ∃ (b : W) (χ : FundamentalGroup W b →* LensTower.Cyclic.Deck), Surjective χ := by
  refine PiHandle.lens_character A.U A.V A.openU A.openV A.eitherSide
    A.handleSimplyConnected A.overlapConnected hU A.ontoEnd (A.circleSection d t)
      (A.sectionGenerator d t) (A.sectionGenerates d t) ?_
  rw [← A.project_section_eq d] at hk
  let f := A.ontoEnd.toFun.comp (PiHandle.overlap A.U A.V)
  have h : FundamentalGroup.map (f.comp (A.circleSection d)) t
      (PiHandle.generator (ContinuousMap.HomotopyEquiv.refl S1) t) =
      FundamentalGroup.map f (A.circleSection d t) (A.sectionGenerator d t) :=
    congrArg FundamentalGroup.fromPath Path.Homotopic.Quotient.map_comp
  obtain ⟨χ,hχ,hk⟩ := hk
  exact ⟨χ,hχ,(congrArg χ h).symm.trans hk⟩
end
end CapHomology.RealHandle.Adjunction
end
namespace HandleChart
open LensTower LensTower.Cyclic CapHomology.RealHandle
open Metric unitInterval
lemma lens : ChartCondition L9 := by
  intro y
  obtain ⟨x,rfl⟩ := covering9.toIsQuotientMap.surjective y
  let h := covering9.isCoveringMap.isLocalHomeomorph
  let _ : Fact (finrank ℝ LensTower.V = 3 + 1) := ⟨dimV⟩
  let E := EuclideanSpace ℝ (Fin 3)
  let e := (h.localInverseAt x).trans (chartAt E x)
  have hx : q9 x ∈ e.source := by
    refine ⟨h.apply_self_mem_localInverseAt_source, ?_⟩
    change h.localInverseAt x (q9 x) ∈ (chartAt E x).source
    rw [h.localInverseAt_apply_self]
    exact mem_chart_source E x
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp e.open_target _ (e.map_source hx)
  let := Metric.contractibleSpace_ball (x := e (q9 x)) hr
  refine ⟨e.symm '' ball (e (q9 x)) r, e.isOpen_image_symm_of_subset_target isOpen_ball sub,
    ⟨_,mem_ball_self hr,e.left_inv hx⟩,?_⟩
  exact (e.symm.homeomorphOfImageSubsetSource sub rfl).symm.toHomotopyEquiv.simplyConnectedSpace
variable {W L : Type} [TopologicalSpace W] [TopologicalSpace L] {k : ℕ}
lemma fiberRetraction (A : Adjunction W L k) :
    ∃ H : ContinuousMap.Homotopy (A.spine.comp A.proj) (idMap A.U),
      ∀ t x, A.proj (H (t,x)) = A.proj x := by
  have h : FactorsThrough A.expand A.qU := by
    apply A.matchU
    intro z
    ext1 t
    change A.shell (z,Adjunction.slide (Adjunction.top,t)) = A.base (A.attach z,1)
    rw [Adjunction.slide_top, A.wall]
  have a : ∀ x, A.expand x 0 = A.base (A.back (A.qU x)) := by
    rintro (x|⟨z,r⟩)
    · change A.base x = A.base (A.back (A.base x))
      rw [A.back_base]
    · change A.shell (z,Adjunction.slide (r,0)) = A.base (A.back (A.shell (z,r)))
      rw [Adjunction.slide_zero,A.wall,A.back_shell]
  have b : ∀ x, A.expand x 1 = A.qU x := by
    rintro (x|⟨z,r⟩)
    · rfl
    · change A.shell (z,Adjunction.slide (r,1)) = A.shell (z,r)
      rw [Adjunction.slide_one]
  obtain ⟨G,hG⟩ := deform A.quotientU (A.base.comp A.back) (.id _) A.expand h a b
  have preserve (t : I) (x : ↥A.U) : A.proj (G (t,x)) = A.proj x := by
    obtain ⟨y,rfl⟩ := A.quotientU.surjective x
    rw [hG]
    rcases y with y | ⟨z,r⟩
    · rfl
    · change (A.back (A.shell (z,Adjunction.slide (r,t)))).1 = (A.back (A.shell (z,r))).1
      rw [A.back_shell, A.back_shell]
  let F : ContinuousMap.Homotopy (A.spine.comp A.proj) (A.base.comp A.back) :=
    ⟨⟨fun p => A.base ((A.back p.2).1,p.1 * (A.back p.2).2), by fun_prop⟩,
       fun x => by simp [Adjunction.spine, Adjunction.proj], fun x => by simp⟩
  have preserveF (t : I) (x : ↥A.U) : A.proj (F (t,x)) = A.proj x := by
    change (A.back (A.base ((A.back x).1,t * (A.back x).2))).1 = (A.back x).1
    rw [A.back_base]
  refine ⟨F.trans G, fun t x => ?_⟩
  rw [ContinuousMap.Homotopy.trans_apply]
  split
  · exact preserveF _ x
  · exact preserve _ x
lemma restrict (A : Adjunction W L k) (S : Set L) :
    Nonempty (↥(A.proj ⁻¹' S) ≃ₕ ↥S) := by
  obtain ⟨H, hH⟩ := fiberRetraction A
  let p : C(↥(A.proj ⁻¹' S), ↥S) := ⟨S.restrictPreimage A.proj, A.proj.continuous.restrictPreimage⟩
  have mem (x : ↥S) : A.spine x.val ∈ A.proj ⁻¹' S := by
    rw [Set.mem_preimage, A.proj_spine]
    exact x.property
  let s : C(↥S, ↥(A.proj ⁻¹' S)) := ⟨fun x ↦ ⟨A.spine x.val, mem x⟩, by fun_prop⟩
  have stay (z : I × ↥(A.proj ⁻¹' S)) : H (z.1,z.2.val) ∈ A.proj ⁻¹' S := by
    rw [Set.mem_preimage, hH]
    exact z.2.property
  refine ⟨p,s,⟨⟨⟨fun z ↦ ⟨H (z.1,z.2.val), stay z⟩, by fun_prop⟩, ?_, ?_⟩⟩, ?_⟩
  · exact fun x ↦ Subtype.ext (H.apply_zero x.val)
  · exact fun x ↦ Subtype.ext (H.apply_one x.val)
  · have eq : p.comp s = idMap _ :=
      map_ext fun x ↦ Subtype.ext (A.proj_spine x.val)
    rw [eq]
variable (A : Adjunction W L9 1)
lemma chartsU : ChartCondition ↥A.U := by
  intro x
  obtain ⟨S, hS, hx, hs⟩ := lens (A.proj x)
  obtain ⟨e⟩ := restrict A S
  let := hs.simplyConnectedSpace
  exact ⟨_, hS.preimage A.proj.continuous, hx, e.simplyConnectedSpace⟩
include A in
lemma charts : ChartCondition W := by
  intro x
  rcases A.eitherSide x with hu | hv
  · obtain ⟨S, hS, hx, hs⟩ := chartsU A ⟨x,hu⟩
    exact ⟨Subtype.val '' S, A.openU.isOpenMap_subtypeVal _ hS, ⟨⟨x,hu⟩,hx,rfl⟩,
      IsEmbedding.subtypeVal.isSimplyConnected_image.mpr hs⟩
  · exact ⟨A.V, A.openV, hv, A.handleSimplyConnected⟩
include A in
lemma connected : PathConnectedSpace W := by
  have hu := isPathConnected_iff_pathConnectedSpace.mpr
    (PiHandle.connected_of_equiv A.ontoEnd)
  rw [pathConnectedSpace_iff_univ, ← A.union]
  exact hu.union A.handleSimplyConnected.isPathConnected A.overlapConnected.nonempty
include A in
lemma locally : LocallyPathConnectedSpace W := by
  let _ : Fact (finrank ℝ LensTower.V = 3 + 1) := ⟨dimV⟩
  let _ : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨by simp⟩
  let := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) S3
  let := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) CapHomology.S1
  let : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  exact A.quotGlue.locallyPathConnectedSpace
include A in
lemma cyclicCover [PathConnectedSpace W] [LocallyPathConnectedSpace W]
    {b : W} (χ : FundamentalGroup W b →* Deck) : IsCoveringMap (pr χ) :=
  covering χ (charts A)
end HandleChart
noncomputable section
namespace Exterior
open CapHomology CapHomology.RealHandle LensTower LensTower.Cyclic
variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W]
def weight {b : L9} (χ : FundamentalGroup L9 b →* Deck) (f : C(X,L9)) : Weight X where
  w := EdgeWeight.w χ f
  closed := EdgeWeight.square χ f
  zero x := congrArg Multiplicative.toAdd (Cyclic.wt_refl χ (f x))
structure Longitude (B : Adjunction W L9 1) (a : Edge X) where
  f : C(X,L9)
  d : Disk
  t : S1
  along : ∃ p : Path (B.attachingCircle d t) (B.attachingCircle d t),
    p.toContinuousMap = f.comp a ∧ Path.Homotopic.Quotient.mk p =
    (FundamentalGroup.map (B.attachingCircle d) t
      (PiHandle.generator (ContinuousMap.HomotopyEquiv.refl S1) t)).toPath
lemma extend {B : Adjunction W L9 1} {a : Edge X} (u : Longitude B a)
    (χ : FundamentalGroup L9 (B.attachingCircle u.d u.t) →* Deck)
    (hχ : Surjective χ) (hz : (weight χ u.f).w a = 0) :
    ∃ (b : W) (ψ : FundamentalGroup W b →* Deck), Surjective ψ := by
  have := HandleChart.locally B
  refine B.characterOfAttachingCircle (HandleChart.chartsU B) u.d u.t ⟨χ,hχ,?_⟩
  obtain ⟨p,hp,he⟩ := u.along
  change EdgeWeight.w χ u.f a = 0 at hz
  rw [EdgeWeight.of_path χ u.f a p hp,he] at hz
  exact congrArg Multiplicative.ofAdd hz
end Exterior
namespace Dual
open CapHomology.RealHandle LensTower Exterior
variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W] {D : Polar}
  {j : C(S1 × S1,X)}
def swap (j : C(S1 × S1,X)) : C(S1 × S1,X) := ⟨fun z ↦ j z.swap,by fun_prop⟩
abbrev angularTurn := PiHandle.generator (ContinuousMap.HomotopyEquiv.refl S1) point
def torus (j : C(S1 × S1,X)) (r : Path point point) : Sq X :=
  ⟨fun u ↦ j (r u.2,r u.1),by fun_prop⟩
namespace Filling
variable (F : Filling D j)
lemma along (s t : S1) : F.i (j (s,t)) = F.a ((0,D.q (s,1)),t) :=
  (F.seam _ s t 1).mpr ⟨rfl,rfl⟩
def longitude (A : Adjunction W L9 1) (ha : A.attach = F.a)
    (r : Path point point) (hr : Path.Homotopic.Quotient.mk r = angularTurn.toPath)
    (e : Edge X) (he : ∀ t, e t = j (point,r t)) :
    Longitude A e where
  f := F.i
  d := D.q (point,1)
  t := point
  along := by
    let ψ := A.attachingCircle (D.q (point,1))
    refine ⟨r.map ψ.continuous,?_,?_⟩
    · ext1 t
      change A.attach ((0,D.q (point,1)),r t) = F.i (e t)
      rw [he,ha,F.along]
    · change Path.Homotopic.Quotient.mk (r.map ψ.continuous) = angularTurn.toPath.map ψ
      rw [← hr, Path.Homotopic.Quotient.mk_map]
lemma diskLoop (A : Adjunction W L9 1) (ha : A.attach = F.a)
    (r : Path point point) :
    ∃ p : Path (A.attachingCircle (D.q (point,1)) point)
               (A.attachingCircle (D.q (point,1)) point),
      p.toContinuousMap = F.i.comp (vert (torus j r) 0) ∧ Path.Homotopic p (Path.refl _) := by
  let d := D.q (point,1)
  let g : C(Disk,L9) := ⟨fun z ↦ A.attach ((0,z),point),by fun_prop⟩
  let u : Path d d := ⟨⟨fun s ↦ D.q (r s,1),by fun_prop⟩,
    by change D.q (r 0,1) = d; rw [r.source],
    by change D.q (r 1,1) = d; rw [r.target]⟩
  have := contractDisk
  refine ⟨u.map g.continuous, ?_, ?_⟩
  · ext1 t
    change A.attach ((0,D.q (r t,1)),point) = F.i (j (r t,r 0))
    rw [ha,r.source,F.along]
  · exact (SimplyConnectedSpace.paths_homotopic u (Path.refl d)).map g
end Filling
end Dual
namespace Dual.Block
open unitInterval
variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W] {j : C(S1 × S1,X)}
lemma side (a b u : I) :
    (rev (a,b)).1 = 1 ∧ (rev (a,b)).2 = hi (σ u) ↔ a = 1 ∧ b = hi u := by
  rw [← Prod.mk.injEq, ← Prod.mk.injEq, Prod.mk.eta, ← rev_side]
  exact rev.injective.eq_iff
def reverse (B : Block j W) : Block (swap j) W where
  p := ⟨fun z ↦ B.p (z.1,σ z.2),by fun_prop⟩
  h := ⟨fun z ↦ B.h (z.2.1,z.1,rev z.2.2),by fun_prop⟩
  inj := by
    intro x y h
    have e : (x.1,σ x.2) = (y.1,σ y.2) := B.inj h
    rw [Prod.mk.injEq] at e
    exact Prod.ext e.1 (symm_bijective.1 e.2)
  cover := by
    intro w
    rcases B.cover w with ⟨⟨x,u⟩,h⟩ | ⟨⟨s,t,z⟩,h⟩
    · left
      refine ⟨(x,σ u),?_⟩
      change B.p (x,σ (σ u)) = w
      rw [symm_symm,h]
    · right
      refine ⟨(t,s,rev z),?_⟩
      change B.h (s,t,rev (rev z)) = w
      rw [rev_rev,h]
  seam := by
    intro x u s t a b
    change B.p (x,σ u) = B.h (t,s,(rev (a,b)).1,(rev (a,b)).2) ↔
      x = j (t,s) ∧ a = 1 ∧ b = hi u
    rw [B.seam,side]
  eq := by
    intro s t a b s' t' a' b'
    change B.h (t,s,(rev (a,b)).1,(rev (a,b)).2) =
      B.h (t',s',(rev (a',b')).1,(rev (a',b')).2) ↔ _
    rw [B.eq,rev_fst,rev_snd]
    have h : ((rev (a,b)).1 = (rev (a',b')).1 ∧ (rev (a,b)).2 = (rev (a',b')).2) ↔
        a = a' ∧ b = b' := by
      rw [← Prod.mk.injEq, Prod.mk.eta, Prod.mk.eta, rev.injective.eq_iff, Prod.mk.injEq]
    rw [← and_assoc, h, and_assoc]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_comm
end Dual.Block
namespace Dual
open CapHomology CapHomology.RealHandle CapHomology.RealHandle.Ordinary
lemma diskSquare : Nonempty (↥Core ≃ₜ Disk) := by
  let e : SphereCuts.R 2 ≃L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.equiv (Fin 2) ℝ).trans (LinearEquiv.finTwoArrow ℝ ℝ).toContinuousLinearEquiv
  let S := e.toHomeomorph ⁻¹' (I ×ˢ I)
  have c : Convex ℝ S :=
    ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)).linear_preimage e.toLinearMap
  have k : IsCompact S := e.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)
  have n : (interior S).Nonempty := by
    unfold S
    rw [← e.toHomeomorph.preimage_interior, interior_prod_eq]
    refine ⟨e.toHomeomorph.symm (1/2,1/2),?_⟩
    rw [Set.mem_preimage, e.toHomeomorph.apply_symm_apply]
    norm_num [unitInterval, interior_Icc]
  obtain ⟨g,_,hg,_⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall c n k.isBounded
  rw [k.isClosed.closure_eq] at hg
  let f : ↥S ≃ₜ ↥Core := (g.image S).trans (Homeomorph.setCongr hg)
  let p : ↥S ≃ₜ ↥(I ×ˢ I) := e.toHomeomorph.subtype (fun _ ↦ Iff.rfl)
  exact ⟨f.symm.trans (p.trans (Homeomorph.Set.prod I I))⟩
def standard : Polar where
  q := ⟨fun z ↦ diskSquare.some (polar z.1 z.2), by unfold polar; fun_prop⟩
  onto := by
    intro x
    obtain ⟨y,rfl⟩ := diskSquare.some.surjective x
    obtain ⟨s,a,rfl⟩ := polar_onto y
    exact ⟨(s,a),rfl⟩
  eq := by
    intro s a s' a'
    exact diskSquare.some.injective.eq_iff.trans (polar_eq s s' a a')
end Dual
namespace Chiral
open CapHomology CapHomology.RealHandle LensTower LensTower.Cyclic
structure TwoEnded where
  W : Type
  [top : TopologicalSpace W]
  A : Bool → Adjunction W L9 1
instance TwoEnded_top_loc59 : type_of% @TwoEnded.top := @TwoEnded.top
namespace TwoEnded
variable (T : TwoEnded)
instance connected : PathConnectedSpace T.W := HandleChart.connected (T.A false)
instance locally : LocallyPathConnectedSpace T.W := HandleChart.locally (T.A false)
def HasCharacter : Prop :=
  ∃ (b : T.W) (χ : FundamentalGroup T.W b →* Deck), Surjective χ
end TwoEnded
end Chiral
namespace Dual
open CapHomology.RealHandle LensTower LensTower.Cyclic Chiral
structure Pair where
  X : Type
  [top : TopologicalSpace X]
  [compact : CompactSpace X]
  j : C(S1 × S1,X)
  F : Filling standard j
  G : Filling standard (swap j)
instance Pair_top_loc60 : type_of% @Pair.top := @Pair.top
instance Pair_compact_loc61 : type_of% @Pair.compact := @Pair.compact
namespace Pair
variable (M : Pair)
abbrev W := Ordinary.Trace M.F.a
instance haus : T2Space M.W := Ordinary.hausdorff M.F.a M.F.emb
def first : Adjunction M.W L9 1 := Ordinary.adjunction M.F.a M.F.emb
def common : Block M.j M.W := Forward.block M.F M.first rfl
def second : Adjunction M.W L9 1 := Backward.adjunction M.G M.common.reverse
def trace : TwoEnded where
  W := M.W
  A := fun t ↦ if t then M.second else M.first
lemma exterior_paths (x : M.X) (u : I) :
    M.second.collar (M.G.i x,u) = M.first.collar (M.F.i x,σ u) := by
  rw [second,Backward.collar_exterior]
  rfl
end Pair
end Dual
namespace Dual
open CapHomology CapHomology.RealHandle LensTower
open unitInterval
lemma rev_edge (a : I) : rev (a,1) = (1, lo a) := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · change max 1 (min a.val (2*1)) = (1 : ℝ)
    exact max_eq_left ((min_le_left _ _).trans a.property.2)
  · change min a.val (max (a.val/2) (3*a.val/2-1)) = a.val/2
    rw [max_eq_left (by linarith [a.property.2] : 3*a.val/2-1 ≤ a.val/2),
      min_eq_right (by linarith [a.property.1] : a.val/2 ≤ a.val)]
variable {X W : Type} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace W]
  [T2Space W] {D : Polar} {j : C(S1 × S1,X)} (F : Filling D j)
  (G : Filling D (swap j)) (A : Adjunction W L9 1) (ha : A.attach = F.a)
lemma opposite_exterior (x : X) :
    (Backward.adjunction G (Forward.block F A ha).reverse).incoming (G.i x) =
    A.collar (F.i x,1) := by
  change (Backward.adjunction G (Forward.block F A ha).reverse).collar (G.i x,0) = _
  rw [Backward.collar_exterior]
  change (Forward.block F A ha).p (x,σ 0) = _
  rw [symm_zero,Forward.block_p]
lemma opposite_torus (s t : S1) (a : I) :
    (Backward.adjunction G (Forward.block F A ha).reverse).incoming
      (G.a ((0,D.q (s,a)),t)) = A.handle (((0,D.q (t,1)),s),a) := by
  change (Backward.adjunction G (Forward.block F A ha).reverse).collar
    (G.a ((0,D.q (s,a)),t),0) = _
  rw [Backward.collar_torus]
  change (Forward.block F A ha).h (t,s,rev (a,hi 0)) = _
  rw [hi,lo_zero,symm_zero,rev_edge,Forward.block_lo]
lemma separate : Disjoint (Set.range A.incoming)
    (Set.range (Backward.adjunction G (Forward.block F A ha).reverse).incoming) := by
  rw [Set.disjoint_left]
  rintro _ ⟨y,rfl⟩ ⟨z,h⟩
  change _ = A.collar (y,0) at h
  rcases G.cover z with ⟨x,rfl⟩ | ⟨v,rfl⟩
  · rw [opposite_exterior] at h
    exact one_ne_zero (congrArg Prod.snd (A.embedded h))
  · obtain ⟨s,t,a,rfl⟩ := Forward.faceOnto D v
    rw [opposite_torus] at h
    exact zero_ne_one (congrArg Prod.snd ((A.seam _ _ _).mp h.symm).1)
end Dual
namespace Chiral
open ChiralBand Set SphereBand LensTower TorusChart LensBranch BandCharts
lemma smoothData (h : (ChiralBand.ConvertibleBySingleSmoothing (ChiralBand.torusKnot 9) (ChiralBand.torusKnot (-9)))) : Nonempty SmoothData := by
  obtain ⟨K,hk,hi,b,hb,hj⟩ := h
  obtain ⟨a,ha,e,hs,hm,h1,h2,ho⟩ := tangle_box hk hb
  obtain ⟨f,hf,_,hfi⟩ := extend_isotopy hi
  obtain ⟨g,hg,_,hgi⟩ := extend_isotopy hj
  refine ⟨⟨K,bandMove K b,b,a,ha,e,hs,hm,h1,h2,ho,f,g,hfi,hgi,
    over_curve _ ?_,over_curve _ ?_,hk⟩⟩
  · rw [← hf,trans_image,symm_im]
    exact chart_image
  · rw [trans_image,trans_image,hg,← reflected 9,symm_im]
    exact chart_image
abbrev reflectSpace := mirror.onePointCongr
abbrev baseProjection := transport (chart exactAdjust)
def Agrees (R : SmoothData) (M : Dual.Pair) : Prop :=
  ∀ x : M.X, transport (R.f.symm.trans (chart exactAdjust)) (M.F.i x) =
    transport ((R.g.trans reflectSpace.symm).trans (chart exactAdjust)) (M.G.i x)
lemma endsSeparate (M : Dual.Pair) :
    Disjoint (range M.first.incoming) (range M.second.incoming) :=
  Dual.separate M.F M.G M.first rfl
end Chiral
namespace Chiral.Calibration
section
open LensTower LensTower.Cyclic QuadraticForm QuadraticMap
abbrev V (n : ℕ) := Fin n → ℚ
end
section
open LensTower LensTower.Cyclic CapHomology.RealHandle
abbrev Caps := V 3 × V 3
lemma cap_rank : finrank ℚ Caps = 6 := by
  simp [Caps,V,finrank_prod]
variable (T : TwoEnded) {b : T.W} (χ : FundamentalGroup T.W b →* Deck)
end
section
open CapHomology
namespace CapCover
variable {D W L : Type} [TopologicalSpace D] [TopologicalSpace W] [TopologicalSpace L]
lemma copies (k n : ℕ) (h : IsZero (homologyOf L n)) :
    IsZero (homologyOf (Fin k × L) n) := by
  rw [IsZero.iff_id_eq_zero,← Components.homol_reassemble k L n]
  apply Finset.sum_eq_zero
  intro i _
  rw [h.eq_of_tgt (homologyMap (Components.take L i) n) 0,zero_comp]
lemma pair_surj {A B Y : Chain} (a : A ⟶ Y) (b : B ⟶ Y)
    (h : Epi (homologyMap (biprod.desc a b) 2)) :
    Surjective ((homologyMap a 2).hom.coprod (homologyMap b 2).hom) := by
  rw [biprod.desc_eq,homologyMap_add,homologyMap_comp,homologyMap_comp] at h
  intro x
  obtain ⟨z,hz⟩ := (ModuleCat.epi_iff_surjective _).mp h x
  exact ⟨((homologyMap (biprod.fst : A ⊞ B ⟶ A) 2).hom z,
    (homologyMap (biprod.snd : A ⊞ B ⟶ B) 2).hom z),hz⟩
lemma gluing_epi {S A B Y : Chain} (i : S ⟶ A) (j : S ⟶ B) [Mono i]
    (q : pushout i j ⟶ Y) (ep : Epi (homologyMap q 2))
    (h : IsZero (S.homology 1)) :
    Epi (homologyMap (biprod.desc (pushout.inl i j ≫ q) (pushout.inr i j ≫ q)) 2) := by
  have hp : Epi (homologyMap (biprod.desc (pushout.inl i j) (pushout.inr i j)) 2) :=
    ((glueExact i j).homology_exact₃ 2 1 rfl).epi_f (h.eq_of_tgt _ _)
  have eq : biprod.desc (pushout.inl i j ≫ q) (pushout.inr i j ≫ q) =
      biprod.desc (pushout.inl i j) (pushout.inr i j) ≫ q := by
    simp only [biprod.desc_eq,add_comp,assoc]
  rw [eq, homologyMap_comp]
  infer_instance
def raw (U V : Set D) : H2 ↥U × H2 ↥V →ₗ[ℚ] H2 D :=
  (homologyMap (singular.map (OpenCover.into U)) 2).hom.coprod
    (homologyMap (singular.map (OpenCover.into V)) 2).hom
lemma raw_onto (U V : Set D) (hU : IsOpen U) (hV : IsOpen V)
    (hc : U ∪ V = Set.univ)
    (h : IsZero (homologyOf ↥(U ∩ V) 1)) :
    Surjective (raw U V) := by
  have ep := gluing_epi (singular.map (OpenCover.left U V))
    (singular.map (OpenCover.right U V)) (OpenCover.comparison U V)
    (OpenCover.epi U V hU hV hc) h
  unfold OpenCover.comparison at ep
  rw [pushout.inl_desc,pushout.inr_desc] at ep
  exact pair_surj _ _ ep
end CapCover
end
end Chiral.Calibration
namespace DoubleCyl
section
open AlgebraicTopology Simplicial
open Chiral CapHomology CapHomology.Cuts CapHomology.Components
variable (A : Type) [TopologicalSpace A]
lemma incl_cut (i j : Fin 2) :
    singular.map (incl A j) ≫ cut A i =
      if j = i then singular.map (incl A j) else 0 := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply SSet.chainComplex_hom_ext (X := S A) (R := Q)
  intro x
  erw [comp_f,← assoc,SSet.ι_chainComplexMap_f,ι_cutF]
  have he : label ((TopCat.toSSet.map (incl A j)).app _ x) = j := rfl
  rw [he]
  by_cases h : j = i
  · rw [ite_eq_left h,ite_eq_left h]
    erw [SSet.ι_chainComplexMap_f]
  · rw [ite_eq_right h,ite_eq_right h]
    erw [zero_f,comp_zero]
    rfl
lemma incl_take (i j : Fin 2) :
    singular.map (incl A j) ≫ Components.take A i =
      if j = i then 𝟙 _ else 0 := by
  rw [Components.take,← assoc,incl_cut]
  by_cases h : j = i
  · rw [ite_eq_left h,ite_eq_left h,← singular.map_comp]
    have he : incl A j ≫ proj 2 A = 𝟙 _ := rfl
    rw [he,singular.map_id]
  · rw [ite_eq_right h,ite_eq_right h,zero_comp]
def addPart (i : Fin 2) : H2 A →ₗ[ℚ] H2 (Fin 2 × A) :=
  (homologyMap (singular.map (incl A i)) 2).hom
def getPart (i : Fin 2) : H2 (Fin 2 × A) →ₗ[ℚ] H2 A :=
  (homologyMap (Components.take A i) 2).hom
lemma get_add (i j : Fin 2) (x : H2 A) :
    getPart A i (addPart A j x) = if j = i then x else 0 := by
  change (homologyMap (singular.map (incl A j)) 2 ≫
    homologyMap (Components.take A i) 2).hom x = _
  rw [← homologyMap_comp, incl_take]
  by_cases h : j = i
  · rw [ite_eq_left h,ite_eq_left h,homologyMap_id]; rfl
  · rw [ite_eq_right h,ite_eq_right h,homologyMap_zero]; rfl
lemma add_get (x : H2 (Fin 2 × A)) :
    addPart A 0 (getPart A 0 x) + addPart A 1 (getPart A 1 x) = x := by
  have h := congr_hom (homol_reassemble 2 A 2) x
  rw [Fin.sum_univ_two] at h
  exact h
def splitTwo : H2 (Fin 2 × A) ≃ₗ[ℚ] (H2 A × H2 A) where
  toFun x := (getPart A 0 x,getPart A 1 x)
  invFun y := addPart A 0 y.1 + addPart A 1 y.2
  left_inv x := add_get A x
  right_inv y := by simp [map_add,get_add]
  map_add' x y := by simp [map_add]
  map_smul' r x := by simp [map_smul]
end
section
open Chiral Chiral.Calibration CapHomology
section
variable {L W A : Type} [TopologicalSpace L] [TopologicalSpace W] [TopologicalSpace A]
  (f : C(Fin 2 × L,W)) (g : C(Fin 2 × L,Fin 2 × A))
def traceI : C(W,D f g) := ⟨left f g,left_cont f g⟩
def capI (i : Fin 2) : C(A,D f g) :=
  ⟨fun a => right f g (i,a),(right_cont f g).comp (continuous_const.prodMk continuous_id)⟩
export Chiral.Relative (pushAt pushAt_comp)
def inclusion {X : Type} [TopologicalSpace X] (S : Set X) : C(↥S,X) :=
  ⟨Subtype.val,continuous_subtypeVal⟩
end
section
variable {L W A : Type} [TopologicalSpace L] [TopologicalSpace W] [TopologicalSpace A]
lemma openBound {X : Type} [TopologicalSpace X] {m n : ℕ} {P Q : Set X}
    (ho : IsOpen P) (hp : IsOpen Q) (hc : P ∪ Q = Set.univ)
    (ht : IsZero (homologyOf ↥(P ∩ Q) 1))
    (hP : AtMost (H2 ↥P) m) (hQ : AtMost (H2 ↥Q) n) : AtMost (H2 X) (m+n) := by
  exact rankOpen _ _ ho hp hc hP hQ (AtMost.ofZero ht)
lemma bound (f : C(L,W)) (g : C(L,A)) {m n : ℕ}
    (ht : IsZero (homologyOf L 1))
    (hW : AtMost (H2 W) m) (hA : AtMost (H2 A) n) :
    AtMost (H2 (D f g)) (m+n) :=
  openBound (openU f g) (openV f g) (union f g)
    (ht.of_iso (homologyIso (overlap f g) 1))
    (hW.transport (homologyIso (eU f g) 2)) (hA.transport (homologyIso (eV f g) 2))
lemma seamH1 : IsZero (homologyOf FreePlug.Seams 1) :=
  CapCover.copies 3 1 Mesh.sphere.h₁
end
end
end DoubleCyl
namespace FreePlug
section
open Metric LensTower
abbrev F := Fin 3 → ℂ
def FrameSet : Set F := {v | ‖v‖ ≤ 2 ∧ ∑ i, ‖v i‖ ^ 2 = 5}
abbrev Frame := ↥FrameSet
lemma frame_iff (v : F) : v ∈ FrameSet ↔ (∀ i, ‖v i‖ ≤ 2) ∧ ∑ i, ‖v i‖ ^ 2 = 5 := by
  simp only [FrameSet,Set.mem_ofPred_eq,pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
instance : CompactSpace Frame := by
  apply isCompact_iff_compactSpace.mp
  change IsCompact ({v : F | ‖v‖ ≤ 2} ∩ {v | ∑ i, ‖v i‖ ^ 2 = 5})
  have h : {v : F | ‖v‖ ≤ 2} = closedBall (0 : F) 2 := by ext; simp
  rw [h]
  exact (isCompact_closedBall _ _).inter_right (isClosed_eq (by fun_prop) continuous_const)
def phase (g : Circle) (x : Frame) : Frame :=
  ⟨fun i => (g : ℂ)*x.val i, (frame_iff _).mpr (by
    simp only [norm_mul,g.norm_coe,one_mul]; exact (frame_iff _).mp x.prop)⟩
instance : MulAction Circle Frame where
  smul := phase
  one_smul x := by
    change phase 1 x = x
    apply Subtype.ext
    funext i
    simp [phase]
  mul_smul g h x := by
    change phase (g*h) x = phase g (phase h x)
    apply Subtype.ext
    funext i
    simp [phase,mul_assoc]
instance : ProperSMul Circle Frame where
  isProperMap_smul_pair := by
    apply Continuous.isProperMap
    change Continuous (fun x : Circle × Frame => (phase x.1 x.2,x.2))
    unfold phase
    apply Continuous.prodMk _ continuous_snd
    apply subtype_mk
    apply continuous_pi
    intro i
    exact (continuous_subtypeVal.comp continuous_fst).mul ((continuous_apply i).comp (continuous_subtypeVal.comp continuous_snd))
abbrev Plane := Quotient (MulAction.orbitRel Circle Frame)
def q : Frame → Plane := Quotient.mk _
lemma quotient : IsQuotientMap q :=
  isQuotientMap_quotient_mk'
lemma qeq (x y : Frame) : q x = q y ↔ ∃ g : Circle, phase g y = x := Quotient.eq
end
section
open LensTower
def diag (h : H) (v : Frame) : Frame :=
  ⟨fun i => root h ^ i.val * v.val i,(frame_iff _).mpr (by
    simp only [norm_mul,norm_pow,root_unit,one_pow,one_mul]
    exact (frame_iff _).mp v.prop)⟩
def planeAction (h : H) : Plane → Plane := Quotient.lift (fun v => q (diag h v)) (by
  intro v w e
  obtain ⟨g,rfl⟩ := (qeq v w).mp (Quotient.sound e)
  apply (qeq _ _).mpr
  refine ⟨g,Subtype.ext ?_⟩
  funext i
  simp [phase,diag,mul_left_comm])
instance : MulAction H Plane where
  smul := planeAction
  one_smul x := by
    obtain ⟨v,rfl⟩ := quotient.surjective x
    apply congrArg q (show diag 1 v = v from ?_)
    apply Subtype.ext
    funext i
    simp [diag,root_one]
  mul_smul a b x := by
    obtain ⟨v,rfl⟩ := quotient.surjective x
    apply congrArg q (show diag (a*b) v = diag a (diag b v) from ?_)
    apply Subtype.ext
    funext i
    simp [diag,root_mul,mul_pow,mul_assoc]
instance : ContinuousConstSMul H Plane where
  continuous_const_smul h := by
    apply quotient.continuous_iff.mpr
    change Continuous (q ∘ diag h)
    refine quotient.continuous.comp (subtype_mk (continuous_pi fun i => ?_) _)
    exact continuous_const.mul ((continuous_apply i).comp continuous_subtypeVal)
lemma support_pair (v : Frame) : ∃ i j, i ≠ j ∧ v.val i ≠ 0 ∧ v.val j ≠ 0 := by
  obtain ⟨b,s⟩ := (frame_iff _).mp v.prop
  rw [Fin.sum_univ_three] at s
  by_contra! bad
  by_cases a : v.val 0 = 0
  · by_cases c : v.val 1 = 0
    · simp [a,c] at s
      nlinarith [b 2,norm_nonneg (v.val 2)]
    have d := bad 1 2 (by decide) c
    simp [a,d] at s
    nlinarith [b 1,norm_nonneg (v.val 1)]
  have c := bad 0 1 (by decide) a
  have d := bad 0 2 (by decide) a
  simp [c,d] at s
  nlinarith [b 0,norm_nonneg (v.val 0)]
lemma power_distinct (a : H) (i j : Fin 3) (ne : i ≠ j)
    (e : root a ^ i.val = root a ^ j.val) : a = 1 := by
  have z : root a ≠ 0 := Units.ne_zero a.val.val
  have sq : root a ^ 2 = 1 → root a = 1 := fun t => by
    have p := root_cube a
    rwa [show (3:ℕ) = 2+1 from rfl,pow_succ,t,one_mul] at p
  apply root_inj
  rw [root_one]
  fin_cases i <;> fin_cases j <;> simp at ne e
  · exact e.symm
  · exact sq e.symm
  · exact e
  · exact (mul_left_cancel₀ z (by rw [mul_one,← pow_two]; exact e.symm))
  · exact sq (by simpa using e)
  · exact (mul_left_cancel₀ z (by rw [mul_one,← pow_two]; exact e))
lemma plane_free (a : H) (x : Plane) (e : a • x = x) : a = 1 := by
  obtain ⟨v,rfl⟩ := quotient.surjective x
  obtain ⟨g,h⟩ := (qeq (diag a v) v).mp e
  obtain ⟨i,j,n,u,w⟩ := support_pair v
  have aux (k : Fin 3) (hk : v.val k ≠ 0) : (g : ℂ) = root a ^ k.val :=
    mul_right_cancel₀ hk (congrFun (congrArg Subtype.val h) k)
  exact power_distinct a i j n ((aux i u).symm.trans (aux j w))
instance : IsCancelSMul H Plane where
  right_cancel' a b x e := by
    have h := plane_free (b⁻¹ * a) x (by rw [mul_smul,e,inv_smul_smul])
    exact (inv_mul_eq_one.mp h).symm
def faceVec (i : Fin 3) (x : S3) : F := fun j => ![2,x.val 0,x.val 1] (j-i)
@[simp] lemma coord0 (x : S3) : faceVec 0 x 0 = 2 := rfl
@[simp] lemma coord1 (x : S3) : faceVec 0 x 1 = x.val 0 := rfl
@[simp] lemma coord2 (x : S3) : faceVec 0 x 2 = x.val 1 := rfl
@[simp] lemma coord3 (x : S3) : faceVec 1 x 0 = x.val 1 := rfl
@[simp] lemma coord4 (x : S3) : faceVec 1 x 1 = 2 := rfl
@[simp] lemma coord5 (x : S3) : faceVec 1 x 2 = x.val 0 := rfl
@[simp] lemma coord6 (x : S3) : faceVec 2 x 0 = x.val 0 := rfl
@[simp] lemma coord7 (x : S3) : faceVec 2 x 1 = x.val 1 := rfl
@[simp] lemma coord8 (x : S3) : faceVec 2 x 2 = 2 := rfl
lemma face_mem (i : Fin 3) (x : S3) : faceVec i x ∈ FrameSet := by
  have b (j : Fin 2) : ‖x.val j‖ ≤ 1 := (PiLp.norm_apply_le x.val j).trans_eq
    (mem_sphere_zero_iff_norm.mp x.prop)
  apply (frame_iff _).mpr
  constructor
  · intro j
    change ‖(![(2:ℂ),x.val 0,x.val 1] (j-i))‖ ≤ 2
    generalize j-i = k
    fin_cases k <;> norm_num <;> linarith [b 0,b 1]
  · have s := (Puncture.sphere_iff _).mp x.prop
    rw [Fin.sum_univ_three]
    fin_cases i <;> simp <;> norm_num <;> linarith
def faceRep (i : Fin 3) (x : S3) : Frame := ⟨faceVec i x,face_mem i x⟩
def face (i : Fin 3) : C(S3,Plane) where
  toFun x := q (faceRep i x)
  continuous_toFun := by
    apply quotient.continuous.comp (f := faceRep i)
    apply subtype_mk
    apply continuous_pi
    intro j
    unfold faceVec
    generalize j-i = k
    fin_cases k <;> simp <;> fun_prop
lemma face_equiv (i : Fin 3) (h : H) (x : S3) :
    h • face i x = face i (twist h x) := by
  apply (qeq (diag h (faceRep i x)) (faceRep i (twist h x))).mpr
  refine ⟨rootCircle h ^ i.val,Subtype.ext ?_⟩
  funext j
  change (↑(rootCircle h ^ i.val) : ℂ) * faceVec i (twist h x) j =
    root h ^ j.val * faceVec i x j
  rw [Circle.coe_pow]
  change root h ^ i.val * _ = _
  have p : root h ^ 4 = root h := by rw [show (4:ℕ) = 3+1 from rfl,pow_succ,root_cube,one_mul]
  fin_cases i <;> fin_cases j <;>
    simp [twist_left,twist_right] <;>
    ring_nf <;> simp [root_cube,p]
end
end FreePlug
namespace GlueCover
section
open Set LensTower
variable {L W L' W' : Type} [TopologicalSpace L] [TopologicalSpace W]
    [TopologicalSpace L'] [TopologicalSpace W']
structure Cartesian (f' : C(L',W')) (f : C(L,W)) (q : C(L',L)) (p : C(W',W)) : Prop where
  comm : ∀ z, f (q z) = p (f' z)
  fiber : ∀ x y, f x = p y → ∃! z, q z = x ∧ f' z = y
namespace Cartesian
variable {f' : C(L',W')} {f : C(L,W)} {q : C(L',L)} {p : C(W',W)}
    (h : Cartesian f' f q p)
def into : L' → Pull f p := fun z => ⟨(q z,f' z),h.comm z⟩
lemma cont_into : Continuous h.into :=
  (q.continuous.prodMk f'.continuous).subtype_mk _
lemma bij_into : Bijective h.into := by
  constructor
  · intro a b e
    have eq := congrArg Subtype.val e
    exact (h.fiber (q b) (f' b) (h.comm b)).unique (Prod.mk.inj eq) ⟨rfl,rfl⟩
  · rintro ⟨⟨x,y⟩,hx⟩
    obtain ⟨z,⟨hz,hw⟩,_⟩ := h.fiber x y hx
    exact ⟨z,Subtype.ext (Prod.ext hz hw)⟩
def equiv [T2Space L] [T2Space W'] (hq : IsProperMap q) : L' ≃ₜ Pull f p :=
  (Equiv.ofBijective h.into h.bij_into).toHomeomorphOfContinuousClosed
    h.cont_into
    (isProperMap_of_comp_of_t2 h.cont_into (Pull.proj_continuous f p) hq).isClosedMap
include h in
lemma covering [T2Space L] [T2Space W'] (hq : IsProperMap q) (hp : IsCoveringMap p) :
    IsCoveringMap q := (Pull.covering f hp).comp_homeomorph (h.equiv hq)
def fiberEquiv (x : L) : (q ⁻¹' {x}) ≃ (p ⁻¹' {f x}) :=
  Equiv.ofBijective (fun z : ↥(q ⁻¹' {x}) =>
    (⟨f' z.val,(h.comm z.val).symm.trans (congrArg f z.prop)⟩ : ↥(p ⁻¹' {f x}))) (by
    constructor
    · intro a b e
      exact Subtype.ext ((h.fiber x (f' b.val)
        ((congrArg f (show q b.val = x from b.prop)).symm.trans (h.comm b.val))).unique
          ⟨a.prop,congrArg Subtype.val e⟩ ⟨b.prop,rfl⟩)
    · intro y
      obtain ⟨z,⟨hz,hw⟩,_⟩ := h.fiber x y.val (show p y.val = f x from y.prop).symm
      exact ⟨⟨z,hz⟩,Subtype.ext hw⟩)
include h in
lemma degree (n : ℕ) (hp : ∀ y, card (p ⁻¹' {y}) = n) (x : L) :
    card (q ⁻¹' {x}) = n :=
  (card_congr (h.fiberEquiv x)).trans (hp _)
end Cartesian
section
variable {q : C(L',L)} {p : C(W',W)} {s : Set L} {s' : Set L'}
    {f : C(↥s,W)} {f' : C(↥s',W')}
def cut (q : C(L',L)) (s : Set L) : C(↥(q ⁻¹' s),↥s) :=
  ⟨s.restrictPreimage q,(q.continuous.comp continuous_subtypeVal).subtype_mk _⟩
def along (e : q ⁻¹' s = s') (f' : C(↥s',W')) : C(↥(q ⁻¹' s),W') :=
  ⟨fun z => f' ⟨z.val,e ▸ z.prop⟩,f'.continuous.comp (continuous_subtypeVal.subtype_mk _)⟩
lemma cartOn (e : q ⁻¹' s = s')
    (comm : ∀ z : ↥s', ∀ hz : q z.val ∈ s, f ⟨q z.val,hz⟩ = p (f' z))
    (fiber : ∀ x (hx : x ∈ s) y, f ⟨x,hx⟩ = p y →
      ∃! z : ↥s', q z.val = x ∧ f' z = y) :
    Cartesian (along e f') f (cut q s) p := by
  subst s'
  constructor
  · exact fun z => comm z z.prop
  · rintro ⟨x,hx⟩ y hy
    obtain ⟨z,⟨ez,fy⟩,hz⟩ := fiber x hx y hy
    refine ⟨z,⟨Subtype.ext ez,fy⟩,?_⟩
    exact fun u hu => hz u ⟨congrArg Subtype.val hu.1,hu.2⟩
lemma coverOn [CompactSpace L'] [T2Space L] [T2Space W'] {a : C(↥(q ⁻¹' s),W')}
    (H : Cartesian a f (cut q s) p) (hs : IsOpen s) (hp : IsCoveringMap p) :
    IsCoveringMapOn q s :=
  IsCoveringMapOn.of_isCoveringMap_restrictPreimage s hs (hs.preimage q.continuous)
    (H.covering (q.continuous.isProperMap.restrictPreimage s) hp)
def cutEquiv (q : C(L',L)) (x : L) (hx : x ∈ s) :
    (q ⁻¹' {x}) ≃ (cut q s ⁻¹' {⟨x,hx⟩}) where
  toFun z := ⟨⟨z.val,show q z.val ∈ s from (show q z.val = x from z.prop).symm ▸ hx⟩,Subtype.ext z.prop⟩
  invFun z := ⟨z.val.val,congrArg Subtype.val
    (show cut q s z.val = ⟨x,hx⟩ from z.prop)⟩
  left_inv _ := rfl
  right_inv _ := rfl
lemma degreeOn {a : C(↥(q ⁻¹' s),W')} (H : Cartesian a f (cut q s) p) (n : ℕ)
    (hp : ∀ y, card (p ⁻¹' {y}) = n) (x : L) (hx : x ∈ s) :
    card (q ⁻¹' {x}) = n :=
  (card_congr (cutEquiv q x hx)).trans (H.degree n hp ⟨x,hx⟩)
end
end
section
open DoubleCyl
section
variable {L W L' W' : Type} [TopologicalSpace L] [TopologicalSpace W]
    [TopologicalSpace L'] [TopologicalSpace W']
variable {A A' : Type} [TopologicalSpace A] [TopologicalSpace A']
    {f' : C(L',W')} {f : C(L,W)} {q : C(L',L)} {p : C(W',W)}
    {g' : C(L',A')} {g : C(L,A)} {r : C(A',A)}
    (h : Cartesian f' f q p) (k : Cartesian g' g q r)
def project : C(D f' g', D f g) :=
  desc f' g' ⟨left f g ∘ p,(left_cont f g).comp p.continuous⟩
    ⟨right f g ∘ r,(right_cont f g).comp r.continuous⟩
    ⟨fun z => mid f g (q z.1,z.2),
      (mid_cont f g).comp ((q.continuous.comp continuous_fst).prodMk continuous_snd)⟩
    (by intro l; simp [h.comm]) (by intro l; simp [k.comm])
@[simp] lemma project_left (w : W') : project h k (left f' g' w) = left f g (p w) := rfl
@[simp] lemma project_right (a : A') : project h k (right f' g' a) = right f g (r a) := rfl
@[simp] lemma project_mid (z : L' × I) :
    project h k (mid f' g' z) = mid f g (q z.1,z.2) := desc_mid _ _ _ _ _ _ _ _
@[simp] lemma project_center (l : L') (t : J) :
    project h k (center f' g' l t) = center f g (q l) t := by
  rw [← mid_center,project_mid]
  exact mid_center f g _ _
lemma over_left (x : D f' g') (w : W) :
    project h k x = left f g w → ∃ u, x = left f' g' u ∧ p u = w := by
  apply DoubleCyl.cases f' g' x
  · exact fun u e => ⟨u,rfl,Sum.inl.inj e⟩
  · intro a; rw [project_right]; simp [left,right]
  · intro l t; rw [project_center]; simp [center,left]
lemma over_right (x : D f' g') (a : A) :
    project h k x = right f g a → ∃ b, x = right f' g' b ∧ r b = a := by
  apply DoubleCyl.cases f' g' x
  · intro w; rw [project_left]; simp [left,right]
  · exact fun b e => ⟨b,rfl,Sum.inl.inj (Sum.inr.inj e)⟩
  · intro l t; rw [project_center]; intro e; cases Sum.inr.inj e
lemma over_center (x : D f' g') (l : L) (t : J) :
    project h k x = center f g l t → ∃ u, x = center f' g' u t ∧ q u = l := by
  apply DoubleCyl.cases f' g' x
  · intro w; rw [project_left]; simp [left,center]
  · intro a; rw [project_right]; intro e; cases Sum.inr.inj e
  · intro u s; rw [project_center]; intro e
    obtain ⟨hu,rfl⟩ := Prod.mk.inj (Sum.inr.inj (Sum.inr.inj e))
    exact ⟨u,rfl,hu⟩
@[simp] lemma level_project (z : D f' g') : level f g (project h k z) = level f' g' z := by
  apply DoubleCyl.cases f' g' z <;> simp
lemma preU : project h k ⁻¹' U f g = U f' g' := by
  ext z; simp [U]
lemma preV : project h k ⁻¹' V f g = V f' g' := by
  ext z; simp [V]
lemma retractU (z : ↥(U f' g')) (hz : project h k z.val ∈ U f g) :
    rU f g ⟨_,hz⟩ = p (rU f' g' z) := by
  rcases z with ⟨z,hu⟩
  revert hu
  apply DoubleCyl.cases f' g' z
  · intro w _ _; rfl
  · exact fun a ha => (right_not_mem f' g' a ha).elim
  · intro l t _ _
    simp only [project_center]
    exact h.comm l
lemma retractV (z : ↥(V f' g')) (hz : project h k z.val ∈ V f g) :
    rV f g ⟨_,hz⟩ = r (rV f' g' z) := by
  rcases z with ⟨z,hv⟩
  revert hv
  apply DoubleCyl.cases f' g' z
  · exact fun w hw => (left_not_mem f' g' w hw).elim
  · intro a _ _; rfl
  · intro l t _ _
    simp only [project_center]
    exact k.comm l
lemma cartU :
    Cartesian (along (preU h k) (rU f' g')) (rU f g) (cut (project h k) (U f g)) p := by
  refine cartOn (preU h k) (retractU h k) ?_
  intro x
  apply DoubleCyl.cases f g x
  · intro w hx y e
    change w = p y at e
    refine ⟨⟨left f' g' y,left_mem _ _ _⟩,⟨?_,rfl⟩,?_⟩
    · exact congrArg (left f g) e.symm
    · rintro ⟨z,hz⟩ ⟨ez,ey⟩
      obtain ⟨u,rfl,_⟩ := over_left h k z w ez
      exact Subtype.ext (congrArg (left f' g') (show u = y from ey))
  · exact fun a ha => (right_not_mem f g a ha).elim
  · intro l t hx y e
    obtain ⟨b,⟨eb,ey⟩,hb⟩ := h.fiber l y e
    refine ⟨⟨center f' g' b t,t.prop.2.ne⟩,⟨?_,ey⟩,?_⟩
    · simp only [project_center,eb]
    · rintro ⟨z,hz⟩ ⟨ez,eu⟩
      obtain ⟨u,rfl,hu⟩ := over_center h k z l t ez
      exact Subtype.ext (congrArg (fun v => center f' g' v t) (hb u ⟨hu,eu⟩))
lemma cartV :
    Cartesian (along (preV h k) (rV f' g')) (rV f g) (cut (project h k) (V f g)) r := by
  refine cartOn (preV h k) (retractV h k) ?_
  intro x
  apply DoubleCyl.cases f g x
  · exact fun w hw => (left_not_mem f g w hw).elim
  · intro a hx y e
    change a = r y at e
    refine ⟨⟨right f' g' y,right_mem _ _ _⟩,⟨?_,rfl⟩,?_⟩
    · exact congrArg (right f g) e.symm
    · rintro ⟨z,hz⟩ ⟨ez,ey⟩
      obtain ⟨u,rfl,_⟩ := over_right h k z a ez
      exact Subtype.ext (congrArg (right f' g') (show u = y from ey))
  · intro l t hx y e
    obtain ⟨b,⟨eb,ey⟩,hb⟩ := k.fiber l y e
    refine ⟨⟨center f' g' b t,t.prop.1.ne'⟩,⟨?_,ey⟩,?_⟩
    · simp only [project_center,eb]
    · rintro ⟨z,hz⟩ ⟨ez,eu⟩
      obtain ⟨u,rfl,hu⟩ := over_center h k z l t ez
      exact Subtype.ext (congrArg (fun v => center f' g' v t) (hb u ⟨hu,eu⟩))
lemma cover [CompactSpace L'] [CompactSpace W'] [CompactSpace A'] [T2Space W']
    [T2Space A'] [T2Space L] [T2Space W] [T2Space A]
    (hp : IsCoveringMap p) (hr : IsCoveringMap r) : IsCoveringMap (project h k) := by
  intro x
  have hx : x ∈ U f g ∪ V f g := by rw [DoubleCyl.union]; exact Set.mem_univ _
  rcases hx with hx|hx
  · exact coverOn (cartU h k) (openU f g) hp x hx
  · exact coverOn (cartV h k) (openV f g) hr x hx
lemma degree_general (n : ℕ) (dp : ∀ y, card (p ⁻¹' {y}) = n)
    (dr : ∀ y, card (r ⁻¹' {y}) = n) (x : D f g) :
    card (project h k ⁻¹' {x}) = n := by
  have hx : x ∈ U f g ∪ V f g := by rw [DoubleCyl.union]; exact Set.mem_univ _
  rcases hx with hx|hx
  · exact degreeOn (cartU h k) n dp x hx
  · exact degreeOn (cartV h k) n dr x hx
lemma degree (dp : ∀ y, card (p ⁻¹' {y}) = 3)
    (dr : ∀ y, card (r ⁻¹' {y}) = 3) (x : D f g) :
    card (project h k ⁻¹' {x}) = 3 := degree_general h k 3 dp dr x
end
section
variable {L W A : Type} [TopologicalSpace L] [TopologicalSpace W] [TopologicalSpace A]
    (G : Type) [Group G] [MulAction G L] [MulAction G W] [MulAction G A]
    (f : C(L,W)) (g : C(L,A))
def act (i : G) : D f g → D f g := Sum.elim (fun w => left f g (i • w))
  (Sum.elim (fun a => right f g (i • a)) (fun z : L × J => center f g (i • z.1) z.2))
scoped instance action : MulAction G (D f g) where
  smul := act G f g
  one_smul x := by
    apply DoubleCyl.cases f g x
    · exact fun w => congrArg (left f g) (one_smul G w)
    · exact fun a => congrArg (right f g) (one_smul G a)
    · exact fun l t => congrArg (fun b => center f g b t) (one_smul G l)
  mul_smul i j x := by
    apply DoubleCyl.cases f g x
    · exact fun w => congrArg (left f g) (mul_smul i j w)
    · exact fun a => congrArg (right f g) (mul_smul i j a)
    · exact fun l t => congrArg (fun b => center f g b t) (mul_smul i j l)
variable {G}
@[simp] lemma smul_left (i : G) (w : W) :
    i • left f g w = left f g (i • w) := rfl
@[simp] lemma smul_right (i : G) (a : A) :
    i • right f g a = right f g (i • a) := rfl
@[simp] lemma smul_center (i : G) (l : L) (t : J) :
    i • center f g l t = center f g (i • l) t := rfl
scoped instance free [IsCancelSMul G W] [IsCancelSMul G A] [IsCancelSMul G L] :
    IsCancelSMul G (D f g) where
  right_cancel' i j x := by
    apply DoubleCyl.cases f g x
    · intro w e
      exact right_cancel i j w (Sum.inl.inj e)
    · intro a e
      exact right_cancel i j a (Sum.inl.inj (Sum.inr.inj e))
    · intro l t e
      exact right_cancel i j l (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj e))).1
variable {f g} (hf : ∀ i : G, ∀ x, f (i • x) = i • f x)
    (hg : ∀ i : G, ∀ x, g (i • x) = i • g x)
include hf hg in
lemma smul_mid (i : G) (z : L × I) :
    i • mid f g z = mid f g (i • z.1,z.2) := by
  rcases z with ⟨l,t⟩
  by_cases h : t = 0
  · subst t; simp [hf]
  by_cases k : t = 1
  · subst t; simp [hg]
  simp [mid,h,k]
variable [ContinuousConstSMul G W] [ContinuousConstSMul G A] [ContinuousConstSMul G L]
include hf hg in
lemma contAction : ContinuousConstSMul G (D f g) where
  continuous_const_smul i := by
    rw [DoubleCyl.continuous_iff]
    exact ⟨(left_cont f g).comp (continuous_const_smul i),
      (right_cont f g).comp (continuous_const_smul i),
      ((mid_cont f g).comp ((continuous_fst.const_smul i).prodMk continuous_snd)).congr
        (fun z => (smul_mid hf hg i z).symm)⟩
variable (G f g)
def quotProj : C(D f g,Quotient (MulAction.orbitRel G (D f g))) :=
  ⟨Quotient.mk _,continuous_quot_mk⟩
omit [ContinuousConstSMul G W] [ContinuousConstSMul G A] [ContinuousConstSMul G L] in
lemma quot_eq (x y : D f g) :
    quotProj G f g x = quotProj G f g y ↔ ∃ i : G, i • x = y :=
  eq_comm.trans Quotient.eq
omit [ContinuousConstSMul G W] [ContinuousConstSMul G A] [ContinuousConstSMul G L] in
lemma quot_smul (i : G) (x : D f g) : quotProj G f g (i • x) = quotProj G f g x :=
  (quot_eq G f g x (i • x)).mpr ⟨i,rfl⟩ |>.symm
variable {G f g} [Finite G] [CompactSpace L] [CompactSpace W] [CompactSpace A]
    [T2Space L] [T2Space W] [T2Space A]
    [IsCancelSMul G L] [IsCancelSMul G W] [IsCancelSMul G A]
include hf hg in
lemma quotCover : IsQuotientCoveringMap (quotProj G f g) G := by
  let _ := contAction hf hg
  exact isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
include hf hg in
lemma quotDegree (hc : card G = 3) (x : Quotient (MulAction.orbitRel G (D f g))) :
    card (quotProj G f g ⁻¹' {x}) = 3 := by
  have H := quotCover hf hg
  obtain ⟨z,hz⟩ := H.toIsQuotientMap.surjective x
  exact (card_congr (H.fiberEquivGroup (x := x) ⟨z,hz⟩)).trans hc
end
end
end GlueCover
namespace FreePlug
section
open LensTower GlueCover DoubleCyl
lemma face_map (h : H) (x : Seams) : seams face (h • x) = h • seams face x :=
  (face_equiv x.1 h x.2).symm
lemma inner_map (h : H) (x : Seams) : seams inner (h • x) = h • seams inner x :=
  (inner_equiv x.1 h x.2).symm
abbrev Upper := D (seams inner) (seams face)
instance upperAction : ContinuousConstSMul H Upper := contAction inner_map face_map
abbrev Lower := Quotient (MulAction.orbitRel H Upper)
abbrev π : C(Upper,Lower) := quotProj H (seams inner) (seams face)
lemma covering : IsCoveringMap π := (quotCover inner_map face_map).isCoveringMap
lemma degree (x : Lower) : card (π ⁻¹' {x}) = 3 :=
  quotDegree inner_map face_map cardH x
def rim : C(L3,Upper) :=
  ⟨fun x => left _ _ (outer x),(left_cont _ _).comp outer.continuous⟩
lemma rim_inj : Injective rim :=
  fun _ _ e => outer_inj (Sum.inl.inj e)
lemma orbit (g : G) (x : L3) : π (rim (rotate g x)) = π (rim x) := by
  obtain ⟨h,e⟩ := cube_lift ((g.val : ℂ)^3) (by
    rw [← pow_mul]
    exact (mem_rootsOfUnity' _ _).mp g.prop)
  rw [← quot_smul H (seams inner) (seams face) h (rim x)]
  apply congrArg π
  change left _ _ (outer (rotate g x)) = h • left _ _ (outer x)
  rw [smul_left,outer_equiv g h e]
end
section
open Chiral CapHomology GlueCover DoubleCyl
lemma upperBound (hP : AtMost (H2 Plane) 1) (hS : AtMost (H2 Shell) 2) :
    AtMost (H2 Upper) 3 :=
  DoubleCyl.bound (seams inner) (seams face) seamH1 hS hP
lemma transfer_epi {E X G : Type} [TopologicalSpace E] [TopologicalSpace X] [Group G]
    [MulAction G E] [Finite G] {p : E → X} (hp : IsQuotientCoveringMap p G) (n : ℕ) :
    Epi (homologyMap (singular.map (CapHomology.quotientMap hp)) n) := by
  let := Fintype.ofFinite G
  let d := quotDeck hp
  have hc : d.transfer ≫ singular.map (CapHomology.quotientMap hp) = 𝟙 _ :=
    d.transfer_projection
  apply epi_of_epi_fac (f := homologyMap d.transfer n) (h := 𝟙 _)
  erw [← homologyMap_comp,hc,homologyMap_id]
lemma surjective : Surjective (pushAt 2 π) :=
  (ModuleCat.epi_iff_surjective _).mp (transfer_epi (quotCover inner_map face_map) 2)
lemma lowerBound (h : AtMost (H2 Upper) 3) : AtMost (H2 Lower) 3 := by
  have := h.finite
  exact ⟨Module.Finite.of_surjective _ surjective,
    (LinearMap.finrank_le_finrank_of_surjective surjective).trans h.rank⟩
end
end FreePlug
namespace CapHomology.Deck
open AlgebraicTopology
variable {E X : SSet.{0}} {p : E ⟶ X} {G : Type} [Group G] [Fintype G]
    (d : Deck p G)
lemma projection_transfer_eq :
    SSet.chainComplexMap p Q ≫ d.transfer =
      (Fintype.card G : ℚ)⁻¹ • ∑ g : G, SSet.chainComplexMap (d.deck g) Q := by
  apply HomologicalComplex.Hom.ext
  funext n
  change (SSet.chainComplexMap p Q).f n ≫ d.transferF n =
    (HomologicalComplex.eval V (.down ℕ) n).map
      ((Fintype.card G : ℚ)⁻¹ • ∑ g : G, SSet.chainComplexMap (d.deck g) Q)
  rw [d.projection_transferF,Functor.map_smul,Functor.map_sum]
  rfl
def transferIso (n : ℕ)
    (h : ∀ g : G, homologyMap (SSet.chainComplexMap (d.deck g) Q) n = 𝟙 _) :
    (E.chainComplex Q).homology n ≅ (X.chainComplex Q).homology n where
  hom := homologyMap (SSet.chainComplexMap p Q) n
  inv := homologyMap d.transfer n
  inv_hom_id := by rw [← homologyMap_comp,d.transfer_projection,homologyMap_id]
  hom_inv_id := by
    rw [← homologyMap_comp,d.projection_transfer_eq]
    change (homologyFunctor V (.down ℕ) n).map _ = _
    rw [Functor.map_smul,Functor.map_sum]
    change (Fintype.card G : ℚ)⁻¹ •
      ∑ g : G, homologyMap (SSet.chainComplexMap (d.deck g) Q) n = _
    simp only [h,Finset.sum_const,Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℚ,inv_smul_smul₀]
    exact_mod_cast (Fintype.card_ne_zero (α := G))
end CapHomology.Deck
namespace FreePlug
open Metric LensTower
def spinPair (g : Circle) (x : S3) : S3 :=
  ⟨!₂[(g : ℂ)*x.val 0,conj (g : ℂ)*x.val 1],(Puncture.sphere_iff _).mpr (by
    change ‖(g : ℂ)*x.val 0‖ ^ 2 + ‖conj (g : ℂ)*x.val 1‖ ^ 2 = 1
    simp only [norm_mul, Complex.norm_conj,g.norm_coe,one_mul]
    exact (Puncture.sphere_iff _).mp x.prop)⟩
lemma spinPair_cont : Continuous (fun p : Circle × S3 => spinPair p.1 p.2) := by
  apply subtype_mk
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun p : Circle × S3 => (p.1 : ℂ)*p.2.val 0)
    fun_prop
  · change Continuous (fun p : Circle × S3 => conj (p.1 : ℂ)*p.2.val 1)
    fun_prop
lemma spinPair_root (h : H) (x : S3) : spinPair (rootCircle h) x = twist h x := by
  refine s3_eq rfl ?_
  change conj (root h) * x.val 1 = root h ^ 2 * x.val 1
  rw [root_conj]
lemma rhs_spin (g : Circle) (x : S3) (t : I) : rhs (spinPair g x) t = rhs x t := by
  have e : (spinPair g x).val 0 * (spinPair g x).val 1 = x.val 0 * x.val 1 := by
    change (g : ℂ)*x.val 0 * (conj (g : ℂ)*x.val 1) = _
    rw [mul_mul_mul_comm,mul_conj,normSq_eq_norm_sq,g.norm_coe,one_pow,
      ofReal_one,one_mul]
  rw [rhs,rhs,e]
def spin (g : Circle) (p : Shell) : Shell :=
  ⟨(spinPair g p.val.1,p.val.2),p.prop.trans (rhs_spin _ _ _).symm⟩
lemma spin_cont : Continuous (fun p : Circle × Shell => spin p.1 p.2) :=
  subtype_mk ((spinPair_cont.comp
    (continuous_fst.prodMk continuous_snd.subtypeVal.fst)).prodMk continuous_snd.subtypeVal.snd) _
lemma spin_root (h : H) (p : Shell) : spin (rootCircle h) p = h • p :=
  Subtype.ext (Prod.ext (spinPair_root _ _) rfl)
def deckMap (h : H) : C(Shell,Shell) := ⟨(h • ·),continuous_const_smul _⟩
lemma spin_htpy (h : H) : (deckMap h).Homotopic (idMap Shell) := by
  let γ := somePath (rootCircle h) (rootCircle 1)
  refine ⟨{ toFun := fun x => spin (γ x.1) x.2
            continuous_toFun := spin_cont.comp ((γ.continuous.comp continuous_fst).prodMk continuous_snd)
            map_zero_left := ?_
            map_one_left := ?_}⟩
  · intro x
    rw [γ.source,spin_root]
    rfl
  · intro x
    rw [γ.target,spin_root,one_smul]
    rfl
open CapHomology
lemma deckMap_homol (h : H) (n : ℕ) :
    homologyMap (singular.map (ofHom (deckMap h))) n = 𝟙 _ := by
  obtain ⟨γ⟩ := spin_htpy h
  have HH : TopCat.Homotopy (ofHom (deckMap h)) (𝟙 (TopCat.of Shell)) := γ
  exact (TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor HH CapHomology.Q n).trans
    (by change homologyMap (singular.map (𝟙 (TopCat.of Shell))) n = _
        rw [singular.map_id, homologyMap_id])
end FreePlug
namespace PlanePatch
section
open FreePlug Metric LensTower
abbrev Pair := ℂ × ℂ
def Bag (b : Bool) := {w : Pair | 1 ≤ ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 ∧ ‖w.1‖ ≤ 2 ∧
  2 * ‖w.1‖ ^ 2 + 3 * ‖w.2‖ ^ 2 < 10 ∧ (b = true → 5 < ‖w.1‖ ^ 2 + 3 * ‖w.2‖ ^ 2)}
def lead (i : Bool) : Fin 3 := if i then 2 else 1
lemma length (v : Frame) (i : Bool) :
    ‖v.val 0‖ ^ 2 + ‖v.val (lead i)‖ ^ 2 + ‖v.val (lead (!i))‖ ^ 2 = 5 := by
  have h := ((frame_iff _).mp v.prop).2
  rw [Fin.sum_univ_three] at h
  cases i <;> simp [lead] <;> linarith
def mag (j : Fin 3) : Plane → ℝ :=
  Quotient.lift (fun z : Frame => ‖z.val j‖) (by
    intro x y e
    obtain ⟨a,rfl⟩ := (qeq x y).mp (Quotient.sound e)
    simp [phase,a.norm_coe])
lemma mag_cont (j : Fin 3) : Continuous (mag j) :=
  FreePlug.quotient.continuous_iff.mpr
    (((continuous_apply j).comp continuous_subtypeVal).norm)
def entry (j k : Fin 3) : Plane → ℂ :=
  Quotient.lift (fun z : Frame => conj (z.val j) * z.val k) (by
    intro x y e
    obtain ⟨a,rfl⟩ := (qeq x y).mp (Quotient.sound e)
    change conj ((a : ℂ) * y.val j) * (a * y.val k) = _
    rw [map_mul,mul_mul_mul_comm,mul_comm _ (a : ℂ),mul_conj,normSq_eq_norm_sq,a.norm_coe]
    simp)
lemma entry_cont (j k : Fin 3) : Continuous (entry j k) :=
  FreePlug.quotient.continuous_iff.mpr
    ((((continuous_apply j).comp continuous_subtypeVal).star).mul
      ((continuous_apply k).comp continuous_subtypeVal))
def patch (i : Bool) := {z : Plane | mag (lead (!i)) z ^ 2 < 2 * mag (lead i) z ^ 2}
lemma patch_open (i : Bool) : IsOpen (patch i) :=
  isOpen_lt ((mag_cont _).pow 2) (continuous_const.mul ((mag_cont _).pow 2))
lemma mag_sq (i : Bool) (v : Frame) :
    q v ∈ patch i ↔ ‖v.val (lead (!i))‖ ^ 2 < 2 * ‖v.val (lead i)‖ ^ 2 := Iff.rfl
lemma patch_cover : patch false ∪ patch true = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨v,rfl⟩ := FreePlug.quotient.surjective x
  rw [Set.mem_union,mag_sq,mag_sq]
  have s := length v false
  have h := ((frame_iff _).mp v.prop).1 0
  norm_num [lead] at s ⊢
  by_contra! t
  nlinarith [norm_nonneg (v.val 0)]
def region (i b : Bool) := {x : Plane | x ∈ patch i ∧ (b = true → x ∈ patch (!i))}
def lift (i : Bool) (w : Pair) : F :=
  fun j => if j = 0 then w.1 else if j = lead i then
    ↑(sqrt (5 - ‖w.1‖ ^ 2 - ‖w.2‖ ^ 2)) else w.2
@[simp] lemma lift_zero (i : Bool) (w : Pair) : lift i w 0 = w.1 := by simp [lift]
@[simp] lemma lift_lead (i : Bool) (w : Pair) :
    lift i w (lead i) = ↑(sqrt (5 - ‖w.1‖ ^ 2 - ‖w.2‖ ^ 2)) := by
  cases i <;> simp [lift,lead]
@[simp] lemma lift_rest (i : Bool) (w : Pair) : lift i w (lead (!i)) = w.2 := by
  cases i <;> simp [lift,lead]
lemma lift_cont (i : Bool) : Continuous (lift i) := by
  apply continuous_pi
  intro j
  unfold lift
  split_ifs <;> fun_prop
section
variable (i b : Bool)
lemma pos (w : ↥(Bag b)) : 0 < 5 - ‖w.val.1‖ ^ 2 - ‖w.val.2‖ ^ 2 := by
  linarith [w.prop.2.2.1,sq_nonneg ‖w.val.2‖]
lemma lead_norm (w : ↥(Bag b)) :
    ‖lift i w.val (lead i)‖ ^ 2 = 5 - ‖w.val.1‖ ^ 2 - ‖w.val.2‖ ^ 2 := by
  rw [lift_lead,norm_real,norm_of_nonneg (sqrt_nonneg _),sq_sqrt (pos b w).le]
lemma lift_mem (w : ↥(Bag b)) : lift i w.val ∈ FrameSet := by
  have d := lead_norm i b w
  have a : ‖lift i w.val (lead i)‖ ≤ 2 := by nlinarith [w.prop.1]
  have c : ‖lift i w.val (lead (!i))‖ ≤ 2 := by
    rw [lift_rest]
    nlinarith [w.prop.2.2.1,sq_nonneg ‖w.val.1‖]
  have e : ‖lift i w.val 0‖ ≤ 2 := by rw [lift_zero]; exact w.prop.2.1
  have s : ‖lift i w.val 0‖ ^ 2 + ‖lift i w.val (lead i)‖ ^ 2 +
      ‖lift i w.val (lead (!i))‖ ^ 2 = 5 := by rw [d,lift_zero,lift_rest]; ring
  apply (frame_iff _).mpr
  rw [Fin.sum_univ_three]
  constructor
  · intro j
    cases i <;> fin_cases j <;> first | exact a | exact e | exact c
  · cases i
    · exact s
    · exact (add_right_comm _ _ _).trans s
def point (w : ↥(Bag b)) : Frame := ⟨lift i w.val,lift_mem i b w⟩
lemma point_mem (w : ↥(Bag b)) : q (point i b w) ∈ region i b := by
    constructor
    · rw [mag_sq]; change ‖lift i w.val (lead (!i))‖^2 < 2 * ‖lift i w.val (lead i)‖^2
      rw [lift_rest,lead_norm]; linarith [w.prop.2.2.1]
    · intro h; rw [mag_sq,Bool.not_not]
      change ‖lift i w.val (lead i)‖^2 < 2 * ‖lift i w.val (lead (!i))‖^2
      rw [lift_rest,lead_norm]; linarith [w.prop.2.2.2 h]
def forward : C(↥(Bag b),↥(region i b)) :=
  ⟨fun w => ⟨q (point i b w),point_mem i b w⟩,
    (FreePlug.quotient.continuous.comp
      (((lift_cont i).comp continuous_subtypeVal).subtype_mk _)).subtype_mk _⟩
lemma positive (x : ↥(region i b)) : 0 < mag (lead i) x.val := by
  obtain ⟨v,hv⟩ := FreePlug.quotient.surjective x.val
  have s := x.prop.1
  rw [← hv,mag_sq] at s
  rw [← hv]
  change 0 < ‖v.val (lead i)‖
  by_contra! h
  nlinarith [sq_nonneg ‖v.val (lead (!i))‖,norm_nonneg (v.val (lead i))]
def readOff (x : ↥(region i b)) : Pair :=
  (entry (lead i) 0 x.val / mag (lead i) x.val,
    entry (lead i) (lead (!i)) x.val / mag (lead i) x.val)
lemma read_cont : Continuous (readOff i b) := by
  have h (x : ↥(region i b)) : (mag (lead i) x.val : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (positive i b x).ne'
  have c := continuous_ofReal.comp ((mag_cont (lead i)).comp
    (continuous_subtypeVal (p := fun z => z ∈ region i b)))
  exact (((entry_cont _ _).comp continuous_subtypeVal).div c h).prodMk
    (((entry_cont _ _).comp continuous_subtypeVal).div c h)
lemma read_forward (w : ↥(Bag b)) : readOff i b (forward i b w) = w.val := by
  let u := lift i w.val
  change (conj (u (lead i)) * u 0 / ↑‖u (lead i)‖,
    conj (u (lead i)) * u (lead (!i)) / ↑‖u (lead i)‖) = _
  have h := ofReal_ne_zero.mpr (sqrt_pos.mpr (pos b w)).ne'
  simp only [u,lift_zero,lift_rest,lift_lead,conj_ofReal,norm_real,
    norm_of_nonneg (sqrt_nonneg _),mul_div_cancel_left₀ _ h]
lemma normalRep (x : ↥(region i b)) :
    ∃ v : Frame, q v = x.val ∧ v.val (lead i) = ↑‖v.val (lead i)‖ := by
  obtain ⟨u,hu⟩ := FreePlug.quotient.surjective x.val
  have hp := positive i b x
  rw [← hu] at hp
  let z := u.val (lead i)
  change 0 < ‖z‖ at hp
  have nz : ‖conj z / (‖z‖ : ℂ)‖ = 1 := by
    rw [norm_div,RCLike.norm_conj,norm_real,norm_of_nonneg hp.le,div_self hp.ne']
  let a : Circle := ⟨conj z / (‖z‖ : ℂ),mem_sphere_zero_iff_norm.mpr nz⟩
  refine ⟨phase a u,((qeq _ _).mpr ⟨a,rfl⟩).trans hu,?_⟩
  change (a : ℂ) * z = ↑‖(a : ℂ) * z‖
  rw [norm_mul,a.norm_coe,one_mul]
  change conj z / ↑‖z‖ * z = _
  rw [div_mul_eq_mul_div,mul_comm,mul_conj,normSq_eq_norm_sq,
    ofReal_pow,pow_two,mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr hp.ne')]
lemma onto (x : ↥(region i b)) : ∃ w, forward i b w = x := by
  obtain ⟨v,hv,h⟩ := normalRep i b x
  have h1 := x.prop.1
  rw [← hv,mag_sq] at h1
  have hs := length v i
  have hb := ((frame_iff _).mp v.prop).1 (lead i)
  let w : ↥(Bag b) := ⟨(v.val 0,v.val (lead (!i))),by
    refine ⟨?_,((frame_iff _).mp v.prop).1 0,?_,?_⟩
    · dsimp; nlinarith [norm_nonneg (v.val (lead i))]
    · dsimp; linarith
    · intro he
      have h2 := x.prop.2 he
      rw [← hv,mag_sq,Bool.not_not] at h2
      dsimp; linarith⟩
  have e : lift i w.val (lead i) = v.val (lead i) := by
    rw [lift_lead]
    have he : 5 - ‖w.val.1‖ ^ 2 - ‖w.val.2‖ ^ 2 = ‖v.val (lead i)‖ ^ 2 := by
      dsimp [w]; linarith
    rw [he,sqrt_sq (norm_nonneg _)]
    exact h.symm
  have he : point i b w = v := by
    apply Subtype.ext
    have a : lift i w.val 0 = v.val 0 := lift_zero _ _
    have c : lift i w.val (lead (!i)) = v.val (lead (!i)) := lift_rest _ _
    funext j
    change lift i w.val j = _
    have hj : j = 0 ∨ j = lead i ∨ j = lead (!i) := by cases i <;> fin_cases j <;> decide
    rcases hj with rfl | rfl | rfl
    · exact a
    · exact e
    · exact c
  exact ⟨w,Subtype.ext ((congrArg q he).trans hv)⟩
lemma read_mem (x : ↥(region i b)) : readOff i b x ∈ Bag b := by
  obtain ⟨w,rfl⟩ := onto i b x
  rw [read_forward]
  exact w.prop
def chart : ↥(Bag b) ≃ₜ ↥(region i b) where
  toFun := forward i b
  invFun x := ⟨readOff i b x,read_mem i b x⟩
  left_inv w := Subtype.ext (read_forward i b w)
  right_inv x := by
    obtain ⟨w,rfl⟩ := onto i b x
    exact congrArg (forward i b) (Subtype.ext (read_forward i b w))
  continuous_toFun := (forward i b).continuous
  continuous_invFun := (read_cont i b).subtype_mk _
end
abbrev Shell := ↥(Bag false)
def rho (w : Shell) := sqrt (‖w.val.1‖ ^ 2 + ‖w.val.2‖ ^ 2)
lemma rho_sq (w : Shell) :
    rho w ^ 2 = ‖w.val.1‖ ^ 2 + ‖w.val.2‖ ^ 2 :=
  sq_sqrt (zero_le_one.trans w.prop.1)
lemma rho_ge (w : Shell) : 1 ≤ rho w := by
  simpa [rho] using Real.sqrt_le_sqrt w.prop.1
lemma rho_pos (w : Shell) : 0 < rho w := lt_of_lt_of_le zero_lt_one (rho_ge w)
lemma rho_cont : Continuous rho := by unfold rho; fun_prop
def scale (w : Pair) (a : ℝ) : Pair := (a • w.1,a • w.2)
lemma norm_scale (w : Pair) (a : ℝ) :
    ‖(scale w a).1‖ ^ 2 + ‖(scale w a).2‖ ^ 2 =
      a ^ 2 * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) := by
  simp [scale,mul_pow,mul_add]
lemma unit_scale (w : Shell) :
    ‖(scale w.val (rho w)⁻¹).1‖ ^ 2 + ‖(scale w.val (rho w)⁻¹).2‖ ^ 2 = 1 := by
  rw [norm_scale,← rho_sq,← mul_pow,inv_mul_cancel₀ (rho_pos w).ne',one_pow]
def toSphere : C(Shell,S3) where
  toFun w := ⟨!₂[(scale w.val (rho w)⁻¹).1,(scale w.val (rho w)⁻¹).2],
    (Puncture.sphere_iff _).mpr (unit_scale w)⟩
  continuous_toFun := by
    apply subtype_mk
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
    apply continuous_pi
    intro i
    have c := rho_cont.inv₀ (fun w => (rho_pos w).ne')
    fin_cases i
    · exact c.smul (continuous_fst.comp continuous_subtypeVal)
    · exact c.smul (continuous_snd.comp continuous_subtypeVal)
lemma sphere_mem (x : S3) : (x.val 0,x.val 1) ∈ Bag false := by
  have h := (Puncture.sphere_iff x.val).mp x.prop
  change 1 ≤ ‖x.val 0‖ ^ 2 + ‖x.val 1‖ ^ 2 ∧ ‖x.val 0‖ ≤ 2 ∧
    2 * ‖x.val 0‖ ^ 2 + 3 * ‖x.val 1‖ ^ 2 < 10 ∧ _
  exact ⟨h.ge,by nlinarith [sq_nonneg ‖x.val 1‖],by nlinarith [sq_nonneg ‖x.val 0‖],
    fun f => nomatch f⟩
def fromSphere : C(S3,Shell) where
  toFun x := ⟨(x.val 0,x.val 1),sphere_mem x⟩
lemma right_id (x : S3) : toSphere (fromSphere x) = x := by
  have h : rho (fromSphere x) = 1 := by
    change sqrt (‖x.val 0‖ ^ 2 + ‖x.val 1‖ ^ 2) = 1
    rw [(Puncture.sphere_iff x.val).mp x.prop,Real.sqrt_one]
  apply Subtype.ext
  apply PiLp.ext
  intro i
  fin_cases i
  · change (rho (fromSphere x))⁻¹ • x.val 0 = _
    rw [h,inv_one,one_smul]; rfl
  · change (rho (fromSphere x))⁻¹ • x.val 1 = _
    rw [h,inv_one,one_smul]; rfl
def a (t : I) (w : Shell) : ℝ := t.val + (1 - t.val) / rho w
lemma bounds (t : I) (w : Shell) : 0 ≤ a t w ∧ a t w ≤ 1 ∧ 1 ≤ a t w * rho w := by
  have h := rho_pos w
  have ht := t.prop
  unfold a
  have lt := sub_nonneg.mpr ht.2
  refine ⟨add_nonneg ht.1 (div_nonneg lt h.le),?_,?_⟩
  · linarith [div_le_self lt (rho_ge w)]
  · rw [add_mul,div_mul_cancel₀ _ h.ne']
    nlinarith [rho_ge w,ht.1]
lemma scale_mem (t : I) (w : Shell) : scale w.val (a t w) ∈ Bag false := by
  obtain ⟨ha,hb,hc⟩ := bounds t w
  have l : ‖(scale w.val (a t w)).1‖ ≤ ‖w.val.1‖ := by
    rw [scale, norm_smul, norm_of_nonneg ha]
    exact mul_le_of_le_one_left (norm_nonneg _) hb
  have r : ‖(scale w.val (a t w)).2‖ ≤ ‖w.val.2‖ := by
    rw [scale, norm_smul, norm_of_nonneg ha]
    exact mul_le_of_le_one_left (norm_nonneg _) hb
  refine ⟨?_,l.trans w.prop.2.1,?_,fun e => nomatch e⟩
  · rw [norm_scale,← rho_sq,← mul_pow]
    nlinarith
  · linarith [w.prop.2.2.1,pow_le_pow_left₀ (norm_nonneg _) l 2,
      pow_le_pow_left₀ (norm_nonneg _) r 2]
def shellEquiv : Shell ≃ₕ S3 where
  toFun := toSphere
  invFun := fromSphere
  left_inv := ⟨{
    toFun := fun p => ⟨scale p.2.val (a p.1 p.2),scale_mem p.1 p.2⟩
    continuous_toFun := by
      have c : Continuous (fun p : I × Shell => a p.1 p.2) :=
        (continuous_subtypeVal.comp continuous_fst).add
          ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).div
            (rho_cont.comp continuous_snd) (fun p => (rho_pos p.2).ne'))
      apply subtype_mk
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
    rw [show toSphere.comp fromSphere = idMap S3 from map_ext right_id]
abbrev Strip := ↥(Bag true)
lemma snd_pos (x : Strip) : 0 < ‖x.val.2‖ := by
  by_contra! h
  nlinarith [x.prop.2.2.2 rfl,x.prop.2.2.1,norm_nonneg (x.val.2)]
def arg : C(Strip,Circle) where
  toFun x := ⟨x.val.2 / (‖x.val.2‖ : ℂ),mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div,norm_real,norm_of_nonneg (norm_nonneg _),div_self (snd_pos x).ne'])⟩
  continuous_toFun := by
    have c : Continuous (fun x : Strip => x.val.2) := continuous_snd.comp continuous_subtypeVal
    exact (c.div (continuous_ofReal.comp c.norm)
      (fun x => ofReal_ne_zero.mpr (snd_pos x).ne')).subtype_mk _
def lengthSq (t : I) (x : Strip) :=
  t.val ^ 2 * ‖x.val.2‖ ^ 2 + (1 - t.val ^ 2) * (5 / 2)
lemma coef_le (t : I) : t.val ^ 2 ≤ 1 := by nlinarith [t.prop.1,t.prop.2]
lemma lengthSq_nn (t : I) (x : Strip) : 0 ≤ lengthSq t x :=
  add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (mul_nonneg (sub_nonneg.mpr (coef_le t)) (by norm_num))
def slide (t : I) (x : Strip) : Pair :=
  (t.val • x.val.1,sqrt (lengthSq t x) • (arg x : ℂ))
lemma slide_membership (t : I) (x : Strip) : slide t x ∈ Bag true := by
  have h : ‖(slide t x).1‖ = t.val * ‖x.val.1‖ := by
    rw [slide,norm_smul, norm_of_nonneg t.prop.1]
  have l : ‖(slide t x).2‖ ^ 2 = lengthSq t x := by
    rw [slide,norm_smul, norm_of_nonneg (sqrt_nonneg _),
      Circle.norm_coe,mul_one,sq_sqrt (lengthSq_nn t x)]
  have u := coef_le t
  have p : 2 * ‖(slide t x).1‖ ^ 2 + 3 * ‖(slide t x).2‖ ^ 2 < 10 := by
    rw [h,l,mul_pow,lengthSq]
    by_cases e : t.val = 0
    · norm_num [e]
    have k := mul_lt_mul_of_pos_left x.prop.2.2.1 (sq_pos_of_ne_zero e)
    linarith
  have r : 5 < ‖(slide t x).1‖ ^ 2 + 3 * ‖(slide t x).2‖ ^ 2 := by
    rw [h,l,mul_pow,lengthSq]
    by_cases e : t.val = 0
    · norm_num [e]
    have k := mul_lt_mul_of_pos_left (x.prop.2.2.2 rfl) (sq_pos_of_ne_zero e)
    linarith
  refine ⟨?_,?_,p,fun _ => r⟩
  · linarith [sq_nonneg ‖(slide t x).1‖]
  · rw [h]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.prop.2).trans x.prop.2.1
lemma slide_cont : Continuous (fun p : I × Strip => slide p.1 p.2) := by
  have d : Continuous (fun p : I × Strip => sqrt (lengthSq p.1 p.2)) := by
    unfold lengthSq
    fun_prop
  have e : Continuous (fun p : I × Strip => (arg p.2 : ℂ)) :=
    continuous_subtypeVal.comp (arg.continuous.comp continuous_snd)
  exact ((continuous_subtypeVal.comp continuous_fst).smul
    (continuous_fst.comp (continuous_subtypeVal.comp continuous_snd))).prodMk (d.smul e)
lemma slide_one (x : Strip) : slide 1 x = x.val := by
  have h : lengthSq 1 x = ‖x.val.2‖ ^ 2 := by simp [lengthSq]
  apply Prod.ext
  · simp [slide]
  · change sqrt (lengthSq 1 x) • (x.val.2 / ↑‖x.val.2‖) = x.val.2
    rw [h,sqrt_sq (norm_nonneg _),Complex.real_smul,
      mul_div_cancel₀ _ (ofReal_ne_zero.mpr (snd_pos x).ne')]
def c : ℝ := sqrt (5/2)
lemma cp : 0 < c := by unfold c; positivity
lemma c_norm (u : Circle) : ‖c • (u : ℂ)‖ = c := by
  rw [norm_smul,norm_of_nonneg cp.le,u.norm_coe,mul_one]
def embed : C(Circle,Strip) where
  toFun u := ⟨(0,c • (u : ℂ)),by
    have hc : c ^ 2 = 5/2 := sq_sqrt (by norm_num)
    have h : 1 ≤ c := by nlinarith [cp]
    norm_num [Bag,u.norm_coe,abs_of_pos cp,hc,h]⟩
lemma arg_embed (u : Circle) : arg (embed u) = u := by
  apply Subtype.ext
  change (c • (u : ℂ)) / ↑‖c • (u : ℂ)‖ = (u : ℂ)
  rw [c_norm,Complex.real_smul,mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr cp.ne')]
lemma slide_zero (x : Strip) : slide 0 x = (embed (arg x)).val := by
  change slide 0 x = (0,c • (arg x : ℂ))
  simp [slide,lengthSq,c]
def stripEquiv : Strip ≃ₕ Circle where
  toFun := arg
  invFun := embed
  left_inv := ⟨{
    toFun := fun z => ⟨slide z.1 z.2,slide_membership z.1 z.2⟩
    continuous_toFun := slide_cont.subtype_mk _
    map_zero_left := fun x => Subtype.ext (slide_zero x)
    map_one_left := fun x => Subtype.ext (slide_one x) }⟩
  right_inv := by
    rw [show arg.comp embed = idMap Circle from map_ext arg_embed]
end
section
open FreePlug LensTower CapHomology
def patchEquiv (i : Bool) : ↥(patch i) ≃ₕ S3 := by
  have h : patch i = region i false := by ext x; simp [region]
  exact ((Homeomorph.setCongr h).trans (chart i false).symm).toHomotopyEquiv.trans shellEquiv
def overlapEquiv : ↥(patch false ∩ patch true) ≃ₕ S1 := by
  have h : patch false ∩ patch true = region false true := by ext x; simp [region]
  exact ((Homeomorph.setCongr h).trans (chart false true).symm).toHomotopyEquiv.trans
    (stripEquiv.trans PiHandle.roundCircle.symm.toHomotopyEquiv)
lemma sphere_bounds :
    EndVanishing (chainOf S3) ∧ AtMost (homologyOf S1 1) 1 := by
  exact ⟨Mesh.sphere,Mesh.circleBound⟩
lemma planeBound : AtMost (homologyOf Plane 2) 1 := by
  let U := patch false
  let V := patch true
  obtain ⟨hs,hc⟩ := sphere_bounds
  exact HandleCover.coverBound (patch_open _) (patch_open _) patch_cover
    (HandleCover.ofEquiv (patchEquiv false) hs) (HandleCover.ofEquiv (patchEquiv true) hs)
    (hc.transport (homologyIso overlapEquiv 1))
end
section
open FreePlug Metric LensTower
open CapHomology
def turn (a : Circle) (v : Frame) : Frame :=
  ⟨fun i => (a : ℂ) ^ i.val * v.val i,(frame_iff _).mpr (by
    simp only [norm_mul,norm_pow,a.norm_coe,one_pow,one_mul]
    exact (frame_iff _).mp v.prop)⟩
def turnPlane (a : Circle) : Plane → Plane :=
  Quotient.lift (fun v => q (turn a v)) (by
    intro x y e
    obtain ⟨u,rfl⟩ := (qeq x y).mp (Quotient.sound e)
    refine (qeq _ _).mpr ⟨u,Subtype.ext ?_⟩
    funext i
    simp [phase,turn,mul_left_comm])
lemma turn_cont : Continuous (fun z : Circle × Plane => turnPlane z.1 z.2) := by
  have h : IsQuotientMap (Prod.map (id : Circle → Circle) q) :=
    .of_surjective_continuous (Function.surjective_id.prodMap FreePlug.quotient.surjective)
      (continuous_id.prodMap FreePlug.quotient.continuous)
  apply h.continuous_iff.mpr
  refine FreePlug.quotient.continuous.comp
    (show Continuous (fun z : Circle × Frame => turn z.1 z.2) from ?_)
  apply subtype_mk
  apply continuous_pi
  intro i
  exact ((continuous_subtypeVal.comp continuous_fst).pow i.val).mul
    ((continuous_apply i).comp (continuous_subtypeVal.comp continuous_snd))
def actionMap (h : H) : C(Plane,Plane) := ⟨fun x => h • x,continuous_const_smul h⟩
def actionHtpy (h : H) : (actionMap h).Homotopy (idMap Plane) := by
  let p := somePath (rootCircle h) 1
  exact {
    toFun := fun z => turnPlane (p z.1) z.2
    continuous_toFun := turn_cont.comp ((p.continuous.comp continuous_fst).prodMk continuous_snd)
    map_zero_left := by
      intro x
      rw [p.source]
      obtain ⟨v,rfl⟩ := FreePlug.quotient.surjective x
      rfl
    map_one_left := by
      intro x
      rw [p.target]
      obtain ⟨v,rfl⟩ := FreePlug.quotient.surjective x
      exact congrArg q (show turn 1 v = v by
        apply Subtype.ext
        funext i
        simp [turn]) }
lemma plane_action_homol (h : H) (n : ℕ) :
    homologyMap (singular.map (ofHom (actionMap h))) n = 𝟙 _ := by
  have H' : TopCat.Homotopy (ofHom (actionMap h)) (𝟙 (TopCat.of Plane)) :=
    actionHtpy h
  exact (TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor H' Q n).trans
    (by change homologyMap (singular.map (𝟙 (TopCat.of Plane))) n = _
        rw [singular.map_id,homologyMap_id])
lemma chart_simple (i : Bool) : IsSimplyConnected (patch i) :=
  (patchEquiv i).simplyConnectedSpace
lemma overlap_connected : IsPathConnected (patch false ∩ patch true) := by
  apply isPathConnected_iff_pathConnectedSpace.mpr
  let e := overlapEquiv.trans PiHandle.roundCircle.toHomotopyEquiv
  have sub (x : ↥(patch false ∩ patch true)) : Joined (e.invFun (e.toFun x)) x := by
    obtain ⟨D⟩ := e.left_inv
    exact ⟨⟨⟨fun t => D (t,x),D.continuous.comp (continuous_id.prodMk continuous_const)⟩,
      D.map_zero_left x,D.map_one_left x⟩⟩
  refine ⟨⟨e.invFun 1⟩,?_⟩
  intro x y
  exact (sub x).symm.trans
    (((PathConnectedSpace.joined (e.toFun x) (e.toFun y)).map e.invFun.continuous).trans (sub y))
lemma connected : PathConnectedSpace Plane := by
  apply pathConnectedSpace_iff_univ.mpr
  rw [← patch_cover]
  exact (chart_simple false).isPathConnected.union (chart_simple true).isPathConnected
    overlap_connected.nonempty
end
end PlanePatch
namespace DoubleCyl
open Chiral Chiral.Calibration CapHomology
variable {L W A : Type} [TopologicalSpace L] [TopologicalSpace W] [TopologicalSpace A]
    (f : C(L,W)) (g : C(L,A))
def leftIn : C(W,D f g) := ⟨left f g,left_cont _ _⟩
def rightIn : C(A,D f g) := ⟨right f g,right_cont _ _⟩
lemma split_images (hs : IsZero (homologyOf L 1)) (x : H2 (D f g)) :
    ∃ w : H2 W, ∃ a : H2 A, pushAt 2 (leftIn f g) w + pushAt 2 (rightIn f g) a = x := by
  obtain ⟨⟨b,c⟩,rfl⟩ := CapCover.raw_onto (U f g) (V f g) (openU f g) (openV f g)
    (union f g) (hs.of_iso (homologyIso (overlap f g) 1)) x
  obtain ⟨w,rfl⟩ := (homologyIso (eU f g) 2).toLinearEquiv.symm.surjective b
  obtain ⟨a,rfl⟩ := (homologyIso (eV f g) 2).toLinearEquiv.symm.surjective c
  refine ⟨w,a,?_⟩
  change _ = pushAt 2 (inclusion (U f g)) (pushAt 2 (sectionU f g) w) +
    pushAt 2 (inclusion (V f g)) (pushAt 2 (sectionV f g) a)
  rw [pushAt_comp,pushAt_comp]
  rfl
end DoubleCyl
namespace FreePlug
open Chiral CapHomology DoubleCyl GlueCover LensTower
def upperTurn (h : H) : C(Upper,Upper) := ⟨(h • ·),continuous_const_smul _⟩
lemma upper_action_id (h : H) (x : H2 Upper) : pushAt 2 (upperTurn h) x = x := by
  obtain ⟨s,p,rfl⟩ := split_images (seams inner) (seams face) seamH1 x
  have e : pushAt 2 (deckMap h) s = s := congr_hom (deckMap_homol h 2) s
  have d : pushAt 2 (PlanePatch.actionMap h) p = p :=
    congr_hom (PlanePatch.plane_action_homol h 2) p
  rw [map_add,pushAt_comp,pushAt_comp]
  change pushAt 2 ((leftIn (seams inner) (seams face)).comp (deckMap h)) s +
    pushAt 2 ((rightIn (seams inner) (seams face)).comp (PlanePatch.actionMap h)) p = _
  rw [← pushAt_comp,← pushAt_comp,e,d]
lemma upper_action_homol (h : H) :
    homologyMap (singular.map (ofHom (upperTurn h))) 2 = 𝟙 _ :=
  ModuleCat.hom_ext (LinearMap.ext (upper_action_id h))
def plugIso : H2 Upper ≅ H2 Lower := by
  let := Fintype.ofFinite (↥H)
  exact (quotDeck (quotCover inner_map face_map)).transferIso 2 upper_action_homol
def upperLower : H2 Upper ≃ₗ[ℚ] H2 Lower := plugIso.toLinearEquiv
lemma plug_bounds : AtMost (H2 Upper) 3 ∧ AtMost (H2 Lower) 3 := by
  have h := upperBound PlanePatch.planeBound A2.shellBound
  exact ⟨h,h.transport plugIso.symm⟩
end FreePlug
namespace GlueCover
open LensTower
variable {L W L' W' : Type} [TopologicalSpace L] [TopologicalSpace W]
    [TopologicalSpace L'] [TopologicalSpace W']
def two (q : C(L',L)) : C(Fin 2 × L',Fin 2 × L) :=
  ⟨fun z => (z.1,q z.2),continuous_fst.prodMk (q.continuous.comp continuous_snd)⟩
@[simp] lemma two_apply (q : C(L',L)) (i : Fin 2) (x : L') :
    two q (i,x) = (i,q x) := rfl
def both (f : Fin 2 → C(L,W)) : C(Fin 2 × L,W) :=
  ⟨fun z => f z.1 z.2,continuous_prod_of_discrete_left.mpr (fun i => (f i).continuous)⟩
@[simp] lemma both_apply (f : Fin 2 → C(L,W)) (i : Fin 2) (x : L) :
    both f (i,x) = f i x := rfl
def forget (L : Type) [TopologicalSpace L] : C(Fin 2 × L,L) :=
  ⟨Prod.snd,continuous_snd⟩
def twoPull (q : C(L',L)) : (Fin 2 × L') ≃ₜ Pull (forget L) q where
  toFun z := ⟨(two q z,z.2),rfl⟩
  invFun z := (z.val.1.1,z.val.2)
  left_inv _ := rfl
  right_inv z := Subtype.ext (Prod.ext (Prod.ext rfl z.prop.symm) rfl)
variable {q : C(L',L)} {p : C(W',W)}
lemma twoCover (hq : IsCoveringMap q) : IsCoveringMap (two q) :=
  (Pull.covering (forget L) hq).comp_homeomorph (twoPull q)
lemma twoCartesian (q : C(L',L)) : Cartesian (forget L') (forget L) (two q) q where
  comm _ := rfl
  fiber x y e := by
    refine ⟨(x.1,y),⟨Prod.ext rfl e.symm,rfl⟩,?_⟩
    exact fun z hz => Prod.ext (congrArg (Prod.fst : Fin 2 × L → Fin 2) hz.1) hz.2
lemma twoDegree (dq : ∀ y, card (q ⁻¹' {y}) = 3) (x : Fin 2 × L) :
    card (two q ⁻¹' {x}) = 3 :=
  (twoCartesian q).degree 3 dq x
lemma Cartesian.two {f' : C(L',W')} {f : C(L,W)} (h : Cartesian f' f q p) :
    Cartesian (two f') (two f) (two q) (two p) where
  comm z := Prod.ext rfl (h.comm z.2)
  fiber := by
    rintro ⟨i,x⟩ ⟨j,y⟩ e
    obtain ⟨rfl,hxy⟩ := Prod.mk.inj (show (i,f x) = (j,p y) from e)
    obtain ⟨z,⟨hz,he⟩,hu⟩ := h.fiber x y hxy
    refine ⟨(i,z),⟨Prod.ext rfl hz,Prod.ext rfl he⟩,?_⟩
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    exact Prod.ext (congrArg (Prod.fst : Fin 2 × L → Fin 2) ha)
      (hu b ⟨congrArg Prod.snd ha,congrArg Prod.snd hb⟩)
lemma bothCartesian {f' : Fin 2 → C(L',W')} {f : Fin 2 → C(L,W)}
    (h : ∀ i, Cartesian (f' i) (f i) q p) :
    Cartesian (both f') (both f) (two q) p where
  comm z := (h z.1).comm z.2
  fiber := by
    rintro ⟨i,x⟩ y e
    obtain ⟨z,⟨hz,he⟩,hu⟩ := (h i).fiber x y e
    refine ⟨(i,z),⟨Prod.ext rfl hz,he⟩,?_⟩
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    obtain ⟨rfl,hy⟩ := Prod.mk.inj (show (a,q b) = (i,x) from ha)
    exact Prod.ext rfl (hu b ⟨hy,hb⟩)
end GlueCover
namespace Chiral.Pinch
open DoubleCyl GlueCover
variable {L W A : Type} [TopologicalSpace L] [TopologicalSpace W] [TopologicalSpace A]
abbrev pt (L : Type) [TopologicalSpace L] := constMap L ()
abbrev Cone (g : C(L,A)) := D (pt L) g
def vertex (g : C(L,A)) : Cone g := left (pt L) g ()
def delay : C(I,I) :=
  ⟨fun t => ⟨max 0 (2 * t.val - 1), le_max_left _ _,
    max_le zero_le_one (by linarith [t.prop.2])⟩,by fun_prop⟩
@[simp] lemma delay_zero : delay 0 = 0 := by
  apply Subtype.ext
  change max (0:ℝ) (2 * 0 - 1) = 0
  norm_num
@[simp] lemma delay_one : delay 1 = 1 := by
  apply Subtype.ext
  change max (0:ℝ) (2 * 1 - 1) = 1
  norm_num
lemma delay_low {t : I} (h : t.val < 1/2) : delay t = 0 := by
  exact Subtype.ext (max_eq_left (show 2 * t.val - 1 ≤ 0 by linarith))
variable (f : C(Fin 2 × L,W)) (g : C(L,A)) (i : Fin 2)
def onCap : C(Fin 2 × A,Cone g) :=
  both fun j => if j = i then ⟨right (pt L) g,right_cont _ _⟩
    else constMap _ (vertex g)
def onSeam (d : C(I,I)) : C((Fin 2 × L) × I,Cone g) :=
  (both fun j => if j = i then
    (⟨fun z : L × I => mid (pt L) g (z.1,d z.2),
      (mid_cont _ _).comp (continuous_fst.prodMk (d.continuous.comp continuous_snd))⟩ :
      C(L × I,Cone g))
    else constMap _ (vertex g)).comp
      ⟨fun z => (z.1.1,z.1.2,z.2),by fun_prop⟩
@[simp] lemma onCap_apply (j : Fin 2) (a : A) :
    onCap g i (j,a) = if j = i then right (pt L) g a else vertex g := by
  unfold onCap
  rw [both_apply]
  split <;> rfl
@[simp] lemma onSeam_apply (d : C(I,I)) (j : Fin 2) (l : L) (t : I) :
    onSeam g i d ((j,l),t) = if j = i then mid (pt L) g (l,d t) else vertex g := by
  unfold onSeam
  rw [ContinuousMap.comp_apply]
  simp only [coe_mk,both_apply]
  split <;> rfl
def deform (d : C(I,I)) (h₀ : d 0 = 0) (h₁ : d 1 = 1) :
    C(D f (two g),Cone g) :=
  desc f (two g) (constMap _ (vertex g)) (onCap g i) (onSeam g i d)
    (by rintro ⟨j,l⟩; rw [onSeam_apply,h₀,mid_zero]; split <;> rfl)
    (by rintro ⟨j,l⟩; rw [onSeam_apply,h₁,mid_one,two_apply,onCap_apply])
def pinch := deform f g i delay delay_zero delay_one
@[simp] lemma pinch_left (w : W) :
    pinch f g i (left f (two g) w) = vertex g := rfl
@[simp] lemma pinch_right (j : Fin 2) (a : A) :
    pinch f g i (right f (two g) (j,a)) =
      if j = i then right (pt L) g a else vertex g := onCap_apply _ _ _ _
@[simp] lemma pinch_mid (j : Fin 2) (l : L) (t : I) :
    pinch f g i (mid f (two g) ((j,l),t)) =
      if j = i then mid (pt L) g (l,delay t) else vertex g := by
  unfold pinch deform
  rw [desc_mid,onSeam_apply]
@[simp] lemma pinch_center (j : Fin 2) (l : L) (t : J) :
    pinch f g i (center f (two g) (j,l) t) =
      if j = i then mid (pt L) g (l,delay t.val) else vertex g := by
  rw [← mid_center,pinch_mid]
def plain := deform f g i (idMap I) rfl rfl
def height (x : D f (two g)) : ℝ := (level (pt L) g (plain f g i x)).val
lemma cont_height : Continuous (height f g i) :=
  continuous_subtypeVal.comp ((level_cont _ _).comp (plain f g i).continuous)
@[simp] lemma height_left (w : W) : height f g i (left f (two g) w) = 0 := rfl
@[simp] lemma height_right (j : Fin 2) (a : A) :
    height f g i (right f (two g) (j,a)) = if j = i then 1 else 0 := by
  unfold height plain deform
  rw [desc_right,onCap_apply]
  split <;> rfl
@[simp] lemma height_center (j : Fin 2) (l : L) (t : J) :
    height f g i (center f (two g) (j,l) t) = if j = i then t.val.val else 0 := by
  unfold height plain deform
  rw [← mid_center,desc_mid,onSeam_apply]
  split
  · rw [level_mid]; rfl
  · rfl
def off : Set (D f (two g)) := {x | height f g i x < 1/2}
lemma open_off : IsOpen (off f g i) :=
  isOpen_lt (cont_height f g i) continuous_const
lemma pinch_off {x : D f (two g)} (h : x ∈ off f g i) :
    pinch f g i x = vertex g := by
  revert h
  apply DoubleCyl.cases f (two g) x
  · intro w _; rfl
  · rintro ⟨j,a⟩ h
    change height f g i _ < 1/2 at h
    rw [height_right] at h
    rw [pinch_right]
    split_ifs at * <;> first | rfl | norm_num at h
  · rintro ⟨j,l⟩ t h
    change height f g i _ < 1/2 at h
    rw [height_center] at h
    rw [pinch_center]
    split_ifs at *
    · rw [delay_low h,mid_zero]; rfl
    · rfl
lemma off_cover (j : Fin 2) (h : i ≠ j) :
    off f g i ∪ off f g j = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro x
  apply DoubleCyl.cases f (two g) x
  · intro w; simp [off]
  · rintro ⟨u,a⟩
    by_cases e : u = i
    · subst u; right; simp [off,h]
    · left; simp [off,e]
  · rintro ⟨u,l⟩ t
    by_cases e : u = i
    · subst u; right; simp [off,h]
    · left; simp [off,e]
end Chiral.Pinch
namespace DoubleTransport
open Path.Homotopic.Quotient
variable {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B]
lemma fixed_iff (p : X → B) (hp : IsCoveringMap p) (b : B)
    (x : p ⁻¹' {b}) (γ : FundamentalGroup B b) :
    hp.monodromy γ.toPath x = x ↔
    γ ∈ (FundamentalGroup.mapOfEq (⟨p,hp.continuous⟩ : C(X,B))
      (show p x.val = b from x.prop)).range := by
  constructor
  · intro h
    let δ := (hp.liftPathQuotient γ.toPath x).cast rfl (congrArg Subtype.val h.symm)
    refine ⟨FundamentalGroup.fromPath δ, ?_⟩
    rw [FundamentalGroup.mapOfEq_apply]
    apply congrArg FundamentalGroup.fromPath (a₂ := γ.toPath)
    change (δ.map ⟨p,hp.continuous⟩).cast x.prop.symm x.prop.symm = γ.toPath
    unfold δ
    erw [map_cast, hp.map_liftPathQuotient, Path.Homotopic.Quotient.cast_cast,
      Path.Homotopic.Quotient.cast_cast]
    exact cast_rfl_rfl _
  · rintro ⟨δ,rfl⟩
    apply hp.monodromy_eq_of_map_eq δ.toPath
    rw [FundamentalGroup.mapOfEq_apply]
    change δ.toPath.map ⟨p,hp.continuous⟩ =
      ((δ.toPath.map ⟨p,hp.continuous⟩).cast x.prop.symm x.prop.symm).cast x.prop x.prop
    erw [Path.Homotopic.Quotient.cast_cast]
    exact (cast_rfl_rfl _).symm
lemma lift [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (p : X → B) (q : Y → B) (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (b : B) (x : p ⁻¹' {b}) (y : q ⁻¹' {b})
    (h : ∀ γ : FundamentalGroup B b, hp.monodromy γ.toPath x = x → hq.monodromy γ.toPath y = y) :
    ∃ f : C(X,Y), f x.val = y.val ∧ q ∘ f = p := by
  obtain ⟨a,ha⟩ := x
  change p a = b at ha
  subst b
  let P : C(X,B) := ⟨p,hp.continuous⟩
  refine (hq.existsUnique_continuousMap_lifts_of_range_le (f := P) (a₀ := a)
    (e₀ := y.val) y.prop ?_).exists
  rintro γ ⟨δ,rfl⟩
  exact (fixed_iff q hq (p a) y _).mp (h _ (hp.monodromy_map δ.toPath))
lemma matching [PathConnectedSpace X] [PathConnectedSpace Y]
    [LocallyPathConnectedSpace X] [LocallyPathConnectedSpace Y]
    (p : X → B) (q : Y → B) (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (b : B) (x : p ⁻¹' {b}) (y : q ⁻¹' {b})
    (h : ∀ γ : FundamentalGroup B b, hp.monodromy γ.toPath x = x ↔ hq.monodromy γ.toPath y = y) :
    ∃ e : X ≃ₜ Y, (∀ t, q (e t) = p t) ∧ e x.val = y.val := by
  obtain ⟨f,hf,ef⟩ := lift p q hp hq b x y (fun γ => (h γ).mp)
  obtain ⟨g,hg,eg⟩ := lift q p hq hp b y x (fun γ => (h γ).mpr)
  have hl : g ∘ f = id := by
    refine hp.eq_of_comp_eq (g.continuous.comp f.continuous) continuous_id ?_ x.val ?_
    · rw [← Function.comp_assoc,eg,ef,Function.comp_id]
    · exact (congrArg g hf).trans hg
  have hr : f ∘ g = id := by
    refine hq.eq_of_comp_eq (f.continuous.comp g.continuous) continuous_id ?_ y.val ?_
    · rw [← Function.comp_assoc,ef,eg,Function.comp_id]
    · exact (congrArg f hg).trans hf
  exact ⟨⟨⟨f,g,congrFun hl,congrFun hr⟩,f.continuous,g.continuous⟩,congrFun ef,hf⟩
end DoubleTransport
namespace DoubleWeight
open scoped Classical in
def weight {A : Type} (x : A) (c : card A = 2) :
    Equiv.Perm A →* Multiplicative (ZMod 2) where
  toFun f := if f x = x then 1 else Multiplicative.ofAdd 1
  map_one' := by simp
  map_mul' f g := by
    rw [Equiv.Perm.mul_apply]
    by_cases hg : g x = x
    · simp [hg]
    by_cases hf : f x = x
    · have h : f (g x) ≠ x := fun e ↦ hg (f.injective (e.trans hf.symm))
      simp [hf,hg,h]
    have h : f (g x) = x := by
      by_contra ne
      exact hg (f.injective (((Nat.card_eq_two_iff' x).mp c).unique ne hf))
    rw [ite_eq_left h, ite_eq_right hf, ite_eq_right hg]
    decide
lemma weight_eq {A C : Type} (x : A) (y : C) (cx : card A = 2)
    (cy : card C = 2) (f : Equiv.Perm A) (g : Equiv.Perm C) :
    weight x cx f = weight y cy g ↔ (f x = x ↔ g y = y) := by
  classical
  change (if f x = x then 1 else Multiplicative.ofAdd (1 : ZMod 2)) =
    (if g y = y then 1 else Multiplicative.ofAdd 1) ↔ _
  have ne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
  by_cases hf : f x = x <;> by_cases hg : g y = y <;> simp [hf,hg,ne,ne.symm]
lemma matching {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace B] (p : X → B) (q : Y → B) (hp : IsCoveringMap p)
    (hq : IsCoveringMap q) (b : B) (x : p ⁻¹' {b}) (y : q ⁻¹' {b})
    (cx : card (p ⁻¹' {b}) = 2) (cy : card (q ⁻¹' {b}) = 2)
    (S : Set (FundamentalGroup B b))
    (detect : ∀ f : FundamentalGroup B b →* Multiplicative (ZMod 2),
      (∀ γ ∈ S, f γ = 1) → ∀ γ, f γ = 1)
    (test : ∀ γ ∈ S, hp.monodromy γ.toPath x = x ↔ hq.monodromy γ.toPath y = y) :
    ∀ γ : FundamentalGroup B b, hp.monodromy γ.toPath x = x ↔ hq.monodromy γ.toPath y = y := by
  let f := (weight x cx).comp (hp.monodromyPerm b)
  let g := (weight y cy).comp (hq.monodromyPerm b)
  have agree (γ : FundamentalGroup B b) : (f / g) γ = 1 ↔
      (hp.monodromy γ.toPath x = x ↔ hq.monodromy γ.toPath y = y) := by
    rw [MonoidHom.div_apply, div_eq_one]
    exact weight_eq x y cx cy (hp.monodromyPerm b γ) (hq.monodromyPerm b γ)
  have h := detect (f / g) fun γ hγ ↦ (agree γ).mpr (test γ hγ)
  exact fun γ ↦ (agree γ).mp (h γ)
end DoubleWeight
end
namespace BranchExtend
variable {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B]
lemma continuous_lift (f : C(X,B)) (g : C(Y,B)) (U : Set B) (ho : IsOpen U)
    (hc : IsClosedMap g)
    (hy : ∀ b ∉ U, ∀ a a', g a = b → g a' = b → a = a')
    (e : ↥(f ⁻¹' U) ≃ₜ ↥(g ⁻¹' U))
    (l : X → Y) (hl : ∀ x, g (l x) = f x)
    (he : ∀ z : ↥(f ⁻¹' U), l z.val = (e z).val) : Continuous l := by
  refine continuous_def.mpr fun V hv => ?_
  let S : Set ↥(f ⁻¹' U) := {z | (e z).val ∈ V}
  have hs := hv.preimage (continuous_subtypeVal.comp e.continuous)
  have eq : l ⁻¹' V = Subtype.val '' S ∪ f ⁻¹' (g '' Vᶜ)ᶜ := by
    ext x
    constructor
    · intro h
      by_cases hx : f x ∈ U
      · left
        refine ⟨⟨x,hx⟩,?_,rfl⟩
        change (e ⟨x,hx⟩).val ∈ V
        rw [← he]
        exact h
      · right
        rintro ⟨y,hyV,hey⟩
        exact hyV ((hy _ hx y _ hey (hl x)).symm ▸ (show l x ∈ V from h))
    · rintro (⟨z,hz,rfl⟩|h)
      · change l z.val ∈ V
        rw [he]
        exact hz
      · by_contra hn
        exact h ⟨l x,hn,hl x⟩
  rw [eq]
  exact ((ho.preimage f.continuous).isOpenMap_subtypeVal S hs).union
    ((hc _ hv.isClosed_compl).isOpen_compl.preimage f.continuous)
lemma extend [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y] [T2Space B]
    (f : C(X,B)) (g : C(Y,B)) (U : Set B) (ho : IsOpen U)
    (hf : Surjective f) (hg : Surjective g)
    (hx : ∀ b ∉ U, ∀ a a', f a = b → f a' = b → a = a')
    (hy : ∀ b ∉ U, ∀ a a', g a = b → g a' = b → a = a')
    (e : ↥(f ⁻¹' U) ≃ₜ ↥(g ⁻¹' U)) (he : ∀ x, g (e x).val = f x.val) :
    ∃ E : X ≃ₜ Y, (∀ x, g (E x) = f x) ∧ ∀ z : ↥(f ⁻¹' U), E z.val = (e z).val := by
  classical
  let l (x : X) := if h : f x ∈ U then (e ⟨x,h⟩).val else (hg (f x)).choose
  have hreg (z : ↥(f ⁻¹' U)) : l z.val = (e z).val := dite_eq_left z.property
  have hl (x : X) : g (l x) = f x := by
    unfold l
    split
    · exact he _
    · exact (hg _).choose_spec
  have hi : Injective l := by
    intro x y h
    have eq : f x = f y := (hl x).symm.trans ((congrArg g h).trans (hl y))
    by_cases hxu : f x ∈ U
    · have hyu : f y ∈ U := eq ▸ hxu
      have eq' : e ⟨x,hxu⟩ = e ⟨y,hyu⟩ :=
        Subtype.ext ((hreg ⟨x,hxu⟩).symm.trans (h.trans (hreg ⟨y,hyu⟩)))
      exact congrArg Subtype.val (e.injective eq')
    · exact hx _ hxu x y rfl eq.symm
  have hs : Surjective l := by
    intro y
    by_cases hyu : g y ∈ U
    · obtain ⟨z,hz⟩ := e.surjective ⟨y,hyu⟩
      exact ⟨z.val,(hreg z).trans (congrArg Subtype.val hz)⟩
    · obtain ⟨x,hx'⟩ := hf (g y)
      exact ⟨x,hy _ hyu _ _ ((hl x).trans hx') rfl⟩
  have hc := continuous_lift f g U ho g.continuous.isClosedMap hy e l hl hreg
  exact ⟨(Equiv.ofBijective l ⟨hi,hs⟩).toHomeomorphOfContinuousClosed hc hc.isClosedMap,
    hl,hreg⟩
end BranchExtend
noncomputable section
namespace MatchBoundary
variable {X Y B Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace B] [TopologicalSpace Z]
section
open Path.Homotopic.Quotient
def tests (m : C(Z,B)) (o : Z) : Set (FundamentalGroup B (m o)) :=
  {γ | ∃ (z : Z) (h : m z = m o) (a : Path o z), (mk a).map m = γ.toPath.cast rfl h}
def Detects (m : C(Z,B)) (o : Z) : Prop :=
  ∀ f : FundamentalGroup B (m o) →* Multiplicative (ZMod 2),
    (∀ γ ∈ tests m o, f γ = 1) → ∀ γ, f γ = 1
lemma endpoint (p : C(X,B)) (hp : IsCoveringMap p)
    (i : C(Z,X)) (hi : Injective i)
    (m : C(Z,B)) (hm : p.comp i = m) {o z : Z}
    (h : m z = m o) (a : Path o z) (γ : FundamentalGroup B (m o))
    (ha : (mk a).map m = γ.toPath.cast rfl h) :
    let x : p ⁻¹' {m o} := ⟨i o, congr_fun hm o⟩
    hp.monodromy γ.toPath x = x ↔ z = o := by
  subst m
  let x : p ⁻¹' {p (i o)} := ⟨i o,rfl⟩
  let y : p ⁻¹' {p (i o)} := ⟨i z,h⟩
  have he : hp.monodromy γ.toPath x = y := by
    apply hp.monodromy_eq_of_map_eq ((mk a).map i)
    rw [map_comp] at ha
    exact ha
  change hp.monodromy γ.toPath x = x ↔ _
  rw [he,Subtype.ext_iff]
  exact hi.eq_iff
lemma regular [PathConnectedSpace X] [PathConnectedSpace Y]
    [LocallyPathConnectedSpace X] [LocallyPathConnectedSpace Y] [PreconnectedSpace Z]
    (p : C(X,B)) (q : C(Y,B)) (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (i : C(Z,X)) (j : C(Z,Y)) (hi : Injective i) (hj : Injective j)
    (m : C(Z,B)) (hm : p.comp i = m) (hn : q.comp j = m)
    (o : Z) (hd : Detects m o)
    (cx : card (p ⁻¹' {m o}) = 2) (cy : card (q ⁻¹' {m o}) = 2) :
    ∃ e : X ≃ₜ Y, (∀ t, q (e t) = p t) ∧ ∀ z, e (i z) = j z := by
  let x : p ⁻¹' {m o} := ⟨i o, congr_fun hm o⟩
  let y : q ⁻¹' {m o} := ⟨j o, congr_fun hn o⟩
  have h : ∀ γ ∈ tests m o, hp.monodromy γ.toPath x = x ↔ hq.monodromy γ.toPath y = y := by
    rintro γ ⟨z,h,a,ha⟩
    exact (endpoint p hp i hi m hm h a γ ha).trans (endpoint q hq j hj m hn h a γ ha).symm
  obtain ⟨e,he,heo⟩ := DoubleTransport.matching p q hp hq (m o) x y
    (DoubleWeight.matching p q hp hq _ x y cx cy (tests m o) hd h)
  refine ⟨e,he,?_⟩
  have hh : q ∘ (e ∘ i) = q ∘ j := by
    funext z
    exact (he _).trans ((congr_fun hm z).trans (congr_fun hn z).symm)
  exact congrFun (hq.eq_of_comp_eq (e.continuous.comp i.continuous) j.continuous hh o heo)
end
def cut (f : C(X,B)) (U : Set B) : C(↥(f ⁻¹' U), ↥U) :=
  ⟨U.restrictPreimage f, f.continuous.restrictPreimage⟩
structure Double (f : C(X,B)) (U : Set B) : Prop where
  onto : Surjective f
  branch : ∀ b ∉ U, ∀ a a', f a = b → f a' = b → a = a'
  sheets : IsCoveringMap (cut f U)
  two : ∀ b, card (cut f U ⁻¹' {b}) = 2
  path : PathConnectedSpace ↥(f ⁻¹' U)
  localPath : LocallyPathConnectedSpace ↥(f ⁻¹' U)
def liftMark (f : C(X,B)) (U : Set B) (i : C(Z,X)) (m : C(Z,B))
    (h : f.comp i = m) : C(↥(m ⁻¹' U),↥(f ⁻¹' U)) :=
  ⟨fun z ↦ ⟨i z.val, show f (i z.val) ∈ U by
    exact (show f (i z.val) = m z.val from congr_fun h z.val).symm ▸ (show m z.val ∈ U from z.property)⟩,
    (i.continuous.comp continuous_subtypeVal).subtype_mk _⟩
lemma liftMark_inj (f : C(X,B)) (U : Set B) (i : C(Z,X)) (m : C(Z,B))
    (h : f.comp i = m) (hi : Injective i) :
    Injective (liftMark f U i m h) :=
  fun _ _ e ↦ Subtype.ext (hi (congrArg Subtype.val e))
lemma marked_cut (f : C(X,B)) (U : Set B) (i : C(Z,X)) (m : C(Z,B)) (h : f.comp i = m) :
    (cut f U).comp (liftMark f U i m h) = cut m U :=
  map_ext fun z ↦ Subtype.ext (congr_fun h z.val)
lemma branched [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y] [T2Space B]
    (f : C(X,B)) (g : C(Y,B)) (U : Set B) (ho : IsOpen U)
    (hf : Double f U) (hg : Double g U)
    (i : C(Z,X)) (j : C(Z,Y)) (hi : Injective i) (hj : Injective j)
    (m : C(Z,B)) (hm : f.comp i = m) (hn : g.comp j = m)
    (hz : PreconnectedSpace ↥(m ⁻¹' U)) (o : ↥(m ⁻¹' U)) (hd : Detects (cut m U) o) :
    ∃ E : X ≃ₜ Y, (∀ x, g (E x) = f x) ∧ ∀ z, E (i z) = j z := by
  have := hf.path
  have := hf.localPath
  have := hg.path
  have := hg.localPath
  obtain ⟨e,he,hs⟩ := regular _ _ hf.sheets hg.sheets _ _
    (liftMark_inj f U i m hm hi) (liftMark_inj g U j m hn hj)
    _ (marked_cut f U i m hm) (marked_cut g U j m hn) o hd (hf.two _) (hg.two _)
  obtain ⟨E,hE,hk⟩ := BranchExtend.extend f g U ho hf.onto hg.onto hf.branch hg.branch e
    (fun x ↦ congrArg Subtype.val (he x))
  refine ⟨E,hE,fun z ↦ ?_⟩
  by_cases h : m z ∈ U
  · let u : ↥(m ⁻¹' U) := ⟨z,h⟩
    exact (hk (liftMark f U i m hm u)).trans (congrArg Subtype.val (hs u))
  · exact hg.branch (m z) h _ _ ((hE _).trans (congr_fun hm z))
      (congr_fun hn z)
end MatchBoundary
namespace Slit
open Set
open scoped Classical
variable {B X Y : Type} [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]
structure Atlas (B : Type) [TopologicalSpace B] where
  U : Bool → Set B
  op : ∀ i, IsOpen (U i)
  contract : ∀ i, ContractibleSpace ↥(U i)
  both : ∀ b, b ∈ U false ∨ b ∈ U true
  core : Set B
  wing : Bool → Set B
  o : B
  middle : o ∈ core
  centre : IsPreconnected core
  outer : ∀ i, IsPreconnected (wing i)
  inside : core ⊆ U false ∩ U true
  sides : ∀ i, wing i ⊆ U false ∩ U true
  parts : ∀ b ∈ U false ∩ U true, b ∈ core ∨ ∃ i, b ∈ wing i
  test : Bool → Set B
  near : ∀ i, test i ∩ (U false ∩ U true) ⊆ core ∪ wing i
structure Sheet (p : X → B) (U : Set B) where
  s : B → X
  c : ContinuousOn s U
  pr : ∀ b ∈ U, p (s b) = b
variable {p : X → B} {U V Z : Set B}
lemma Sheet.extend (hp : IsCoveringMap p) (f : Sheet p U) (g : Sheet p V)
    (hz : IsPreconnected Z) (hi : Z ⊆ U ∩ V) {a : B} (ha : a ∈ Z) (he : f.s a = g.s a) :
    EqOn f.s g.s Z := by
  have := isPreconnected_iff_preconnectedSpace.mp hz
  have hf := (f.c.mono (hi.trans inter_subset_left)).domRestrict
  have hg := (g.c.mono (hi.trans inter_subset_right)).domRestrict
  have eq : p ∘ Z.domRestrict f.s = p ∘ Z.domRestrict g.s :=
    funext fun z ↦ (f.pr _ (hi z.property).1).trans (g.pr _ (hi z.property).2).symm
  have h := hp.eq_of_comp_eq hf hg eq ⟨a,ha⟩ he
  exact fun x hx ↦ congrFun h ⟨x,hx⟩
lemma sectionExists [LocallyPathConnectedSpace B] (hp : IsCoveringMap p)
    (hu : IsOpen U) (hc : ContractibleSpace ↥U) {a : B} (ha : a ∈ U) (x : p ⁻¹' {a}) :
    ∃ f : Sheet p U, f.s a = x.val := by
  have := hu.locallyPathConnectedSpace
  obtain ⟨F,hF,he⟩ := (hp.existsUnique_continuousMap_lifts
    (⟨Subtype.val,continuous_subtypeVal⟩ : C(↥U,B)) ⟨a,ha⟩ x.val x.property).exists
  let f (b : B) := if h : b ∈ U then F ⟨b,h⟩ else x.val
  have e (b : U) : f b.val = F b := dite_eq_left b.property
  refine ⟨⟨f,continuousOn_iff_continuous_domRestrict.mpr
    (F.continuous.congr fun b ↦ (e b).symm),?_⟩,(e ⟨a,ha⟩).trans hF⟩
  intro b hb
  exact (congrArg p (e ⟨b,hb⟩)).trans (congrFun he ⟨b,hb⟩)
def Twists (A : Atlas B) (p : X → B) : Prop :=
  ∀ i, ∀ f : C(↥(A.test i),X), (∀ z, p (f z) = z.val) → False
structure Pair (A : Atlas B) (p : X → B) where
  piece : ∀ i, Sheet p (A.U i)
  start : (piece false).s A.o = (piece true).s A.o
variable {A : Atlas B}
lemma Pair.overlap (P : Pair A p) (hp : IsCoveringMap p) (ht : Twists A p)
    (b : B) (hb : b ∈ A.U false ∩ A.U true) :
    (P.piece false).s b = (P.piece true).s b ↔ b ∈ A.core := by
  let f := P.piece false
  let g := P.piece true
  have eq : EqOn f.s g.s A.core := f.extend hp g A.centre A.inside A.middle P.start
  refine ⟨fun h ↦ ?_,fun hm ↦ eq hm⟩
  rcases A.parts b hb with hm|⟨i,hi⟩
  · exact hm
  have ei := f.extend hp g (A.outer i) (A.sides i) hi h
  let k (x : B) := if x ∈ A.U false then f.s x else g.s x
  have cl : ContinuousOn k (A.U false ∩ A.test i) :=
    f.c.congr_mono (fun _ hx ↦ ite_eq_left hx.1) inter_subset_left
  have cr : ContinuousOn k (A.U true ∩ A.test i) := by
    refine g.c.congr_mono ?_ inter_subset_left
    intro x hx
    unfold k
    split
    · exact (eq.union ei) (A.near i ⟨hx.2,by exact ⟨by assumption,hx.1⟩⟩)
    · rfl
  have hcont : ContinuousOn k (A.test i) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : ContinuousOn ((A.test i).domRestrict k) (Subtype.val ⁻¹' A.U false) :=
      cl.comp continuous_subtypeVal.continuousOn fun z hz ↦ ⟨hz,z.property⟩
    have h2 : ContinuousOn ((A.test i).domRestrict k) (Subtype.val ⁻¹' A.U true) :=
      cr.comp continuous_subtypeVal.continuousOn fun z hz ↦ ⟨hz,z.property⟩
    have hc := h1.union_of_isOpen h2 ((A.op _).preimage continuous_subtypeVal)
      ((A.op _).preimage continuous_subtypeVal)
    exact continuousOn_univ.mp (hc.mono fun z _ ↦ A.both z.val)
  exfalso
  apply ht i ⟨_,hcont.domRestrict⟩
  intro z
  change p (k z.val) = z.val
  unfold k
  split
  · exact f.pr _ (by assumption)
  · exact g.pr _ ((A.both z.val).resolve_left (by assumption))
end Slit
namespace Pillow
open CapHomology.RealHandle
abbrev J := Set.Icc (-1 : ℝ) 1
abbrev PlaneDisk := Metric.closedBall (0 : ℂ) 1
abbrev Ball := J × PlaneDisk
def x (z : Circle) := (z : ℂ).re
def y (z : Circle) := (z : ℂ).im
@[simp] lemma x_inv (z : Circle) : x z⁻¹ = x z := by simp [x]
@[simp] lemma y_inv (z : Circle) : y z⁻¹ = -y z := by simp [y]
lemma eq_angle {z w : Circle} (hx : x z = x w) (hy : y z = y w) : z = w :=
  Circle.ext (Complex.ext hx hy)
lemma sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  ring
lemma circle (z : Circle) : x z ^ 2 + y z ^ 2 = 1 := by
  rw [x,y,← sq,Circle.norm_coe]
  norm_num
def angle (a b : ℝ) (h : a^2 + b^2 = 1) : Circle := by
  refine ⟨⟨a,b⟩,mem_sphere_zero_iff_norm.mpr ?_⟩
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [sq,one_pow]
  exact h
def scale (r : ℝ) := sqrt ((1+r^2)/2)
lemma scale_sq (r : ℝ) : scale r ^ 2 = (1+r^2)/2 := sq_sqrt (by positivity)
lemma scale_pos (r : ℝ) : 0 < scale r := sqrt_pos.mpr (by positivity)
lemma scale_neg (r : ℝ) : scale (-r) = scale r := by simp [scale]
def raw (r : ℝ) (z : Circle) : ℂ := ⟨scale r * x z,r * y z⟩
lemma norm_raw (r : ℝ) (z : Circle) :
    ‖raw r z‖^2 = (1+r^2)/2 * x z^2 + r^2 * y z^2 := by
  rw [sq]
  change (scale r * x z)^2 + (r * y z)^2 = _
  rw [mul_pow,mul_pow,scale_sq]
lemma bound (r : J) : r.val ^ 2 ≤ 1 := by
  nlinarith [r.property.1,r.property.2]
lemma raw_mem (r : J) (z : Circle) : raw r.val z ∈ PlaneDisk := by
  apply mem_closedBall_zero_iff.mpr
  have hr := bound r
  have e := norm_raw r.val z
  nlinarith [circle z,mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg (x z)),
    mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg (y z))]
def fold : C(J × Circle,PlaneDisk) := by
  refine ⟨fun p => ⟨raw p.1.val p.2, raw_mem p.1 p.2⟩,?_⟩
  apply subtype_mk
  change Continuous (fun p : J × Circle =>
    Complex.equivRealProdCLM.symm (scale p.1.val * x p.2,p.1.val * y p.2))
  unfold scale x y
  fun_prop
lemma raw_flip (r : ℝ) (z : Circle) : raw (-r) z⁻¹ = raw r z := by
  simp [raw,scale_neg]
lemma invariant (r : ℝ) (z : Circle) :
    2 * (raw r z).re^2 + (raw r z).im^2 = x z^2 + r^2 := by
  change 2 * (scale r * x z)^2 + (r * y z)^2 = _
  rw [mul_pow,mul_pow,scale_sq]
  linear_combination r^2 * circle z
lemma signed_radius {r t : ℝ} {z w : Circle} (h : raw r z = raw t w) : r^2 = t^2 := by
  have a := invariant r z
  rw [h,invariant] at a
  have b : r * y z = t * y w := congrArg Complex.im h
  have c : r^2 * y z^2 = t^2 * y w^2 := by rw [← mul_pow,← mul_pow,b]
  have d : r^2 - t^2 = y z^2 - y w^2 := by linarith [circle z,circle w]
  have e : (r^2-t^2) * (r^2 + y w^2) = 0 := by
    linear_combination r^2 * d + c
  rcases mul_eq_zero.mp e with e|e
  · exact sub_eq_zero.mp e
  · nlinarith [sq_nonneg r,sq_nonneg t,sq_nonneg (y z),sq_nonneg (y w)]
lemma raw_eq (r t : ℝ) (z w : Circle) :
    raw r z = raw t w ↔ (r = t ∧ z = w) ∨ (r = -t ∧ z = w⁻¹) := by
  constructor
  · intro h
    have ht := signed_radius h
    have hs : scale r = scale t := by simp only [scale,ht]
    have he : scale r * x z = scale t * x w := congrArg Complex.re h
    rw [hs] at he
    have hx := mul_left_cancel₀ (scale_pos t).ne' he
    have hi : r * y z = t * y w := congrArg Complex.im h
    by_cases h0 : t = 0
    · subst t
      have hr : r = 0 := by nlinarith
      have heq : y z ^ 2 = y w ^ 2 := by linarith [circle z,circle w,congrArg (· ^ 2) hx]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with h'|h'
      · exact Or.inl ⟨hr,eq_angle hx h'⟩
      · exact Or.inr ⟨by rw [hr,neg_zero],eq_angle (by rw [x_inv,hx]) (by rw [y_inv,h'])⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with h'|h'
    · subst r
      exact Or.inl ⟨rfl,eq_angle hx (mul_left_cancel₀ h0 hi)⟩
    · subst r
      have hy : y z = -y w := mul_left_cancel₀ h0 (by linarith)
      exact Or.inr ⟨rfl,eq_angle (by rw [x_inv,hx]) (by rw [y_inv,hy])⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · rfl
    · exact raw_flip _ _
lemma root (u v : ℝ) (h : u^2 + v^2 ≤ 1) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ 2*u^2 ≤ 1+t ∧
      t*(1+t) - 2*u^2*t - v^2*(1+t) = 0 := by
  let p (t : ℝ) := t*(1+t) - 2*u^2*t - v^2*(1+t)
  let a := max 0 (2*u^2-1)
  have ha : a ≤ 1 := max_le zero_le_one (by nlinarith [sq_nonneg v])
  have h0 : p a ≤ 0 := by
    unfold p a
    rcases le_total 0 (2*u^2-1) with h'|h'
    · rw [max_eq_right h']
      nlinarith [mul_nonneg (sq_nonneg u) (sq_nonneg v)]
    · rw [max_eq_left h']
      nlinarith
  have h1 : 0 ≤ p 1 := by unfold p; nlinarith
  have hc : Continuous p := by unfold p; fun_prop
  obtain ⟨t,⟨hat,ht⟩,hpt⟩ := intermediate_value_Icc ha hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc (p a) (p 1) from ⟨h0,h1⟩)
  exact ⟨t,(le_max_left _ _).trans hat,ht,by linarith [(le_max_right _ _).trans hat],hpt⟩
lemma fold_onto : Surjective fold := by
  intro p
  obtain ⟨w,hw⟩ := p
  have hb := mem_closedBall_zero_iff.mp hw
  have hw' : w.re^2 + w.im^2 ≤ 1 := by rw [← sq]; nlinarith [norm_nonneg w]
  obtain ⟨t,ht,ht',hu,hp⟩ := root _ _ hw'
  let r := sqrt t
  have hr : r^2 = t := sq_sqrt ht
  have hr' : 0 ≤ r := sqrt_nonneg _
  let R : J := ⟨r,by linarith,by nlinarith⟩
  have hq := (scale_pos r).ne'
  let a := w.re / scale r
  have ha : scale r * a = w.re := mul_div_cancel₀ _ hq
  have ea : (1+t)*a^2 = 2*w.re^2 := by
    rw [← ha,mul_pow,scale_sq,hr]
    ring
  by_cases h0 : r = 0
  · have ht0 : t = 0 := by nlinarith
    have hi : w.im = 0 := by rw [ht0] at hp; nlinarith
    have hsq : 0 ≤ 1 - a^2 := by rw [ht0] at hu ea; nlinarith
    let z := angle a (sqrt (1-a^2)) (by rw [sq_sqrt hsq]; ring)
    exact ⟨(R,z),Subtype.ext (Complex.ext ha
      (show r * sqrt (1-a^2) = w.im by rw [h0,zero_mul,hi]))⟩
  · let b := w.im / r
    have hb' : r * b = w.im := mul_div_cancel₀ _ h0
    have eb : t*b^2 = w.im^2 := by rw [← hb',mul_pow,hr]
    have ht0 : t ≠ 0 := by nlinarith [sq_pos_of_ne_zero h0]
    have hc : a^2 + b^2 = 1 := by
      apply mul_left_cancel₀ (show t*(1+t) ≠ 0 from
        mul_ne_zero ht0 (by linarith))
      linear_combination t*ea + (1+t)*eb - hp
    exact ⟨(R,angle a b hc),Subtype.ext (Complex.ext ha hb')⟩
abbrev P := ℝ × ℝ
abbrev coord := Complex.equivRealProdCLM
def bar (z : S1) : S1 :=
  PiHandle.roundCircle.symm (PiHandle.roundCircle z)⁻¹
@[simp] lemma round_bar (z : S1) :
    PiHandle.roundCircle (bar z) = (PiHandle.roundCircle z)⁻¹ :=
  PiHandle.roundCircle.apply_symm_apply _
def neg (r : J) : J := ⟨-r.val,by constructor <;> linarith [r.property.1,r.property.2]⟩
lemma continuous_neg : Continuous neg := by unfold neg; fun_prop
def vec (z : Circle) := coord (z : ℂ)
lemma vec_ne (z : Circle) : vec z ≠ 0 := by
  intro h
  exact Circle.coe_ne_zero z (coord.injective (h.trans (map_zero coord).symm))
lemma vec_norm (z : Circle) : ‖vec z‖ ≠ 0 := norm_ne_zero_iff.mpr (vec_ne z)
def unit (z : Circle) : P := ‖vec z‖⁻¹ • vec z
lemma unit_cont : Continuous unit := by
  have hv : Continuous vec := by unfold vec; fun_prop
  exact (hv.norm.inv₀ vec_norm).smul hv
lemma unit_norm (z : Circle) : ‖unit z‖ = 1 := by
  rw [unit,norm_smul,norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (vec_norm z)]
lemma unit_inj : Injective unit := by
  intro z w h
  have eq : ‖vec z‖⁻¹ • (z : ℂ) = ‖vec w‖⁻¹ • (w : ℂ) := by
    apply coord.injective
    rw [map_smul,map_smul]
    exact h
  have he := congrArg norm eq
  simp only [norm_smul,Circle.norm_coe,mul_one,norm_of_nonneg (inv_nonneg.mpr
    (norm_nonneg _))] at he
  rw [he] at eq
  exact Circle.ext (smul_right_injective _ (inv_ne_zero (vec_norm w)) eq)
lemma unit_onto (v : P) (hv : ‖v‖ = 1) : ∃ z, unit z = v := by
  let w := coord.symm v
  have hw : w ≠ 0 := by
    intro h
    have he : v = 0 := by rw [← coord.apply_symm_apply v,show coord.symm v = 0 from h,map_zero]
    simp [he] at hv
  have hn := norm_ne_zero_iff.mpr hw
  let z : Circle := ⟨‖w‖⁻¹ • w,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ hn])⟩
  have e : vec z = ‖w‖⁻¹ • v := by
    change coord (‖w‖⁻¹ • coord.symm v) = _
    rw [map_smul,coord.apply_symm_apply]
  refine ⟨z,?_⟩
  rw [unit,e,norm_smul,norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    hv,mul_one,inv_inv,smul_inv_smul₀ hn]
lemma unit_inv (z : Circle) :
    unit z⁻¹ = ((unit z).1,-(unit z).2) := by
  have he : vec z⁻¹ = ((vec z).1,-(vec z).2) := by
    change (x z⁻¹,y z⁻¹) = (x z,-y z)
    rw [x_inv,y_inv]
  have hn : ‖vec z⁻¹‖ = ‖vec z‖ := by rw [he,Prod.norm_def,Prod.norm_def,norm_neg]
  unfold unit
  rw [hn,he]
  exact Prod.ext rfl (smul_neg _ _)
def plain (p : J × J) : P := (p.1.val,p.2.val)
lemma plain_inj : Injective plain :=
  fun _ _ h => Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
lemma plain_bound (p : J × J) : ‖plain p‖ ≤ 1 := by
  rw [Prod.norm_def,norm_eq_abs,norm_eq_abs]
  exact max_le (abs_le.mpr p.1.property) (abs_le.mpr p.2.property)
def cut (p : P) (h : ‖p‖ ≤ 1) : J × J :=
  (⟨p.1,abs_le.mp (by rw [← norm_eq_abs]; exact (norm_fst_le p).trans h)⟩,
   ⟨p.2,abs_le.mp (by rw [← norm_eq_abs]; exact (norm_snd_le p).trans h)⟩)
def pre (z : S1 × I) : P := z.2.val • unit (PiHandle.roundCircle z.1)
lemma pre_cont : Continuous pre :=
  continuous_snd.subtypeVal.smul (unit_cont.comp
    (PiHandle.roundCircle.continuous.comp continuous_fst))
lemma pre_norm (z : S1 × I) : ‖pre z‖ = z.2.val := by
  rw [pre,norm_smul,norm_of_nonneg z.2.property.1,unit_norm,mul_one]
def param : C(S1 × I,J × J) :=
  ⟨fun z => cut (pre z) ((pre_norm z).le.trans z.2.property.2),
    (pre_cont.fst.subtype_mk _).prodMk (pre_cont.snd.subtype_mk _)⟩
lemma param_eq (z w : S1 × I) :
    param z = param w ↔ Dual.standard.q z = Dual.standard.q w := by
  rcases z with ⟨z,r⟩
  rcases w with ⟨w,t⟩
  rw [Dual.standard.eq,← plain_inj.eq_iff]
  change pre (z,r) = pre (w,t) ↔ _
  constructor
  · intro he
    have h : r = t := Subtype.ext ((pre_norm (z,r)).symm.trans
      ((congrArg norm he).trans (pre_norm (w,t))))
    subst t
    refine ⟨rfl,or_iff_not_imp_left.mpr fun h0 => ?_⟩
    exact PiHandle.roundCircle.injective (unit_inj (smul_right_injective _
      (unitInterval.coe_ne_zero.mpr h0) he))
  · rintro ⟨rfl,rfl|rfl⟩
    · simp [pre]
    · rfl
lemma param_onto : Surjective param := by
  intro p
  let v := plain p
  by_cases hv : v = 0
  · refine ⟨(point,0),plain_inj ?_⟩
    change pre (point,0) = v
    simp [pre,hv]
  have hn := norm_ne_zero_iff.mpr hv
  obtain ⟨z,hz⟩ := unit_onto (‖v‖⁻¹ • v) (by
    rw [norm_smul,norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ hn])
  refine ⟨(PiHandle.roundCircle.symm z,⟨‖v‖,norm_nonneg _,plain_bound p⟩),plain_inj ?_⟩
  change ‖v‖ • unit (PiHandle.roundCircle (PiHandle.roundCircle.symm z)) = v
  rw [PiHandle.roundCircle.apply_symm_apply,hz,smul_inv_smul₀ hn]
lemma q_quot : IsQuotientMap Dual.standard.q :=
  .of_surjective_continuous Dual.standard.onto Dual.standard.q.continuous
lemma factors : FactorsThrough param Dual.standard.q :=
  fun z w h => (param_eq z w).mpr h
def squareMap : C(Disk,J × J) := q_quot.lift param factors
lemma squareMap_apply (z : S1 × I) : squareMap (Dual.standard.q z) = param z :=
  lift_apply q_quot param factors z
lemma squareMap_bij : Bijective squareMap := by
  constructor
  · intro a b
    obtain ⟨z,rfl⟩ := Dual.standard.onto a
    obtain ⟨w,rfl⟩ := Dual.standard.onto b
    rw [squareMap_apply,squareMap_apply,param_eq]
    exact id
  · intro p
    obtain ⟨z,rfl⟩ := param_onto p
    exact ⟨_,squareMap_apply z⟩
def square : Disk ≃ₜ J × J :=
  (Equiv.ofBijective squareMap squareMap_bij).toHomeomorphOfContinuousClosed
    squareMap.continuous squareMap.continuous.isClosedMap
lemma square_apply (z : S1 × I) :
    plain (square (Dual.standard.q z)) = pre z := congrArg plain (squareMap_apply z)
lemma square_bar (z : S1) (r : I) :
    square (Dual.standard.q (bar z,r)) =
    ((square (Dual.standard.q (z,r))).1, neg (square (Dual.standard.q (z,r))).2) := by
  apply plain_inj
  rw [square_apply]
  change pre (bar z,r) = ((plain (square (Dual.standard.q (z,r)))).1,
    -(plain (square (Dual.standard.q (z,r)))).2)
  rw [square_apply]
  simp [pre,unit_inv]
section
open Set
abbrev Solid := Face 1
def axes : Solid ≃ₜ J × J × Circle where
  toFun p := ((square p.1.2).1,(square p.1.2).2,PiHandle.roundCircle p.2)
  invFun p := ((0,square.symm (p.1,p.2.1)),PiHandle.roundCircle.symm p.2.2)
  left_inv := by
    rintro ⟨⟨i,d⟩,s⟩
    simp [Subsingleton.elim i 0]
  right_inv := by
    rintro ⟨u,r,z⟩
    simp
def proj : C(Solid,Ball) :=
  ⟨fun p => ((axes p).1,fold (axes p).2),by fun_prop⟩
def flip : C(Solid,Solid) :=
  ⟨fun p => axes.symm ((axes p).1,neg (axes p).2.1,(axes p).2.2⁻¹),
    axes.symm.continuous.comp (axes.continuous.fst.prodMk
      ((continuous_neg.comp axes.continuous.snd.fst).prodMk axes.continuous.snd.snd.inv))⟩
lemma proj_axes (u r : J) (z : Circle) :
    proj (axes.symm (u,r,z)) = (u,fold (r,z)) := by simp [proj]
lemma flip_axes (u r : J) (z : Circle) :
    flip (axes.symm (u,r,z)) = axes.symm (u,neg r,z⁻¹) := by simp [flip]
lemma onto : Surjective proj := by
  rintro ⟨u,w⟩
  obtain ⟨⟨r,z⟩,rfl⟩ := fold_onto w
  exact ⟨_,proj_axes u r z⟩
lemma quotient : IsQuotientMap proj := .of_surjective_continuous onto proj.continuous
lemma proj_eq (p q : Solid) : proj p = proj q ↔ p = q ∨ p = flip q := by
  obtain ⟨⟨u,r,z⟩,rfl⟩ := axes.symm.surjective p
  obtain ⟨⟨v,t,w⟩,rfl⟩ := axes.symm.surjective q
  rw [proj_axes,proj_axes,flip_axes,Prod.mk.injEq,axes.symm.injective.eq_iff,
    axes.symm.injective.eq_iff,Prod.mk.injEq,Prod.mk.injEq,Prod.mk.injEq,Prod.mk.injEq]
  have hf : fold (r,z) = fold (t,w) ↔
      (r = t ∧ z = w) ∨ (r = neg t ∧ z = w⁻¹) := by
    rw [← Subtype.val_injective.eq_iff]
    change raw r.val z = raw t.val w ↔ _
    rw [raw_eq]
    have h (u : J) : r.val = u.val ↔ r = u := Subtype.val_injective.eq_iff
    rw [h t,show r.val = -t.val ↔ r = neg t from h (neg t)]
  rw [hf,and_or_left]
@[simp] lemma proj_flip (p : Solid) : proj (flip p) = proj p := (proj_eq _ _).mpr (.inr rfl)
lemma fiber (p : Solid) : proj ⁻¹' {proj p} = {p,flip p} := by
  ext q
  exact proj_eq q p
def branch : Set Ball := {w | w.2.val.im = 0 ∧ 2*w.2.val.re^2 = 1}
lemma branch_closed : IsClosed branch :=
  (isClosed_eq (by fun_prop : Continuous (fun w : Ball => w.2.val.im)) continuous_const).inter
    (isClosed_eq (by fun_prop : Continuous (fun w : Ball => 2*w.2.val.re^2)) continuous_const)
lemma raw_branch (r : ℝ) (z : Circle) :
    (raw r z).im = 0 ∧ 2*(raw r z).re^2 = 1 ↔ r = 0 ∧ y z = 0 := by
  have h := invariant r z
  constructor
  · rintro ⟨hi,hr⟩
    rw [hi,hr] at h
    have e : r * y z = 0 := hi
    rcases mul_eq_zero.mp e with he|he
    · exact ⟨he,by nlinarith [circle z]⟩
    · exact ⟨by nlinarith [circle z],he⟩
  · rintro ⟨rfl,hz⟩
    have hi : (raw 0 z).im = 0 := zero_mul _
    rw [hi] at h
    exact ⟨hi,by nlinarith [circle z]⟩
lemma branch_iff (p : Solid) : proj p ∈ branch ↔ p = flip p := by
  obtain ⟨⟨u,r,z⟩,rfl⟩ := axes.symm.surjective p
  rw [proj_axes,flip_axes,axes.symm.injective.eq_iff,Prod.mk.injEq,Prod.mk.injEq,eq_self,true_and]
  change (raw r.val z).im = 0 ∧ 2*(raw r.val z).re^2 = 1 ↔ _
  rw [raw_branch]
  constructor
  · rintro ⟨hr,hz⟩
    exact ⟨Subtype.ext (show r.val = -r.val by linarith),eq_angle (x_inv z).symm
      (by rw [y_inv,hz,_root_.neg_zero])⟩
  · rintro ⟨hr,hz⟩
    have a : r.val = -r.val := congrArg Subtype.val hr
    have b : y z = -y z := (congrArg y hz).trans (y_inv _)
    exact ⟨by linarith,by linarith⟩
def foot (v : Bool) : PlaneDisk := by
  let a := if v then scale 0 else -scale 0
  refine ⟨⟨a,0⟩,mem_closedBall_zero_iff.mpr ?_⟩
  have h : ‖(⟨a,0⟩ : ℂ)‖^2 = 1/2 := by
    rw [sq]
    change a^2 + (0:ℝ)^2 = _
    unfold a
    split <;> nlinarith [scale_sq 0]
  nlinarith
lemma distinct : foot false ≠ foot true := by
  intro eq
  have e : -scale 0 = scale 0 := congrArg (fun p : PlaneDisk => p.val.re) eq
  linarith [scale_pos 0]
lemma straight (p : Ball) : p ∈ branch ↔ p.2 = foot false ∨ p.2 = foot true := by
  constructor
  · rintro ⟨hi,hr⟩
    have h : p.2.val.re^2 = scale 0 ^ 2 := by linarith [scale_sq 0]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
    · exact Or.inr (Subtype.ext (Complex.ext h hi))
    · exact Or.inl (Subtype.ext (Complex.ext h hi))
  · rintro (h|h) <;> change p.2.val.im = 0 ∧ 2*p.2.val.re^2 = 1 <;> rw [h]
    · exact ⟨rfl,show 2*(-scale 0)^2 = 1 by nlinarith [scale_sq 0]⟩
    · exact ⟨rfl,show 2*(scale 0)^2 = 1 by nlinarith [scale_sq 0]⟩
lemma regular_degree (w : Ball) (hw : w ∉ branch) : card (proj ⁻¹' {w}) = 2 := by
  obtain ⟨p,rfl⟩ := onto w
  rw [fiber,Nat.card_coe_set_eq]
  exact ncard_pair (fun he => hw ((branch_iff p).mpr he))
lemma open_proj : IsOpenMap proj := by
  intro U hU
  apply quotient.isCoinducing.isOpen_preimage.mp
  have e : proj ⁻¹' (proj '' U) = U ∪ flip ⁻¹' U := by
    ext p
    constructor
    · rintro ⟨q,hq,he⟩
      rcases (proj_eq q p).mp he with rfl|rfl
      · exact Or.inl hq
      · exact Or.inr hq
    · rintro (hp|hp)
      · exact ⟨_,hp,rfl⟩
      · exact ⟨_,hp,proj_flip p⟩
  rw [e]
  exact hU.union (hU.preimage flip.continuous)
lemma local_proj : IsLocalHomeomorphOn proj (proj ⁻¹' branchᶜ) := by
  intro p hp
  have : Nonempty Solid := ⟨p⟩
  have hn : p ≠ flip p := fun he => hp ((branch_iff p).mpr he)
  obtain ⟨U,V,hu,hv,hp',hf,hd⟩ := t2_separation hn
  let D := U ∩ flip ⁻¹' V
  have ho := hu.inter (hv.preimage flip.continuous)
  have hi : InjOn proj D := by
    intro a ha b hb he
    exact ((proj_eq a b).mp he).resolve_right fun eq =>
      disjoint_left.mp hd ha.1 (eq.symm ▸ (show flip b ∈ V from hb.2))
  exact ⟨OpenPartialHomeomorph.ofContinuousOpen (hi.toPartialEquiv proj D)
    proj.continuous.continuousOn open_proj ho,⟨hp',hf⟩,rfl⟩
lemma regular_cover : IsCoveringMapOn proj branchᶜ := by
  apply proj.continuous.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn _ local_proj
  intro w _
  obtain ⟨p,rfl⟩ := onto w
  rw [fiber]
  exact (finite_singleton _).insert _
abbrev Torus := S1 × S1
def rim : C(Torus,Solid) := ⟨fun z => ((0,Dual.standard.q (z.1,1)),z.2),by fun_prop⟩
def boundary : C(Torus,Ball) := proj.comp rim
def reflect (z : Torus) := (bar z.1,bar z.2)
lemma rim_inj : Injective rim := by
  rintro ⟨s,t⟩ ⟨s',t'⟩ h
  exact Prod.ext (((Dual.standard.eq s 1 s' 1).mp
    (congrArg (fun z : Solid => z.1.2) h)).2.resolve_left one_ne_zero)
    (congrArg (fun z : Solid => z.2) h)
lemma rim_flip (z : Torus) : rim (reflect z) = flip (rim z) := by
  apply axes.injective
  rw [show axes (flip (rim z)) =
    ((axes (rim z)).1,neg (axes (rim z)).2.1,(axes (rim z)).2.2⁻¹) from
    axes.apply_symm_apply _]
  change ((square (Dual.standard.q (bar z.1,1))).1,(square (Dual.standard.q (bar z.1,1))).2,
    PiHandle.roundCircle (bar z.2)) = _
  rw [square_bar,round_bar]
  rfl
lemma boundary_eq (z w : Torus) :
    boundary z = boundary w ↔ z = w ∨ z = reflect w := by
  change proj (rim z) = proj (rim w) ↔ _
  rw [proj_eq,← rim_flip,rim_inj.eq_iff,rim_inj.eq_iff]
lemma branched_rim (z : Torus) :
    boundary z ∈ branch ↔ z = reflect z := by
  change proj (rim z) ∈ branch ↔ _
  rw [branch_iff,← rim_flip,rim_inj.eq_iff]
lemma abs_one (r : J) : |r.val| = 1 ↔ r.val^2 = 1 := by
  rw [← sq_abs]
  exact ⟨fun h => by rw [h,one_pow],fun h =>
    (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [h,one_pow])⟩
lemma edge (r : J) (z : Circle) : ‖(fold (r,z)).val‖ = 1 ↔ |r.val| = 1 := by
  change ‖raw r.val z‖ = 1 ↔ _
  rw [abs_one]
  have h : 1 - ‖raw r.val z‖^2 = (1-r.val^2) * (1+y z ^ 2) / 2 := by
    rw [norm_raw]
    linear_combination -(1+r.val^2)/2 * circle z
  constructor
  · intro hn
    rw [hn] at h
    have he : (1-r.val^2) * (1+y z^2) = 0 := by linarith
    have := (mul_eq_zero.mp he).resolve_right (by positivity)
    linarith
  · intro hr
    rw [hr] at h
    nlinarith [norm_nonneg (raw r.val z)]
def wall : Set Ball := {w | |w.1.val| = 1 ∨ ‖w.2.val‖ = 1}
lemma wall_closed : IsClosed wall :=
  (isClosed_eq (by fun_prop : Continuous (fun w : Ball => |w.1.val|)) continuous_const).union
    (isClosed_eq (by fun_prop : Continuous (fun w : Ball => ‖w.2.val‖)) continuous_const)
lemma square_edge (d : Disk) : ‖plain (square d)‖ = 1 ↔
    |(square d).1.val| = 1 ∨ |(square d).2.val| = 1 := by
  rw [Prod.norm_def,norm_eq_abs,norm_eq_abs]
  have ha : |(square d).1.val| ≤ 1 := abs_le.mpr (square d).1.property
  have hb : |(square d).2.val| ≤ 1 := abs_le.mpr (square d).2.property
  change max |(square d).1.val| |(square d).2.val| = 1 ↔ _
  constructor
  · intro he
    rcases le_total |(square d).1.val| |(square d).2.val| with h|h
    · exact Or.inr ((max_eq_right h).symm.trans he)
    · exact Or.inl ((max_eq_left h).symm.trans he)
  · rintro (h|h)
    · rw [h,max_eq_left hb]
    · rw [h,max_eq_right ha]
lemma polar_wall (s t : S1) (r : I) :
    proj ((0,Dual.standard.q (s,r)),t) ∈ wall ↔ r = 1 := by
  let d := Dual.standard.q (s,r)
  change |(square d).1.val| = 1 ∨
    ‖(fold ((square d).2,PiHandle.roundCircle t)).val‖ = 1 ↔ _
  rw [edge,← square_edge]
  unfold d
  rw [square_apply,pre_norm]
  exact Subtype.val_injective.eq_iff (a := r) (b := (1:I))
lemma wall_preim : proj ⁻¹' wall = range rim := by
  ext p
  constructor
  · rcases p with ⟨⟨i,d⟩,t⟩
    obtain ⟨⟨s,r⟩,rfl⟩ := Dual.standard.onto d
    rw [Subsingleton.elim i 0]
    intro h
    have hr := (polar_wall s t r).mp h
    exact ⟨(s,t),by rw [hr]; rfl⟩
  · rintro ⟨⟨s,t⟩,rfl⟩
    exact (polar_wall s t 1).mpr rfl
def mark : C(Torus,wall) := by
  have h (z : Torus) : boundary z ∈ wall := (polar_wall z.1 z.2 1).mpr rfl
  exact ⟨fun z => ⟨boundary z,h z⟩,boundary.continuous.subtype_mk _⟩
lemma mark_onto : Surjective mark := by
  rintro ⟨w,hw⟩
  obtain ⟨p,rfl⟩ := onto w
  have hp : p ∈ proj ⁻¹' wall := hw
  rw [wall_preim] at hp
  obtain ⟨z,rfl⟩ := hp
  exact ⟨z,rfl⟩
lemma mark_quot : IsQuotientMap mark :=
  .of_surjective_continuous mark_onto mark.continuous
lemma mark_eq (z w : Torus) : mark z = mark w ↔ z = w ∨ z = reflect w :=
  Subtype.val_injective.eq_iff.symm.trans (boundary_eq z w)
def switched : C(Torus,wall) := ⟨fun z => mark z.swap,mark.continuous.comp continuous_swap⟩
lemma switch_factors : FactorsThrough switched mark := by
  intro z w h
  apply (mark_eq z.swap w.swap).mpr
  rcases (mark_eq z w).mp h with h|h
  · exact Or.inl (congrArg Prod.swap h)
  · exact Or.inr (congrArg Prod.swap h)
def descend := mark_quot.lift switched switch_factors
lemma descend_mark (z : Torus) : descend (mark z) = mark z.swap :=
  lift_apply mark_quot switched switch_factors z
lemma descend_twice (w : wall) : descend (descend w) = w := by
  obtain ⟨z,rfl⟩ := mark_onto w
  rw [descend_mark,descend_mark,Prod.swap_swap]
def rotate : wall ≃ₜ wall where
  toFun := descend
  invFun := descend
  left_inv := descend_twice
  right_inv := descend_twice
lemma rotate_mark (z : Torus) : rotate (mark z) = mark z.swap := descend_mark z
lemma rotate_twice (w : wall) : rotate (rotate w) = w := descend_twice w
abbrev Space := ℝ × ℂ
def val (p : Ball) : Space := (p.1.val,p.2.val)
lemma val_inj : Injective val := fun _ _ h =>
  Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
lemma val_bound (p : Ball) : ‖val p‖ ≤ 1 := by
  rw [Prod.norm_def,norm_eq_abs]
  exact max_le (abs_le.mpr p.1.property) (mem_closedBall_zero_iff.mp p.2.property)
def pack (w : Space) (h : ‖w‖ ≤ 1) : Ball :=
  (⟨w.1,abs_le.mp (by rw [← norm_eq_abs]; exact (norm_fst_le w).trans h)⟩,
   ⟨w.2,mem_closedBall_zero_iff.mpr ((norm_snd_le w).trans h)⟩)
lemma onWall (p : Ball) : ‖val p‖ = 1 ↔ p ∈ wall := by
  rw [Prod.norm_def,norm_eq_abs]
  have ha : |p.1.val| ≤ 1 := abs_le.mpr p.1.property
  have hb : ‖p.2.val‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.property
  change max |p.1.val| ‖p.2.val‖ = 1 ↔ _
  constructor
  · intro h
    rcases le_total |p.1.val| ‖p.2.val‖ with he|he
    · exact Or.inr ((max_eq_right he).symm.trans h)
    · exact Or.inl ((max_eq_left he).symm.trans h)
  · rintro (h|h)
    · rw [h,max_eq_left hb]
    · rw [h,max_eq_right ha]
lemma wall_norm (w : wall) : ‖val w.val‖ = 1 := (onWall w.val).mpr w.property
lemma cone_norm (w : wall) (r : I) : ‖r.val • val w.val‖ = r.val := by
  rw [norm_smul,norm_of_nonneg r.property.1,wall_norm,mul_one]
def cone : C(↥wall × I,Ball) :=
  ⟨fun p => pack (p.2.val • val p.1.val) ((cone_norm _ _).le.trans p.2.property.2),
    by unfold pack val; fun_prop⟩
lemma end_cone (w : wall) : cone (w,1) = w.val :=
  val_inj (one_smul ℝ _)
lemma cone_eq (w z : wall) (r t : I) :
    cone (w,r) = cone (z,t) ↔ r = t ∧ (r = 0 ∨ w = z) := by
  rw [← val_inj.eq_iff]
  change r.val • val w.val = t.val • val z.val ↔ _
  constructor
  · intro h
    have he : r = t := Subtype.ext ((cone_norm w r).symm.trans
      ((congrArg norm h).trans (cone_norm z t)))
    subst t
    refine ⟨rfl,or_iff_not_imp_left.mpr fun h0 => ?_⟩
    exact Subtype.ext (val_inj (smul_right_injective _
      (unitInterval.coe_ne_zero.mpr h0) h))
  · rintro ⟨rfl,rfl|rfl⟩
    · simp
    · rfl
lemma cone_onto : Surjective cone := by
  intro p
  by_cases hp : val p = 0
  · refine ⟨(mark (point,point),0), val_inj ?_⟩
    exact (zero_smul ℝ _).trans hp.symm
  have hn := norm_ne_zero_iff.mpr hp
  have hu : ‖‖val p‖⁻¹ • val p‖ = 1 := by
    rw [norm_smul,norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ hn]
  let q := pack _ hu.le
  let z : wall := ⟨q,(onWall q).mp hu⟩
  exact ⟨(z,⟨‖val p‖,norm_nonneg _,val_bound p⟩),val_inj (smul_inv_smul₀ hn _)⟩
instance wallCompact : CompactSpace ↥wall := isCompact_iff_compactSpace.mp wall_closed.isCompact
lemma cone_quot : IsQuotientMap cone := .of_surjective_continuous cone_onto cone.continuous
def coneSwitch : C(↥wall × I,Ball) :=
  ⟨fun z => cone (rotate z.1,z.2),by fun_prop⟩
lemma cone_factors : FactorsThrough coneSwitch cone := by
  rintro ⟨w,r⟩ ⟨z,t⟩ h
  obtain ⟨he,h'⟩ := (cone_eq w z r t).mp h
  exact (cone_eq (rotate w) (rotate z) r t).mpr ⟨he,h'.imp_right (congrArg rotate)⟩
def extend := cone_quot.lift coneSwitch cone_factors
lemma extend_cone (w : wall) (r : I) : extend (cone (w,r)) = cone (rotate w,r) :=
  lift_apply cone_quot coneSwitch cone_factors (w,r)
lemma extend_twice (p : Ball) : extend (extend p) = p := by
  obtain ⟨⟨w,r⟩,rfl⟩ := cone_onto p
  rw [extend_cone,extend_cone,rotate_twice]
def turn : Ball ≃ₜ Ball where
  toFun := extend
  invFun := extend
  left_inv := extend_twice
  right_inv := extend_twice
@[simp] lemma turn_twice (p : Ball) : turn (turn p) = p := extend_twice p
lemma turn_wall (w : wall) : turn w.val = (rotate w).val := by
  change extend w.val = _
  rw [← end_cone w,extend_cone,end_cone]
lemma turn_boundary (z : Torus) : turn (boundary z) = boundary z.swap :=
  (turn_wall (mark z)).trans (congrArg Subtype.val (rotate_mark z))
lemma turn_wall_iff (p : Ball) : turn p ∈ wall ↔ p ∈ wall := by
  have ht (q : Ball) (hq : q ∈ wall) : turn q ∈ wall :=
    (turn_wall ⟨q,hq⟩).symm ▸ (rotate ⟨q,hq⟩).property
  exact ⟨fun h => by simpa using ht _ h,ht p⟩
def other : Set Ball := turn '' branch
end
end Pillow
namespace MatchBoundary
open Chiral LensTower SphereBand
variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
def fibres (p : C(X,B)) (D : Set B) (b : D) :
    ↥(cut p D ⁻¹' {b}) ≃ ↥(p ⁻¹' {b.val}) where
  toFun x := ⟨x.val.val,congrArg Subtype.val
    (show cut p D x.val = b from x.property)⟩
  invFun x := ⟨⟨x.val,show p x.val ∈ D from
    (show p x.val = b.val from x.property).symm ▸ b.property⟩,Subtype.ext x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
lemma restrDouble (p : C(L9,Space)) (K : Set Space) (hp : IsDouble K p)
    (D : Set Space) (U : Set ↥D) (hu : ∀ b : D, b ∈ U ↔ b.val ∉ K)
    (paths : PathConnectedSpace ↥(cut p D ⁻¹' U))
    (localPaths : LocallyPathConnectedSpace ↥(cut p D ⁻¹' U)) :
    Double (cut p D) U := by
  obtain ⟨hq,_,hc,h1,h2,_⟩ := hp
  refine ⟨?_,?_,?_,?_,paths,localPaths⟩
  · intro b
    obtain ⟨x,hx⟩ := hq.surjective b.val
    exact ⟨⟨x,show p x ∈ D by rw [hx]; exact b.property⟩,Subtype.ext hx⟩
  · intro b hb x y he he'
    have hk : b.val ∈ K := by by_contra hn; exact hb ((hu b).mpr hn)
    have h := (Nat.card_eq_one_iff_unique.mp (h1 b.val hk)).1
    have hxy := h.elim (fibres p D b ⟨x,he⟩) (fibres p D b ⟨y,he'⟩)
    have heq := congrArg Subtype.val hxy
    exact Subtype.ext heq
  · exact IsCoveringMapOn.isCoveringMap_restrictPreimage U
      ((hc.restrictPreimage D).mono fun b h ↦ (hu b).mp h)
  · intro b
    exact (card_congr (fibres (cut p D) U b)).trans
      ((card_congr (fibres p D b.val)).trans (h2 _ ((hu b.val).mp b.property)))
end MatchBoundary
namespace Pillow
open CapHomology.RealHandle
section
open Set MatchBoundary
lemma escape {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] [PathConnectedSpace Y] (P : X → Prop) (Q : Y → Prop)
    (a : X) (b : Y) (ha : ¬ P a) (hb : ¬ Q b) (U : Set (X × Y))
    (hu : ∀ s t, (s,t) ∈ U ↔ ¬ (P s ∧ Q t)) : PathConnectedSpace ↥U := by
  apply isPathConnected_iff_pathConnectedSpace.mp
  have hor (x y : X) (z : Y) (hz : ¬ Q z) : JoinedIn U (x,z) (y,z) := by
    let p := somePath x y
    exact ⟨p.map (continuous_id.prodMk (continuous_const (y := z))),
      fun s => (hu (p s) z).mpr fun h => hz h.2⟩
  have ver (x : X) (hx : ¬ P x) (y z : Y) : JoinedIn U (x,y) (x,z) := by
    let p := somePath y z
    exact ⟨p.map ((continuous_const (y := x)).prodMk continuous_id),
      fun s => (hu x (p s)).mpr fun h => hx h.1⟩
  refine ⟨(a,b),(hu _ _).mpr (fun h => ha h.1),?_⟩
  rintro ⟨s,t⟩ h
  by_cases hp : P s
  · have hq : ¬ Q t := fun hq => (hu _ _).mp h ⟨hp,hq⟩
    exact (ver a ha b t).trans (hor a s t hq)
  · exact (hor a s b hb).trans (ver s hp b t)
def regularAngle : S1 := PiHandle.roundCircle.symm (angle 0 1 (by norm_num))
lemma regular_y : y (PiHandle.roundCircle regularAngle) = 1 := by
  rw [regularAngle,PiHandle.roundCircle.apply_symm_apply]
  rfl
lemma regular_bar : regularAngle ≠ bar regularAngle := by
  intro h
  have he := congrArg (fun z => y (PiHandle.roundCircle z)) h
  norm_num [regular_y] at he
lemma boundaryPaths : PathConnectedSpace ↥(boundary ⁻¹' branchᶜ) := by
  have := CapHomology.Mesh.connectedCircle
  apply escape (fun s => s = bar s) (fun t => t = bar t)
    regularAngle regularAngle regular_bar regular_bar
  intro s t
  change boundary (s,t) ∉ branch ↔ _
  rw [branched_rim]
  simp [reflect]
lemma regularPaths : PathConnectedSpace ↥(proj ⁻¹' branchᶜ) := by
  have := CapHomology.Mesh.connectedCircle
  have : PathConnectedSpace Disk := by
    have := contractDisk
    infer_instance
  let u : J := ⟨1,by norm_num,le_rfl⟩
  apply escape (fun d : Fin 1 × Disk => (square d.2).2.val = 0)
    (fun s => y (PiHandle.roundCircle s) = 0)
    (0,square.symm (u,u)) regularAngle
    (by rw [square.apply_symm_apply]; exact one_ne_zero) (by rw [regular_y]; exact one_ne_zero)
  intro d z
  exact not_congr (raw_branch (square d.2).2.val (PiHandle.roundCircle z))
lemma localPaths : LocallyPathConnectedSpace ↥(proj ⁻¹' branchᶜ) := by
  let _ : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1+1) := ⟨by simp⟩
  let := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) S1
  let : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  exact (branch_closed.isOpen_compl.preimage proj.continuous).locallyPathConnectedSpace
lemma single {w : Ball} (hw : w ∈ branch) {p q : Solid} (hp : proj p = w)
    (hq : proj q = w) : p = q := by
  rcases (proj_eq p q).mp (hp.trans hq.symm) with h|h
  · exact h
  · exact h.trans ((branch_iff q).mp (hq.symm ▸ hw)).symm
lemma double : Double proj branchᶜ := by
  refine ⟨onto,fun _ h _ _ => single (not_not.mp h),regular_cover.isCoveringMap_restrictPreimage,
    ?_,regularPaths,localPaths⟩
  intro b
  exact (card_congr (fibres proj branchᶜ b)).trans (regular_degree _ b.property)
end
section
open Set
def sign (b : Bool) : J :=
  if b then ⟨1,by norm_num,le_rfl⟩ else ⟨-1,le_rfl,by norm_num⟩
lemma sign_abs (b : Bool) : |(sign b).val| = 1 := by cases b <;> norm_num [sign]
def tip (b : Bool) : S1 :=
  PiHandle.roundCircle.symm (angle (sign b).val 0
    (by rw [(abs_one _).mp (sign_abs b)]; norm_num))
lemma tip_x (b : Bool) : x (PiHandle.roundCircle (tip b)) = (sign b).val := by
  rw [tip,PiHandle.roundCircle.apply_symm_apply]
  rfl
lemma tip_y (b : Bool) : y (PiHandle.roundCircle (tip b)) = 0 := by
  rw [tip,PiHandle.roundCircle.apply_symm_apply]
  rfl
def middle : J := ⟨0,by norm_num,by norm_num⟩
lemma tip_square (b : Bool) :
    square (Dual.standard.q (tip b,1)) = (sign b,middle) := by
  apply plain_inj
  rw [square_apply]
  change (1 : ℝ) • unit (PiHandle.roundCircle (tip b)) = ((sign b).val,0)
  have he : vec (PiHandle.roundCircle (tip b)) = ((sign b).val,0) :=
    Prod.ext (tip_x b) (tip_y b)
  rw [one_smul,unit,he,Prod.norm_def]
  simp [sign_abs,norm_eq_abs]
lemma tip_fold (b : Bool) : fold (middle,PiHandle.roundCircle (tip b)) = foot b := by
  apply Subtype.ext
  apply Complex.ext
  · change scale 0 * x (PiHandle.roundCircle (tip b)) =
      if b then scale 0 else -scale 0
    rw [tip_x]
    cases b <;> simp [sign]
  · exact zero_mul _
def corner (a b : Bool) : Ball := (sign a,foot b)
lemma mark_tip (a b : Bool) : boundary (tip a,tip b) = corner a b := by
  change ((square (Dual.standard.q (tip a,1))).1,fold
    ((square (Dual.standard.q (tip a,1))).2, PiHandle.roundCircle (tip b))) = _
  rw [tip_square]
  exact Prod.ext rfl (tip_fold b)
lemma turn_corner (a b : Bool) : turn (corner a b) = corner b a := by
  rw [← mark_tip,turn_boundary]
  exact mark_tip b a
def line (b : Bool) : C(J,Ball) := ⟨fun u => (u,foot b),continuous_id.prodMk continuous_const⟩
def crossing (a : Bool) : C(J,Ball) :=
  ⟨fun v => turn (line a v),turn.continuous.comp (line a).continuous⟩
lemma crossing_end (a b : Bool) : crossing a (sign b) = corner a b := turn_corner b a
lemma line_union : branch = range (line false) ∪ range (line true) := by
  ext w
  rw [straight]
  constructor
  · rintro (h|h)
    · exact Or.inl ⟨w.1,Prod.ext rfl h.symm⟩
    · exact Or.inr ⟨w.1,Prod.ext rfl h.symm⟩
  · rintro (⟨u,rfl⟩|⟨u,rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr rfl
lemma crossing_union : other = range (crossing false) ∪ range (crossing true) := by
  rw [other,line_union,image_union,← range_comp,← range_comp]
  rfl
lemma wall_line (b : Bool) (u : J) : line b u ∈ wall ↔ |u.val| = 1 := by
  have h : ‖(foot b).val‖ ≠ 1 := by
    rw [← tip_fold,ne_eq,edge]
    change |(0:ℝ)| ≠ 1
    norm_num
  exact or_iff_left h
end
section
open CapHomology.RealHandle.Ordinary
def asCore : ↥PlaneDisk ≃ₜ ↥Core :=
  Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype (fun z => by
    change z ∈ PlaneDisk ↔ Complex.orthonormalBasisOneI.repr z ∈ Core
    rw [PlaneDisk,Core,mem_closedBall_zero_iff,mem_closedBall_zero_iff,
      Complex.orthonormalBasisOneI.repr.norm_map])
def cart : ↥PlaneDisk ≃ₜ J × J :=
  asCore.trans (Dual.diskSquare.some.trans square)
lemma cart_polar (z : S1) (r : I) :
    plain (cart (asCore.symm (polar z r))) = pre (z,r) := by
  change plain (square (Dual.diskSquare.some (asCore (asCore.symm (polar z r))))) = _
  rw [asCore.apply_symm_apply]
  exact square_apply (z,r)
lemma cart_norm (w : PlaneDisk) : ‖plain (cart w)‖ = ‖w.val‖ := by
  obtain ⟨p,rfl⟩ := asCore.symm.surjective w
  obtain ⟨z,r,rfl⟩ := polar_onto p
  rw [cart_polar,pre_norm]
  change r.val = ‖Complex.orthonormalBasisOneI.repr.symm (polar z r).val‖
  rw [Complex.orthonormalBasisOneI.repr.symm.norm_map,norm_polar]
abbrev c := scale 0
lemma c_pos : 0 < c := scale_pos 0
lemma c_lt : c < 1 := by unfold c; nlinarith [scale_sq 0]
def cRadius : I := ⟨c,c_pos.le,c_lt.le⟩
lemma tip_unit (b : Bool) : unit (PiHandle.roundCircle (tip b)) = ((sign b).val,0) := by
  have h := square_apply (tip b,1)
  rw [tip_square] at h
  change ((sign b).val,(0:ℝ)) = (1:ℝ) • unit (PiHandle.roundCircle (tip b)) at h
  rwa [one_smul,eq_comm] at h
lemma foot_polar (b : Bool) : asCore.symm (polar (tip b) cRadius) = foot b := by
  apply Subtype.ext
  change Complex.orthonormalBasisOneI.repr.symm (c • (tip b).val) = _
  rw [map_smul]
  change c • (PiHandle.roundCircle (tip b) : ℂ) = _
  apply Complex.ext
  · rw [Complex.smul_re,smul_eq_mul]
    change c * x (PiHandle.roundCircle (tip b)) = if b then c else -c
    rw [tip_x]
    cases b <;> simp [sign]
  · rw [Complex.smul_im,smul_eq_mul]
    change c * y (PiHandle.roundCircle (tip b)) = 0
    rw [tip_y,mul_zero]
lemma cart_foot (b : Bool) : plain (cart (foot b)) = (c * (sign b).val,0) := by
  rw [← foot_polar,cart_polar]
  change c • unit (PiHandle.roundCircle (tip b)) = _
  rw [tip_unit]
  exact Prod.ext rfl (mul_zero _)
end
section
open Set
def half (i : Bool) : Set Ball :=
  if i then {p | 0 < (cart p.2).1.val} else {p | (cart p.2).1.val < 0}
lemma half_open (i : Bool) : IsOpen (half i) := by
  cases i
  · exact isOpen_lt (by fun_prop : Continuous (fun p : Ball => (cart p.2).1.val)) continuous_const
  · exact isOpen_lt continuous_const (by fun_prop : Continuous (fun p : Ball => (cart p.2).1.val))
lemma half_mem (i : Bool) : (middle,foot i) ∈ half i := by
  have h : (cart (foot i)).1.val = c * (sign i).val := congrArg Prod.fst (cart_foot i)
  cases i <;> simp [half,h,sign,c_pos]
lemma regularLocal : LocallyPathConnectedSpace ↥(branchᶜ : Set Ball) := by
  have : LocallyPathConnectedSpace ↥J :=
    (convex_Icc (-1 : ℝ) 1).locallyPathConnectedSpace
  have : LocallyPathConnectedSpace ↥PlaneDisk :=
    (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  exact branch_closed.isOpen_compl.locallyPathConnectedSpace
namespace Slits
abbrev R := ↥(branchᶜ : Set Ball)
def h (p : R) : ℝ := (cart p.val.2).1.val
def v (p : R) : ℝ := (cart p.val.2).2.val
def away (r : ℝ) : Prop := r ≠ -c ∧ r ≠ c
def side (i : Bool) (y : ℝ) : Prop := if i then 0 < y else y < 0
def U (i : Bool) : Set R := {p | away (h p) ∨ side i (v p)}
lemma coord (p : Ball) :
    p ∈ branch ↔ ((cart p.2).1.val = -c ∨ (cart p.2).1.val = c) ∧
      (cart p.2).2.val = 0 := by
  rw [straight,← cart.injective.eq_iff,← cart.injective.eq_iff (a := p.2) (b := foot true)]
  rw [← plain_inj.eq_iff,← plain_inj.eq_iff (a := cart p.2) (b := cart (foot true)),
    cart_foot,cart_foot]
  simp [plain,sign,or_and_right]
lemma openU (i : Bool) : IsOpen (U i) := by
  have hh : Continuous h := by unfold h; fun_prop
  have hv : Continuous v := by unfold v; fun_prop
  have ha : IsOpen {p : R | away (h p)} :=
    (isOpen_ne_fun hh continuous_const).inter (isOpen_ne_fun hh continuous_const)
  cases i
  · exact ha.union (isOpen_lt hv continuous_const)
  · exact ha.union (isOpen_lt (continuous_const (y := (0 : ℝ))) hv)
lemma both (p : R) : p ∈ U false ∨ p ∈ U true := by
  have hp : ¬ ((h p = -c ∨ h p = c) ∧ v p = 0) := fun e => p.property ((coord _).mpr e)
  rcases lt_trichotomy (v p) 0 with he|he|he
  · exact Or.inl (Or.inr he)
  · exact Or.inl (Or.inl ⟨fun h' => hp ⟨Or.inl h',he⟩,fun h' => hp ⟨Or.inr h',he⟩⟩)
  · exact Or.inr (Or.inr he)
lemma overlap (p : R) : p ∈ U false ∩ U true ↔ away (h p) := by
  change (away (h p) ∨ v p < 0) ∧ (away (h p) ∨ 0 < v p) ↔ _
  constructor
  · intro e
    by_contra ha
    exact (e.1.resolve_left ha).not_ge (e.2.resolve_left ha).le
  · exact fun ha => ⟨Or.inl ha,Or.inl ha⟩
def pt (u x y : J) (hc : away x.val ∨ y.val ≠ 0) : R := by
  refine ⟨(u,cart.symm (x,y)),?_⟩
  change (u,cart.symm (x,y)) ∉ branch
  rw [coord]
  simp only [cart.apply_symm_apply]
  unfold away at hc
  tauto
def lift (i : Bool) (u x y : J) (hc : away x.val ∨ side i y.val) : U i := by
  have hn : away x.val ∨ y.val ≠ 0 := hc.imp_right fun h' => by
    cases i
    · exact (show y.val < 0 from h').ne
    · exact (show 0 < y.val from h').ne'
  refine ⟨pt u x y hn,?_⟩
  change away (cart (cart.symm (x,y))).1.val ∨ side i (cart (cart.symm (x,y))).2.val
  rw [cart.apply_symm_apply]
  exact hc
def level (i : Bool) (t : I) (y : J) : J := by
  refine ⟨(1-t.val)*(sign i).val + t.val*y.val, ?_⟩
  exact convex_Icc (-1:ℝ) 1 (sign i).property y.property
    (sub_nonneg.mpr t.property.2) t.property.1 (by ring)
lemma level_side (i : Bool) (t : I) (y : J) (hy : side i y.val) :
    side i (level i t y).val := by
  rcases lt_or_eq_of_le t.property.2 with ht|ht
  · cases i
    · change y.val < 0 at hy
      change (1-t.val)*(-1) + t.val*y.val < 0
      linarith [mul_nonpos_of_nonneg_of_nonpos t.property.1 hy.le]
    · change 0 < y.val at hy
      change 0 < (1-t.val)*1 + t.val*y.val
      linarith [mul_nonneg t.property.1 hy.le]
  · have he : level i t y = y := Subtype.ext (by simp [level,ht])
    rwa [he]
def dropY (i : Bool) : C(↥(U i),J × J) :=
  ⟨fun p => (p.val.val.1,(cart p.val.val.2).1),by fun_prop⟩
def face (i : Bool) : C(J × J,↥(U i)) :=
  ⟨fun p => lift i p.1 p.2 (sign i) (Or.inr (by cases i <;> norm_num [sign,side])),
    by
      apply subtype_mk
      apply subtype_mk
      change Continuous (fun p : J × J => (p.1,cart.symm (p.2,sign i)))
      fun_prop⟩
def move (i : Bool) : C(I × ↥(U i),↥(U i)) :=
  ⟨fun p => lift i p.2.val.val.1 (cart p.2.val.val.2).1
      (level i p.1 (cart p.2.val.val.2).2)
      (Or.imp_right (level_side i p.1 (cart p.2.val.val.2).2) p.2.property),
    by
      apply subtype_mk
      apply subtype_mk
      change Continuous (fun p : I × ↥(U i) => (p.2.val.val.1,cart.symm
        ((cart p.2.val.val.2).1,level i p.1 (cart p.2.val.val.2).2)))
      unfold level
      fun_prop⟩
lemma contracts (i : Bool) : ContractibleSpace ↥(U i) := by
  have : ContractibleSpace ↥J := (convex_Icc (-1:ℝ) 1).contractibleSpace ⟨0,by norm_num⟩
  refine ContinuousMap.HomotopyEquiv.contractibleSpace (Y := J × J)
    ⟨dropY i,face i,⟨⟨move i,?_,?_⟩⟩,?_⟩
  · intro p
    apply Subtype.ext
    apply Subtype.ext
    have h0 (y : J) : level i 0 y = sign i := Subtype.ext (by simp [level])
    change (p.val.val.1,cart.symm ((cart p.val.val.2).1,level i 0 (cart p.val.val.2).2)) = _
    rw [h0]
    rfl
  · intro p
    apply Subtype.ext
    apply Subtype.ext
    have h1 (y : J) : level i 1 y = y := Subtype.ext (by simp [level])
    change (p.val.val.1,cart.symm ((cart p.val.val.2).1,level i 1 (cart p.val.val.2).2)) = p.val.val
    rw [h1,Prod.mk.eta,cart.symm_apply_apply]
  · have e : (dropY i).comp (face i) = idMap _ := by
      ext1 p
      change (p.1,(cart (cart.symm (p.2,sign i))).1) = p
      rw [cart.apply_symm_apply]
    rw [e]
def strip (S : Set ℝ) : Set R := {p | h p ∈ S}
lemma connectedStrip {S : Set ℝ} (hc : Convex ℝ S) (hs : S ⊆ J)
    (hn : ∀ x ∈ S, away x) : IsPreconnected (strip S) := by
  let f (z : J × S × J) : R := pt z.1 ⟨z.2.1.val,hs z.2.1.property⟩ z.2.2
    (.inl (hn _ z.2.1.property))
  have hf : Continuous f := by
    apply subtype_mk
    change Continuous (fun z : J × S × J => (z.1,cart.symm (⟨z.2.1.val,hs z.2.1.property⟩,z.2.2)))
    fun_prop
  have e : strip S = range f := by
    ext z
    constructor
    · intro hz
      refine ⟨(z.val.1,⟨h z,hz⟩,(cart z.val.2).2),Subtype.ext ?_⟩
      exact Prod.ext rfl (cart.symm_apply_apply _)
    · rintro ⟨⟨u,x,y⟩,rfl⟩
      change (cart (cart.symm (⟨x.val,hs x.property⟩,y))).1.val ∈ S
      rw [cart.apply_symm_apply]
      exact x.property
  rw [e]
  have : PreconnectedSpace ↥J := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have : PreconnectedSpace ↥S := isPreconnected_iff_preconnectedSpace.mp hc.isPreconnected
  exact isPreconnected_range hf
def centre : Set R := strip (Ioo (-c) c)
def wing (i : Bool) : Set R :=
  if i then strip (Ioc c 1) else strip (Ico (-1) (-c))
lemma hh (z : R) : h z ∈ J := (cart z.val.2).1.property
lemma centre_conn : IsPreconnected centre := by
  apply connectedStrip (convex_Ioo _ _)
  · intro x hx
    exact ⟨by linarith [hx.1,c_lt],by linarith [hx.2,c_lt]⟩
  · intro x hx
    exact ⟨hx.1.ne',hx.2.ne⟩
lemma wing_conn (i : Bool) : IsPreconnected (wing i) := by
  cases i
  · apply connectedStrip (convex_Ico _ _)
    · intro x hx
      exact ⟨hx.1,by linarith [hx.2,c_pos]⟩
    · intro x hx
      exact ⟨hx.2.ne,by linarith [hx.2,c_pos]⟩
  · apply connectedStrip (convex_Ioc _ _)
    · intro x hx
      exact ⟨by linarith [hx.1,c_pos],hx.2⟩
    · intro x hx
      exact ⟨by linarith [hx.1,c_pos],hx.1.ne'⟩
lemma inside : centre ⊆ U false ∩ U true :=
  fun p hp => (overlap p).mpr ⟨hp.1.ne',hp.2.ne⟩
lemma sides (i : Bool) : wing i ⊆ U false ∩ U true := by
  intro z hz
  apply (overlap z).mpr
  cases i
  · change h z ∈ Ico (-1) (-c) at hz
    exact ⟨hz.2.ne,by linarith [hz.2,c_pos]⟩
  · change h z ∈ Ioc c 1 at hz
    exact ⟨by linarith [hz.1,c_pos],hz.1.ne'⟩
lemma parts (z : R) (hz : z ∈ U false ∩ U true) :
    z ∈ centre ∨ ∃ i, z ∈ wing i := by
  have hn := (overlap z).mp hz
  rcases lt_or_gt_of_ne hn.1 with h₁|h₁
  · exact Or.inr ⟨false,(hh z).1,h₁⟩
  rcases lt_or_gt_of_ne hn.2 with h₂|h₂
  · exact Or.inl ⟨h₁,h₂⟩
  · exact Or.inr ⟨true,h₂,(hh z).2⟩
lemma near (i : Bool) : Subtype.val ⁻¹' half i ∩ (U false ∩ U true) ⊆ centre ∪ wing i := by
  rintro z ⟨hi,hz⟩
  have hn := (overlap z).mp hz
  cases i
  · change h z < 0 at hi
    rcases lt_or_gt_of_ne hn.1 with h₁|h₁
    · exact Or.inr ⟨(hh z).1,h₁⟩
    · exact Or.inl ⟨h₁,hi.trans c_pos⟩
  · change 0 < h z at hi
    rcases lt_or_gt_of_ne hn.2 with h₂|h₂
    · exact Or.inl ⟨(neg_lt_zero.mpr c_pos).trans hi,h₂⟩
    · exact Or.inr ⟨h₂,(hh z).2⟩
def origin := pt middle middle middle
  (Or.inl ⟨(neg_lt_zero.mpr c_pos).ne',c_pos.ne⟩)
lemma origin_mem : origin ∈ centre := by
  change (cart (cart.symm (middle,middle))).1.val ∈ Ioo (-c) c
  rw [cart.apply_symm_apply]
  exact ⟨neg_lt_zero.mpr c_pos,c_pos⟩
end Slits
def regularAtlas : Slit.Atlas ↥(branchᶜ : Set Ball) where
  U := Slits.U
  op := Slits.openU
  contract := Slits.contracts
  both := Slits.both
  core := Slits.centre
  wing := Slits.wing
  o := Slits.origin
  middle := Slits.origin_mem
  centre := Slits.centre_conn
  outer := Slits.wing_conn
  inside := Slits.inside
  sides := Slits.sides
  parts := Slits.parts
  test := fun i => Subtype.val ⁻¹' half i
  near := Slits.near
lemma half_eq (i : Bool) : regularAtlas.test i = Subtype.val ⁻¹' half i := rfl
end
end Pillow
namespace CylinderLift
open Set
variable {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B]
lemma iso (p : C(X,B)) (q : C(Y,B)) (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (two : ∀ b, card (p ⁻¹' {b}) = 2) (two' : ∀ b, card (q ⁻¹' {b}) = 2)
    (f : C(X,Y)) (H : C(I × X,B)) (h₀ : ∀ x, H (0,x) = q (f x))
    (h₁ : ∀ x, H (1,x) = p x) (h : ∀ x y, p x = p y → ∀ t, H (t,x) = H (t,y))
    (sep : ∀ x y, p x = p y → f x = f y → x = y) :
    ∃ E : X ≃ₜ Y, ∀ x, q (E x) = p x := by
  obtain ⟨L,hl,h0⟩ := LensTower.Pull.lifted hq (fun t x => H (t,x)) f
    H.continuous f.continuous h₀
  let g : C(X,Y) := ⟨fun x ↦ L (1,x),by fun_prop⟩
  have hg (x : X) : q (g x) = p x := (hl _ x).trans (h₁ x)
  have he : q ∘ g = p := funext hg
  have hi : Injective g := by
    intro x y e
    have hp' : p x = p y := (hg x).symm.trans ((congrArg q e).trans (hg y))
    have eq : (fun t : I ↦ L (t,x)) = fun t : I ↦ L (t,y) := by
      refine hq.eq_of_comp_eq (g₁ := fun t : I ↦ L (t,x)) (g₂ := fun t : I ↦ L (t,y))
        (by fun_prop) (by fun_prop) ?_ 1 e
      exact funext fun t ↦ (hl t x).trans ((h x y hp' t).trans (hl t y).symm)
    apply sep x y hp'
    exact (h0 x).symm.trans ((congrFun eq 0).trans (h0 y))
  have hs : Surjective g := by
    intro y
    let k : ↥(p ⁻¹' {q y}) → ↥(q ⁻¹' {q y}) :=
      fun x ↦ ⟨g x.val,(hg x.val).trans x.property⟩
    have hk : Injective k := fun _ _ e ↦ Subtype.ext (hi (congrArg Subtype.val e))
    have : Finite ↥(q ⁻¹' {q y}) :=
      (Nat.card_pos_iff.mp (show 0 < card ↥(q ⁻¹' {q y}) by rw [two']; decide)).2
    have sur := ((Nat.bijective_iff_injective_and_card k).mpr ⟨hk,(two _).trans (two' _).symm⟩).2
    obtain ⟨v,hv⟩ := sur ⟨y,rfl⟩
    exact ⟨v.val,congrArg Subtype.val hv⟩
  have loc : IsLocalHomeomorph (q ∘ g) := he.symm ▸ hp.isLocalHomeomorph
  have op := (loc.of_comp hq.isLocalHomeomorph g.continuous).isOpenMap
  exact ⟨(Equiv.ofBijective g ⟨hi,hs⟩).toHomeomorphOfContinuousOpen g.continuous op,hg⟩
end CylinderLift
namespace Pillow
open Set MatchBoundary
abbrev OpenSolid := ↥(proj ⁻¹' branchᶜ)
abbrev OpenAnnulus := ↥{z : J × Circle | (middle,fold z) ∉ branch}
def cross : C(OpenSolid,OpenAnnulus) :=
  ⟨fun x ↦ ⟨(axes x.val).2,x.property⟩,
    (axes.continuous.comp continuous_subtypeVal).snd.subtype_mk _⟩
def slide (u : I) (v : J) : J :=
  ⟨u.val * v.val,by
    have h := abs_le.mpr v.property
    rw [Set.mem_Icc,← abs_le,abs_mul,abs_of_nonneg u.property.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) u.property.2).trans h⟩
def motion : C(I × OpenSolid, ↥(branchᶜ : Set Ball)) :=
  ⟨fun z ↦ ⟨(slide z.1 (proj z.2.val).1,(proj z.2.val).2),z.2.property⟩,by
    apply subtype_mk
    apply Continuous.prodMk
    · apply subtype_mk
      exact (continuous_subtypeVal.comp continuous_fst).mul
        (continuous_subtypeVal.comp
          (proj.continuous.comp (continuous_subtypeVal.comp continuous_snd)).fst)
    · exact (proj.continuous.comp (continuous_subtypeVal.comp continuous_snd)).snd⟩
lemma motion_start (x : OpenSolid) :
    (motion (0,x)).val = (middle,fold (cross x).val) :=
  Prod.ext (Subtype.ext (zero_mul _)) rfl
lemma motion_end (x : OpenSolid) : motion (1,x) = MatchBoundary.cut proj branchᶜ x :=
  Subtype.ext (Prod.ext (Subtype.ext (one_mul _)) rfl)
variable {Y : Type} [TopologicalSpace Y] (q : C(Y,Ball))
def Slice : Prop :=
  ∃ l : C(OpenAnnulus,Y), Injective l ∧
    ∀ z, q (l z) = (middle,fold z.val)
lemma extendSlice [CompactSpace Y] [T2Space Y] (hs : Slice q)
    (onto' : Surjective q)
    (one : ∀ b ∉ branchᶜ, ∀ a a', q a = b → q a' = b → a = a')
    (cov : IsCoveringMap (MatchBoundary.cut q branchᶜ))
    (two : ∀ b, card (MatchBoundary.cut q branchᶜ ⁻¹' {b}) = 2) :
    ∃ E : Solid ≃ₜ Y, ∀ x, q (E x) = proj x := by
  obtain ⟨l,hi,hl⟩ := hs
  have hm (x : OpenSolid) : q (l (cross x)) ∈ branchᶜ := by
    rw [hl]
    exact (cross x).property
  let f : C(OpenSolid, ↥(q ⁻¹' branchᶜ)) := ⟨fun x ↦ ⟨l (cross x),hm x⟩,
    (l.continuous.comp cross.continuous).subtype_mk _⟩
  have h₀ (x : OpenSolid) : motion (0,x) = MatchBoundary.cut q branchᶜ (f x) :=
    Subtype.ext ((motion_start x).trans (hl (cross x)).symm)
  have he (x y : OpenSolid) (h : MatchBoundary.cut proj branchᶜ x = MatchBoundary.cut proj branchᶜ y) :
      ∀ t, motion (t,x) = motion (t,y) := by
    intro t
    exact Subtype.ext (congrArg (fun w : Ball ↦ (slide t w.1,w.2))
      (show proj x.val = proj y.val from congrArg Subtype.val h))
  have sep (x y : OpenSolid) (h : MatchBoundary.cut proj branchᶜ x = MatchBoundary.cut proj branchᶜ y)
      (hf : f x = f y) : x = y := by
    have hb := congrArg Subtype.val h
    have hc : cross x = cross y := hi (congrArg Subtype.val hf)
    exact Subtype.ext (axes.injective (Prod.ext (congrArg (Prod.fst : Ball → J) hb) (congrArg Subtype.val hc)))
  obtain ⟨e,ee⟩ := CylinderLift.iso _ _ double.sheets cov double.two two f motion h₀ motion_end he sep
  obtain ⟨E,hE,_⟩ := BranchExtend.extend proj q branchᶜ branch_closed.isOpen_compl onto onto'
    double.branch one e (fun x ↦ congrArg Subtype.val (ee x))
  exact ⟨E,hE⟩
end Pillow
namespace Dual
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {j : C(S1 × S1,X)} {k : C(S1 × S1,Y)}
def pullSecond (G : Filling standard (swap k)) (e : X ≃ₜ Y) (he : ∀ z, e (j z) = k z) :
    Filling standard (swap j) where
  i := G.i.comp ⟨e,e.continuous⟩
  a := G.a
  inj := G.inj.comp e.injective
  emb := G.emb
  cover := by
    intro y
    rcases G.cover y with ⟨x,hx⟩|h
    · left
      exact ⟨e.symm x,(congrArg G.i (e.apply_symm_apply x)).trans hx⟩
    · exact Or.inr h
  seam := by
    intro x s t r
    change G.i (e x) = _ ↔ x = j (t,s) ∧ r = 1
    rw [G.seam]
    change e x = k (t,s) ∧ r = 1 ↔ _
    rw [← he,e.injective.eq_iff]
lemma torus_inj {D : Polar} (F : Filling D j) : Injective j := by
  rintro ⟨s,t⟩ ⟨s',t'⟩ h
  have eq := congrArg F.i h
  rw [F.along,F.along,F.emb.injective.eq_iff,Prod.mk.injEq,Prod.mk.injEq,D.eq] at eq
  exact Prod.ext (eq.1.2.2.resolve_left one_ne_zero) eq.2
end Dual
namespace Chiral
open SphereBand LensTower LensBranch TorusChart MatchBoundary
namespace SmoothData
variable (R : SmoothData)
def left : C(L9,Space) := ⟨transport (R.f.symm.trans (chart exactAdjust)),cont_transport _⟩
def right : C(L9,Space) :=
  ⟨transport ((R.g.trans reflectSpace.symm).trans (chart exactAdjust)),cont_transport _⟩
end SmoothData
end Chiral
namespace Chiral.SmoothData
section
open SphereBand BandCharts ChiralBand Set
variable (R : SmoothData)
def region := R.e '' box R.a
def ball : Set Space := includeSet R.region
def exterior : Set Space := (includeSet (interior R.region))ᶜ
def regular : Set ↥R.exterior := Subtype.val ⁻¹' (includeSet R.K)ᶜ
lemma cptRegion : IsCompact R.region := by
  have hc : IsCompact (box R.a) := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  exact hc.image_of_continuousOn (R.e.continuousOn.mono R.source)
lemma closedBall : IsClosed R.ball :=
  (R.cptRegion.image OnePoint.continuous_coe).isClosed
lemma closedExterior : IsClosed R.exterior :=
  (OnePoint.isOpen_image_coe.mpr (isOpen_interior (s := R.region))).isClosed_compl
lemma covers : R.ball ∪ R.exterior = univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  by_cases h : x ∈ includeSet (interior R.region)
  · exact Or.inl (image_mono interior_subset h)
  · exact Or.inr h
lemma agreeOnExterior (x : R.exterior) :
    x.val ∈ includeSet R.K ↔ x.val ∈ includeSet R.J := by
  have hx := x.property
  change x.val ∉ includeSet (interior R.region) at hx
  constructor
  · rintro ⟨p,hp,he⟩
    exact ⟨p,(R.outside p (fun h ↦ hx ⟨p,h,he⟩)).mp hp,he⟩
  · rintro ⟨p,hp,he⟩
    exact ⟨p,(R.outside p (fun h ↦ hx ⟨p,h,he⟩)).mpr hp,he⟩
lemma openRegular : IsOpen R.regular :=
  ((knot_cpt R.smooth).image OnePoint.continuous_coe).isClosed.isOpen_compl.preimage
    continuous_subtypeVal
lemma regularLeft (x : R.exterior) : x ∈ R.regular ↔ x.val ∉ includeSet R.K := Iff.rfl
lemma regularRight (x : R.exterior) : x ∈ R.regular ↔ x.val ∉ includeSet R.J :=
  not_congr (R.agreeOnExterior x)
end
section
open SphereBand LensTower MatchBoundary Set
section
variable {R : SmoothData} {p : C(L9,Space)}
structure TorusBox (R : SmoothData) (p : C(L9,Space)) where
  a : Pillow.Solid ≃ₜ ↥(p ⁻¹' R.ball)
  wall : ∀ s t (r : I), p (a ((0,Dual.standard.q (s,r)),t)).val ∈ R.exterior ↔ r = 1
namespace TorusBox
variable (B : TorusBox R p)
def j : C(Pillow.Torus, ↥(p ⁻¹' R.exterior)) :=
  ⟨fun z ↦ ⟨(B.a (Pillow.rim z)).val, (B.wall z.1 z.2 1).mpr rfl⟩,
    (continuous_subtypeVal.comp (B.a.continuous.comp Pillow.rim.continuous)).subtype_mk _⟩
def filling : Dual.Filling Dual.standard B.j where
  i := ⟨Subtype.val,continuous_subtypeVal⟩
  a := ⟨fun x ↦ (B.a x).val,continuous_subtypeVal.comp B.a.continuous⟩
  inj := Subtype.val_injective
  emb := IsEmbedding.subtypeVal.comp B.a.isEmbedding
  cover := by
    intro y
    have h : p y ∈ R.ball ∪ R.exterior := by rw [R.covers]; trivial
    rcases h with h|h
    · exact Or.inr ⟨B.a.symm ⟨y,h⟩,congrArg Subtype.val (B.a.apply_symm_apply _)⟩
    · exact Or.inl ⟨⟨y,h⟩,rfl⟩
  seam := by
    intro x s t r
    change x.val = (B.a ((0,Dual.standard.q (s,r)),t)).val ↔ _
    constructor
    · intro h
      have hr := (B.wall s t r).mp (by rw [← h]; exact x.property)
      subst r
      exact ⟨Subtype.ext h,rfl⟩
    · rintro ⟨rfl,rfl⟩
      rfl
end TorusBox
end
section
variable {R : SmoothData} {p : C(L9,Space)} {K : Set Space}
structure MarkedBox (R : SmoothData) (K : Set Space) where
  e : Pillow.Ball ≃ₜ ↥R.ball
  wall : ∀ x, (e x).val ∈ R.exterior ↔ x ∈ Pillow.wall
  branches : ∀ x, (e x).val ∈ K ↔ x ∈ Pillow.branch
namespace MarkedBox
variable (B : MarkedBox R K) (p : C(L9,Space))
def q : C(↥(p ⁻¹' R.ball), Pillow.Ball) :=
  ⟨fun x ↦ B.e.symm (cut p R.ball x),B.e.symm.continuous.comp (cut p R.ball).continuous⟩
lemma eq_iff (x : ↥(p ⁻¹' R.ball)) (y : Pillow.Ball) :
    B.q p x = y ↔ p x.val = (B.e y).val :=
  B.e.symm_apply_eq.trans Subtype.ext_iff
def fibreMap (y : Pillow.Ball) :
    ↥(B.q p ⁻¹' {y}) ≃ ↥(p ⁻¹' {(B.e y).val}) where
  toFun x := ⟨x.val.val,(B.eq_iff p _ y).mp x.property⟩
  invFun x := by
    have h : p x.val = (B.e y).val := x.property
    have hx : p x.val ∈ R.ball := by rw [h]; exact (B.e y).property
    exact ⟨⟨x.val,hx⟩,(B.eq_iff p _ _).mpr h⟩
  left_inv _ := rfl
  right_inv _ := rfl
lemma cover (hp : IsDouble K p) :
    IsCoveringMap (cut (B.q p) Pillow.branchᶜ) := by
  apply IsCoveringMapOn.isCoveringMap_restrictPreimage
  apply ((hp.2.2.1.restrictPreimage R.ball).homeomorph_comp B.e.symm).mono
  exact fun y hy ↦ (not_congr (B.branches y)).mpr hy
lemma sliced (hp : IsDouble K p) (hs : Pillow.Slice (B.q p)) :
    ∃ T : TorusBox R p, ∀ x, p (T.a x).val = (B.e (Pillow.proj x)).val := by
  have : CompactSpace ↥(p ⁻¹' R.ball) :=
    isCompact_iff_compactSpace.mp (R.closedBall.preimage p.continuous).isCompact
  have hq := B.cover p hp
  obtain ⟨hu,_,_,ho,ht,_⟩ := hp
  have onto : Surjective (B.q p) := by
    intro y
    obtain ⟨x,hx⟩ := hu.surjective (B.e y).val
    exact ⟨⟨x,show p x ∈ R.ball by rw [hx]; exact (B.e y).property⟩,(B.eq_iff p _ _).mpr hx⟩
  have one (y : Pillow.Ball) (hy : y ∉ Pillow.branchᶜ)
      (x z : ↥(p ⁻¹' R.ball)) (hx : B.q p x = y) (hz : B.q p z = y) : x = z := by
    have h := ho _ ((B.branches y).mpr (not_not.mp hy))
    have hu := (Nat.card_eq_one_iff_unique.mp ((card_congr (B.fibreMap p y)).trans h)).1
    exact congrArg Subtype.val (hu.elim ⟨x,hx⟩ ⟨z,hz⟩)
  have two (y : ↥(Pillow.branchᶜ : Set Pillow.Ball)) :
      card (cut (B.q p) Pillow.branchᶜ ⁻¹' {y}) = 2 :=
    (card_congr (fibres _ _ _)).trans ((card_congr (B.fibreMap p y.val)).trans
      (ht _ ((not_congr (B.branches _)).mpr y.property)))
  obtain ⟨a,ha⟩ := Pillow.extendSlice _ hs onto one hq two
  have hh (x : Pillow.Solid) := (B.eq_iff p (a x) _).mp (ha x)
  refine ⟨⟨a,?_⟩,hh⟩
  intro s t r
  rw [hh,B.wall,Pillow.polar_wall]
end MarkedBox
end
end
end Chiral.SmoothData
namespace Chiral.SmoothData.MarkedBox
open SphereBand LensTower LensBranch.Local Set Filter
lemma noEvenRoot (r : ℂ) (hr : r ≠ 0) (f : Circle → ℂ) (hf : Continuous f)
    (hsq : ∀ z, (f z)^2 = (r * (z : ℂ))^2) (he : f (-1) = f 1) : False := by
  let g : Circle → ℂ := fun z => f z / ↑z
  have hg : Continuous g := hf.div (show Continuous (fun z : Circle => (z : ℂ)) by fun_prop) Circle.coe_ne_zero
  have sq (z : Circle) : (g z)^2 = r^2 := by
    unfold g
    rw [div_pow,hsq,mul_pow,mul_div_cancel_right₀ _ (pow_ne_zero _ (Circle.coe_ne_zero z))]
  have fin : (range g).Finite := by
    apply (show ({r,-r} : Set ℂ).Finite by simp).subset
    rintro _ ⟨z,rfl⟩
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (sq z)
  have hne : g (-1) ≠ g 1 := by
    intro h
    simp [g,he] at h
    have hz : f 1 = 0 := by linear_combination (-1/2 : ℂ) * h
    have hh := hsq 1
    simp [hz] at hh
    exact pow_ne_zero 2 hr hh.symm
  exact (isPreconnected_range hg).infinite_of_nontrivial
    ⟨_,mem_range_self (-1),_,mem_range_self 1,hne⟩ fin
private lemma smallCircle {A : Set ℂ} (hA : A ∈ 𝓝 0) :
    ∃ r : ℂ, r ≠ 0 ∧ ∀ z : Circle, (r * (z : ℂ))^2 ∈ A := by
  have hnear : (fun z : ℂ => z^2) ⁻¹' A ∈ 𝓝 0 := by
    apply (continuous_id'.pow 2).continuousAt.preimage_mem_nhds
    change A ∈ 𝓝 ((0 : ℂ)^2)
    rwa [zero_pow (by decide : (2:ℕ) ≠ 0)]
  obtain ⟨ε,hε,hsmall⟩ := Metric.mem_nhds_iff.mp hnear
  let r : ℂ := ↑(ε/2)
  have hr : r ≠ 0 := by unfold r; exact_mod_cast (by positivity : (ε/2 : ℝ) ≠ 0)
  refine ⟨r,hr,fun z => ?_⟩
  apply hsmall
  rw [Metric.mem_ball,dist_zero_right,norm_mul,Circle.norm_coe,mul_one]
  unfold r
  rw [norm_real, norm_of_nonneg (by positivity)]
  linarith
variable {R : SmoothData} {K : Set Space}
open LensBranch in
lemma localObstruction (p : C(L9,Space)) (hp : IsDouble K p)
    {U : Set Space} {x : Space} (hu : U ∈ 𝓝 x) (hx : x ∈ K)
    (s : C(↥(U ∩ Kᶜ),L9)) (hs : ∀ v, p (s v) = v.val) : False := by
  obtain ⟨e,h,he⟩ := hp.2.2.2.2.2
  let F := e.trans sphereHomeo.symm
  have branch_of (y : Space) (hy : y ∈ K) : F y ∈ branch := by
    change sphereHomeo.symm (e y) ∈ branch
    rw [← projection_branch_iff,← h]
    exact mem_image_of_mem _ hy
  obtain ⟨D,g,u,hd,h0,cg,cu,un,gd⟩ := transversal (branch_of x hx)
  let d (z : ℂ) := F.symm (g z)
  have cd : ContinuousOn d D := F.symm.continuous.comp_continuousOn cg
  have hnear : D ∩ d ⁻¹' U ∈ 𝓝 (0 : ℂ) := by
    apply inter_mem hd
    apply (cd.continuousAt hd).preimage_mem_nhds
    unfold d
    rwa [h0,F.symm_apply_apply]
  obtain ⟨r,hr,close⟩ := smallCircle hnear
  let v (z : Circle) := (r * (z : ℂ))^2
  have hv : Continuous v := by unfold v; fun_prop
  have reg (z : Circle) : d (v z) ∈ U ∩ Kᶜ := by
    refine ⟨(close z).2,?_⟩
    intro h
    have hb := branch_of _ h
    unfold d at hb
    rw [F.apply_symm_apply] at hb
    have hz : disc (g (v z)) = 0 := sub_eq_zero.mpr hb
    rw [gd _ (close z).1] at hz
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero hr (Circle.coe_ne_zero z)))
      (pow_ne_zero _ (un _)) hz
  let t : Circle → ↥(U ∩ Kᶜ) := fun z => ⟨d (v z),reg z⟩
  have ht : Continuous t := (cd.comp_continuous hv (fun z => (close z).1)).subtype_mk _
  let f : Circle → ℂ := fun z => signed (s (t z)) / u (v z)
  have hf : Continuous f :=
    (cont_signed.comp (s.continuous.comp ht)).div (cu.comp hv) (fun _ => un _)
  apply noEvenRoot r hr f hf
  · intro z
    have hm : F.symm (branchMap (s (t z))) = F.symm (g (v z)) := by
      change transport e (s (t z)) = (t z).val
      rw [←he,hs]
    unfold f
    rw [div_pow,signed_sq,F.symm.injective hm,gd _ (close z).1,
      mul_div_cancel_right₀ _ (pow_ne_zero _ (un _))]
  · have h : v (-1) = v 1 := by simp [v]
    unfold f t
    simp only [h]
lemma noSection (B : MarkedBox R K) (p : C(L9,Space)) (hp : IsDouble K p)
    {N : Set Pillow.Ball} (ho : IsOpen N) {w : Pillow.Ball} (hw : w ∈ N)
    (hb : w ∈ Pillow.branch) (hi : w ∉ Pillow.wall)
    (s : C(↥(N ∩ Pillow.branchᶜ),↥(p ⁻¹' R.ball))) (hs : ∀ v, B.q p (s v) = v.val) : False := by
  have hu := ho.preimage B.e.symm.continuous
  obtain ⟨V,hV,he⟩ := (isOpen_induced_iff (f := (Subtype.val : ↥R.ball → Space))).mp hu
  let U : Set Space := V ∩ R.exteriorᶜ
  have hh : U ∈ 𝓝 (B.e w).val := by
    apply (hV.inter R.closedExterior.isOpen_compl).mem_nhds
    refine ⟨?_,(not_congr (B.wall w)).mpr hi⟩
    change B.e w ∈ (Subtype.val : ↥R.ball → Space) ⁻¹' V
    rwa [he,mem_preimage,B.e.symm_apply_apply]
  have mb (x : ↥(U ∩ Kᶜ)) : x.val ∈ R.ball :=
    (show x.val ∈ R.ball ∪ R.exterior by rw [R.covers]; trivial).resolve_right x.property.1.2
  let u (x : ↥(U ∩ Kᶜ)) : ↥R.ball := ⟨x.val,mb x⟩
  have hmem (x : ↥(U ∩ Kᶜ)) : B.e.symm (u x) ∈ N ∩ Pillow.branchᶜ := by
    constructor
    · change u x ∈ B.e.symm ⁻¹' N
      rw [← he]
      exact x.property.1.1
    · intro h
      have hx := (B.branches _).mpr h
      rw [B.e.apply_symm_apply] at hx
      exact x.property.2 hx
  let t : ↥(U ∩ Kᶜ) → ↥(N ∩ Pillow.branchᶜ) :=
    fun x => ⟨B.e.symm (u x),hmem x⟩
  have ht : Continuous t :=
    (B.e.symm.continuous.comp (continuous_subtypeVal.subtype_mk mb)).subtype_mk _
  let ss : C(↥(U ∩ Kᶜ),L9) :=
    ⟨fun x => (s (t x)).val,continuous_subtypeVal.comp (s.continuous.comp ht)⟩
  apply localObstruction p hp hh ((B.branches w).mpr hb) ss
  intro x
  have h := (B.eq_iff p _ _).mp (hs (t x))
  change p (ss x) = (B.e (B.e.symm (u x))).val at h
  rw [B.e.apply_symm_apply] at h
  exact h
end Chiral.SmoothData.MarkedBox
namespace Slit
open Set
open scoped Classical
section
variable {B X Y : Type} [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]
variable {p : X → B} {q : Y → B} {A : Atlas B}
section
structure Labels (A : Atlas B) (p : X → B) where
  a : Pair A p
  b : Pair A p
  apart : ∀ i x, x ∈ A.U i → (a.piece i).s x ≠ (b.piece i).s x
lemma labels [LocallyPathConnectedSpace B] (A : Atlas B) (hp : IsCoveringMap p)
    (two : ∀ b, card (p ⁻¹' {b}) = 2) : Nonempty (Labels A p) := by
  have := (Nat.card_pos_iff.mp (show 0 < card (p ⁻¹' {A.o}) by rw [two]; decide)).1
  let x : p ⁻¹' {A.o} := arbitrary _
  obtain ⟨y,hy,_⟩ := (Nat.card_eq_two_iff' x).mp (two _)
  have hm (i : Bool) : A.o ∈ A.U i := by
    cases i
    · exact (A.inside A.middle).1
    · exact (A.inside A.middle).2
  choose f hf using fun i ↦ sectionExists hp (A.op i) (A.contract i) (hm i) x
  choose g hg using fun i ↦ sectionExists hp (A.op i) (A.contract i) (hm i) y
  refine ⟨⟨⟨f,(hf _).trans (hf _).symm⟩,⟨g,(hg _).trans (hg _).symm⟩,?_⟩⟩
  intro i b hb h
  have := A.contract i
  have hi : IsPreconnected (A.U i) := isPreconnected_iff_preconnectedSpace.mpr inferInstance
  have eq := (f i).extend hp (g i) hi (subset_inter (Subset.refl _) (Subset.refl _)) hb h (hm i)
  exact hy (Subtype.ext ((hg i).symm.trans (eq.symm.trans (hf i))))
omit [TopologicalSpace B] [TopologicalSpace X] in
lemma dichotomy (two : ∀ b, card (p ⁻¹' {b}) = 2) {x y z : X}
    (h : p y = p x) (h' : p z = p x) (ne : y ≠ z) : x = y ∨ x = z := by
  by_cases e : x = y
  · exact Or.inl e
  let a : p ⁻¹' {p x} := ⟨y,h⟩
  have b : (⟨x,rfl⟩ : p ⁻¹' {p x}) ≠ a := fun t ↦ e (congrArg Subtype.val t)
  have c : (⟨z,h'⟩ : p ⁻¹' {p x}) ≠ a := fun t ↦ ne (congrArg Subtype.val t.symm)
  exact Or.inr (congrArg Subtype.val (((Nat.card_eq_two_iff' a).mp (two _)).unique b c))
variable (P : Labels A p) (Q : Labels A q)
def send (i : Bool) (x : X) : Y :=
  if x = (P.a.piece i).s (p x) then (Q.a.piece i).s (p x) else (Q.b.piece i).s (p x)
lemma send_proj (i : Bool) (x : X) (hx : p x ∈ A.U i) :
    q (send P Q i x) = p x := by
  unfold send
  split
  · exact (Q.a.piece i).pr _ hx
  · exact (Q.b.piece i).pr _ hx
lemma home (two : ∀ b, card (p ⁻¹' {b}) = 2) (i : Bool) (x : X) (hx : p x ∈ A.U i) :
    send Q P i (send P Q i x) = x := by
  have ha := (P.a.piece i).pr _ hx
  have hb := (P.b.piece i).pr _ hx
  rw [send]
  rw [send_proj P Q i x hx]
  by_cases e : x = (P.a.piece i).s (p x)
  · rw [show send P Q i x = (Q.a.piece i).s (p x) from ite_eq_left e, ite_eq_left rfl]
    exact e.symm
  · rw [show send P Q i x = (Q.b.piece i).s (p x) from ite_eq_right e, ite_eq_right (Q.apart i _ hx).symm]
    exact ((dichotomy two ha hb (P.apart i _ hx)).resolve_left e).symm
lemma cont_send (hp : IsCoveringMap p) (i : Bool) :
    ContinuousOn (send P Q i) (p ⁻¹' A.U i) := by
  let U := p ⁻¹' A.U i
  let r : ↥U → B := fun x ↦ p x.val
  have hc : Continuous r := hp.continuous.comp continuous_subtypeVal
  have hr : ∀ x : U, r x ∈ A.U i := fun x ↦ x.property
  have hl := (P.a.piece i).c.comp_continuous hc hr
  have he : p ∘ (Subtype.val : U → X) = p ∘ ((P.a.piece i).s ∘ r) :=
    funext fun x ↦ ((P.a.piece i).pr _ (hr x)).symm
  have hop := hp.isLocalHomeomorph.isLocallyInjective.isOpen_eqLocus continuous_subtypeVal hl he
  have hcl := hp.isSeparatedMap.isClosed_eqLocus continuous_subtypeVal hl he
  have ha := (Q.a.piece i).c.comp_continuous hc hr
  have hb := (Q.b.piece i).c.comp_continuous hc hr
  rw [continuousOn_iff_continuous_domRestrict]
  let D : Set ↥U := {z | z.val = (P.a.piece i).s (r z)}
  have h₁ : ContinuousOn (U.domRestrict (send P Q i)) D := ha.continuousOn.congr
    (fun _ hx ↦ ite_eq_left hx)
  have h₂ : ContinuousOn (U.domRestrict (send P Q i)) Dᶜ := hb.continuousOn.congr
    (fun _ hx ↦ ite_eq_right hx)
  have h := h₁.union_of_isOpen h₂ hop hcl.isOpen_compl
  rwa [union_compl_self,continuousOn_univ] at h
end
section
variable (P : Labels A p) (Q : Labels A q)
lemma Labels.other (L : Labels A p) (two : ∀ b, card (p ⁻¹' {b}) = 2)
    (z : B) (h : z ∈ A.U false ∩ A.U true)
    (ne : (L.a.piece false).s z ≠ (L.a.piece true).s z) :
    (L.a.piece false).s z = (L.b.piece true).s z ∧
    (L.b.piece false).s z = (L.a.piece true).s z := by
  have a := (L.a.piece false).pr _ h.1
  have b := (L.b.piece false).pr _ h.1
  have c := (L.a.piece true).pr _ h.2
  have d := (L.b.piece true).pr _ h.2
  exact ⟨(dichotomy two (c.trans a.symm) (d.trans a.symm) (L.apart true _ h.2)).resolve_left ne,
    ((dichotomy two (a.trans c.symm) (b.trans c.symm) (L.apart false _ h.1)).resolve_left ne.symm).symm⟩
lemma coherent (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (two : ∀ b, card (p ⁻¹' {b}) = 2) (two' : ∀ b, card (q ⁻¹' {b}) = 2)
    (ht : Twists A p) (ht' : Twists A q) (x : X) (h : p x ∈ A.U false ∩ A.U true) :
    send P Q false x = send P Q true x := by
  have ep := P.a.overlap hp ht _ h
  have eq := Q.a.overlap hq ht' _ h
  unfold send
  by_cases hc : p x ∈ A.core
  · rw [ep.mpr hc,eq.mpr hc,(Q.b.overlap hq ht' _ h).mpr hc]
  obtain ⟨_,hb⟩ := P.other two _ h (mt ep.mp hc)
  obtain ⟨u,v⟩ := Q.other two' _ h (mt eq.mp hc)
  rw [u,v]
  rcases dichotomy two ((P.a.piece false).pr _ h.1) ((P.b.piece false).pr _ h.1)
      (P.apart false _ h.1) with e|e
  · rw [ite_eq_left e,ite_eq_right (show x ≠ _ from fun he ↦ hc (ep.mp (e.symm.trans he)))]
  · rw [ite_eq_right (show x ≠ _ from fun he ↦ hc (ep.mp (he.symm.trans (e.trans hb)))),
      ite_eq_left (e.trans hb)]
def glue (x : X) : Y := if p x ∈ A.U false then send P Q false x else send P Q true x
lemma glue_proj (x : X) : q (glue P Q x) = p x := by
  unfold glue
  split
  · exact send_proj P Q _ _ (by assumption)
  · exact send_proj P Q _ _ ((A.both _).resolve_left (by assumption))
lemma glue_home (two : ∀ b, card (p ⁻¹' {b}) = 2) (x : X) :
    glue Q P (glue P Q x) = x := by
  rw [glue,glue_proj P Q,glue]
  split
  · exact home P Q two _ _ (by assumption)
  · exact home P Q two _ _ ((A.both _).resolve_left (by assumption))
lemma glue_cont (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (two : ∀ b, card (p ⁻¹' {b}) = 2) (two' : ∀ b, card (q ⁻¹' {b}) = 2)
    (ht : Twists A p) (ht' : Twists A q) : Continuous (glue P Q) := by
  have hu : ContinuousOn (glue P Q) (p ⁻¹' A.U false) :=
    (cont_send P Q hp false).congr (fun _ h ↦ ite_eq_left h)
  have hv : ContinuousOn (glue P Q) (p ⁻¹' A.U true) := by
    refine (cont_send P Q hp true).congr ?_
    intro x h
    unfold glue
    split
    · exact coherent P Q hp hq two two' ht ht' _ ⟨by assumption,h⟩
    · rfl
  exact continuousOn_univ.mp ((hu.union_of_isOpen hv ((A.op _).preimage hp.continuous)
    ((A.op _).preimage hp.continuous)).mono fun x _ ↦ A.both (p x))
lemma matching [LocallyPathConnectedSpace B] (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (two : ∀ b, card (p ⁻¹' {b}) = 2) (two' : ∀ b, card (q ⁻¹' {b}) = 2)
    (ht : Twists A p) (ht' : Twists A q) :
    ∃ E : X ≃ₜ Y, ∀ x, q (E x) = p x := by
  obtain ⟨L⟩ := labels A hp two
  obtain ⟨K⟩ := labels A hq two'
  exact ⟨⟨⟨glue L K,glue K L,glue_home L K two,glue_home K L two'⟩,
    glue_cont L K hp hq two two' ht ht',glue_cont K L hq hp two' two ht' ht⟩,
    glue_proj L K⟩
end
end
end Slit
namespace Pillow
section
open Set MatchBoundary
namespace Transverse
def radial (d : I) (z : Circle) : J :=
  ⟨d.val * x z,by
    have h : (d.val * x z)^2 ≤ 1 := by
      rw [mul_pow]
      exact (mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [d.prop.1,d.prop.2])).trans
        (by nlinarith [circle z,sq_nonneg (y z)])
    constructor <;> nlinarith⟩
def arc (b : Bool) (d : I) (z : Circle) : Circle :=
  angle ((sign b).val * sqrt (1-(d.val * y z)^2)) (d.val * y z) (by
    have h : (d.val * y z)^2 ≤ 1 := by
      rw [mul_pow]
      exact (mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [d.prop.1,d.prop.2])).trans
        (by nlinarith [circle z,sq_nonneg (x z)])
    rw [mul_pow,(abs_one _).mp (sign_abs b), sq_sqrt (sub_nonneg.mpr h)]
    ring)
lemma arc_cont (b : Bool) : Continuous fun p : I × Circle => arc b p.1 p.2 := by
  apply subtype_mk
  change Continuous (fun p : I × Circle => Complex.equivRealProdCLM.symm
    ((sign b).val * sqrt (1-(p.1.val * y p.2)^2),p.1.val * y p.2))
  unfold y
  fun_prop
def contour (b : Bool) : C(I × Circle,Solid) :=
  ⟨fun p => axes.symm (middle,radial p.1 p.2,arc b p.1 p.2),
    axes.symm.continuous.comp (continuous_const.prodMk
      ((show Continuous (fun p : I × Circle => radial p.1 p.2) by
        unfold radial x; fun_prop).prodMk (arc_cont b)))⟩
lemma base (b : Bool) (z : Circle) : proj (contour b (0,z)) = (middle,foot b) := by
  have hr : radial 0 z = middle := Subtype.ext (zero_mul _)
  have ha : arc b 0 z = PiHandle.roundCircle (tip b) := by
    apply eq_angle
    · rw [tip_x]
      change (sign b).val * sqrt (1-((0 : ℝ)*y z)^2) = _
      simp
    · rw [tip_y]
      exact zero_mul _
  change proj (axes.symm (middle,radial 0 z,arc b 0 z)) = _
  rw [proj_axes,hr,ha,tip_fold]
lemma opposite (b : Bool) (d : I) (z : Circle) :
    contour b (d,-z) = flip (contour b (d,z)) := by
  have hr : radial d (-z) = neg (radial d z) := by
    apply Subtype.ext
    change d.val * x (-z) = -(d.val * x z)
    simp [x]
  have ha : arc b d (-z) = (arc b d z)⁻¹ := by
    apply eq_angle
    · rw [x_inv]
      change (sign b).val * sqrt (1-(d.val*y (-z))^2) =
        (sign b).val * sqrt (1-(d.val*y z)^2)
      simp [y]
    · rw [y_inv]
      change d.val * y (-z) = -(d.val * y z)
      simp [y]
  change axes.symm (middle,radial d (-z),arc b d (-z)) =
    flip (axes.symm (middle,radial d z,arc b d z))
  rw [flip_axes,hr,ha]
lemma regular (b : Bool) (d : I) (hd : d ≠ 0) (z : Circle) :
    proj (contour b (d,z)) ∉ branch := by
  change proj (axes.symm (middle,radial d z,arc b d z)) ∉ branch
  rw [proj_axes]
  intro h
  have dn : d.val ≠ 0 := fun e => hd (Subtype.ext e)
  obtain ⟨hx,hy⟩ := (raw_branch (radial d z).val (arc b d z)).mp h
  have h1 := (mul_eq_zero.mp (show d.val * x z = 0 from hx)).resolve_left dn
  have h2 := (mul_eq_zero.mp (show d.val * y z = 0 from hy)).resolve_left dn
  have := circle z
  simp [h1,h2] at this
lemma small (b : Bool) (N : Set Ball) (ho : IsOpen N) (hw : (middle,foot b) ∈ N) :
    ∃ d : I, d ≠ 0 ∧ ∀ z, proj (contour b (d,z)) ∈ N := by
  have sub : ({0} : Set I) ×ˢ (univ : Set Circle) ⊆ (proj.comp (contour b)) ⁻¹' N := by
    rintro ⟨d,z⟩ ⟨hd,-⟩
    change d = 0 at hd
    change proj (contour b (d,z)) ∈ N
    rwa [hd,base]
  obtain ⟨U,V,hU,-,hu,hv,h⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    (ho.preimage (proj.comp (contour b)).continuous) sub
  have ex : ∃ d ∈ U, d ≠ (0 : I) := by
    by_contra! hn
    have eq : U = {0} := Subset.antisymm (fun d hd => hn d hd) hu
    have hc : IsClopen U := ⟨eq.symm ▸ isClosed_singleton,hU⟩
    have h1 : (1 : I) ∈ U := (hc.eq_univ ⟨_,hu rfl⟩).symm ▸ mem_univ _
    exact one_ne_zero (hn 1 h1)
  obtain ⟨d,hd,he⟩ := ex
  exact ⟨d,he,fun z => h ⟨hd,hv (mem_univ z)⟩⟩
end Transverse
end
section
open Set MatchBoundary Transverse
lemma noSection (b : Bool) (N : Set Ball) (ho : IsOpen N) (hw : (middle,foot b) ∈ N)
    (s : C(↥(N ∩ branchᶜ),Solid)) (hs : ∀ v, proj (s v) = v.val) : False := by
  obtain ⟨d,hd,hn⟩ := small b N ho hw
  let a : C(Circle,Solid) := ⟨fun z => contour b (d,z),by fun_prop⟩
  let g : C(Circle,↥(N ∩ branchᶜ)) :=
    ⟨fun z => ⟨proj (a z),hn z,regular b d hd z⟩,by fun_prop⟩
  have he (z : Circle) : proj (s (g z)) = proj (a z) := hs _
  have op (z : Circle) : a (-z) = flip (a z) := opposite b d z
  have eq (z : Circle) : g (-z) = g z := Subtype.ext (by
    change proj (a (-z)) = proj (a z)
    rw [op,proj_flip])
  have start : ∃ z, s (g z) = a z := by
    rcases (proj_eq _ _).mp (he 1) with h|h
    · exact ⟨1,h⟩
    · exact ⟨-1,by rw [eq,h,op]⟩
  obtain ⟨z,hz⟩ := start
  let A : C(Circle,↥(proj ⁻¹' branchᶜ)) :=
    ⟨fun w => ⟨a w,regular b d hd w⟩,a.continuous.subtype_mk _⟩
  let S : C(Circle,↥(proj ⁻¹' branchᶜ)) :=
    ⟨fun w => ⟨s (g w),show proj (s (g w)) ∉ branch by rw [he]; exact regular b d hd w⟩,
      (s.continuous.comp g.continuous).subtype_mk _⟩
  have e := double.sheets.eq_of_comp_eq S.continuous A.continuous
    (funext fun w => Subtype.ext (he w)) z (Subtype.ext hz)
  have h : s (g (-z)) = a (-z) := congrArg Subtype.val (congrFun e (-z))
  rw [eq,hz,op] at h
  exact regular b d hd z ((branch_iff (a z)).mpr h)
end
end Pillow
namespace DetectCover
abbrev Deck := Multiplicative (ZMod 2)
end DetectCover
namespace DetectBoundary
section
open LensTower.Cyclic hiding Deck
open Set DetectCover MatchBoundary PiHandle Path.Homotopic.Quotient
variable {Y Z T : Type} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace T]
lemma loop_test (m : C(Z,Y)) (o : Z) (hm : IsCoveringMap (rangeFactorization m))
    (p : Path (rangeFactorization m o) (rangeFactorization m o)) :
    FundamentalGroup.fromPath (mk (p.map (incl (range m)).continuous)) ∈ tests m o := by
  let l := hm.liftPath p.toContinuousMap o p.source
  let a : Path o (l 1) := ⟨l, hm.liftPath_zero _ _ _, rfl⟩
  have he (t : I) : m (a t) = (p t).val :=
    congrArg Subtype.val (congrFun (hm.liftPath_lifts p.toContinuousMap o p.source) t)
  have h : m (l 1) = m o := (he 1).trans (congrArg Subtype.val p.target)
  refine ⟨l 1, h, a, ?_⟩
  change mk (a.map m.continuous) =
    mk ((p.map (incl (range m)).continuous).cast rfl h)
  exact congrArg mk (Path.ext (funext he))
lemma coordinate [PathConnectedSpace Y] [PathConnectedSpace Z]
    (m : C(Z,Y)) (o : Z) (hm : IsCoveringMap (rangeFactorization m))
    (χ : FundamentalGroup Y (m o) →* Deck)
    (hχ : ∀ γ ∈ tests m o, χ γ = 1) :
    ∃ d : ↥(range m) → Deck, ∀ {x y : ↥(range m)} (p : Path x y),
      d y = d x * wt χ (mk (p.map (incl (range m)).continuous)) := by
  let := isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_range m.continuous)
  let r (x : ↥(range m)) := somePath (rangeFactorization m o) x
  let i := incl (range m)
  let d (x : ↥(range m)) := wt χ (mk ((r x).map i.continuous))
  refine ⟨d, ?_⟩
  intro x y p
  have h := hχ _ (loop_test m o hm (((r x).trans p).trans (r y).symm))
  have he : wt χ (mk ((((r x).trans p).trans (r y).symm).map i.continuous)) = 1 := by
    erw [wt_loop]
    exact h
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm, mk_trans, mk_trans,
    mk_symm, wt_trans, wt_trans] at he
  apply mul_right_cancel (b := wt χ (symm (mk ((r y).map i.continuous))))
  change wt χ (mk ((r y).map i.continuous)) * _ =
    wt χ (mk ((r x).map i.continuous)) * wt χ (mk (p.map i.continuous)) * _
  rw [he, ← wt_trans, trans_symm, wt_refl]
lemma move [PathConnectedSpace Y] {b : Y} (χ : FundamentalGroup Y b →* Deck)
    {f g : C(T,Y)} (H : f.Homotopy g) (d : T → Deck)
    (hd : ∀ {x y : T} (p : Path x y), d y = d x * wt χ (mk (p.map f.continuous))) :
    ∃ e : T → Deck, ∀ {x y : T} (p : Path x y), e y = e x * wt χ (mk (p.map g.continuous)) := by
  refine ⟨fun t => d t * wt χ (mk (H.evalAt t)), ?_⟩
  intro x y p
  have h := congrArg (wt χ) (Path.Homotopic.Quotient.eq.mpr
    (Path.Homotopic.map_trans_evalAt H p))
  rw [mk_trans, mk_trans, wt_trans, wt_trans] at h
  dsimp only
  rw [hd p, mul_assoc, h, mul_assoc]
variable {W : Type} [TopologicalSpace W] {U V : Set W} [PathConnectedSpace ↥U]
abbrev punctured (U V : Set W) := (Subtype.val : U → W) ⁻¹' V
lemma overlap_coordinates [PathConnectedSpace Z]
    (m : C(Z,↥U)) (o : Z) (hm : IsCoveringMap (rangeFactorization m))
    (r : C(↥(punctured U V), ↥(range m)))
    (H : ((incl (range m)).comp r).Homotopic (incl (punctured U V)))
    (χ : FundamentalGroup ↥U (m o) →* Deck)
    (hχ : ∀ γ ∈ tests m o, χ γ = 1) : Nonempty (Coordinates χ V) := by
  classical
  obtain ⟨d,hd⟩ := coordinate m o hm χ hχ
  obtain ⟨e,he⟩ := move χ H.some (d ∘ r) (fun p => hd (p.map r.continuous))
  let off (x : U) := if hx : x ∈ punctured U V then e ⟨x,hx⟩ else 1
  refine ⟨off, ?_⟩
  intro x y p hp
  have hx : x ∈ punctured U V := by simpa [punctured] using hp 0
  have hy : y ∈ punctured U V := by simpa [punctured] using hp 1
  let q : Path (⟨x,hx⟩ : ↥(punctured U V)) ⟨y,hy⟩ :=
    { toFun := fun t => ⟨p t,hp t⟩
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }
  simp only [off, dite_eq_left hx, dite_eq_left hy]
  exact he q
lemma detect_local [SimplyConnectedSpace W] [PathConnectedSpace Z]
    [LocallyPathConnectedSpace ↥U] (hu : IsOpen U) (hv : IsOpen V)
    (cover : ∀ w, w ∈ U ∨ w ∈ V) (charts : LocalCharts ↥U)
    (m : C(Z,↥U)) (o : Z) (hm : IsCoveringMap (rangeFactorization m))
    (r : C(↥(punctured U V), ↥(range m)))
    (H : ((incl (range m)).comp r).Homotopic (incl (punctured U V))) :
    Detects m o := by
  intro χ hχ γ
  obtain ⟨c⟩ := overlap_coordinates m o hm r H χ hχ
  have hker := c.ker (c.isCovering hu hv cover (coveringOfCharts χ charts))
  exact hker (show γ ∈ (FundamentalGroup.map (incl U) (m o)).ker from
    (Subsingleton.elim _ _ : FundamentalGroup.map (incl U) (m o) γ = 1))
end
section
open LensTower.Cyclic (LocalCharts)
section
open Set MatchBoundary PiHandle DetectCover
variable {X Z W : Type} [TopologicalSpace X] [TopologicalSpace Z] [TopologicalSpace W]
lemma boundary_cover (p : C(X,W)) (hp : IsCoveringMap p)
    (two : ∀ x, card (p ⁻¹' {x}) = 2) (i : C(Z,X)) (hi : IsEmbedding i)
    (m : C(Z,W)) (h : p.comp i = m) (pair : ∀ z, ∃ w ≠ z, m w = m z) :
    IsCoveringMap (rangeFactorization m) := by
  subst m
  let S := range (p.comp i)
  let j : Z → p ⁻¹' S := fun z => ⟨i z,z,rfl⟩
  have hj : IsEmbedding j := hi.codRestrict (p ⁻¹' S) (fun z => ⟨z,rfl⟩)
  have hs : Surjective j := by
    rintro ⟨x,z,hz⟩
    obtain ⟨w,hw,hwz⟩ := pair z
    let a : p ⁻¹' {p x} := ⟨i z,hz⟩
    let b : p ⁻¹' {p x} := ⟨i w,hwz.trans hz⟩
    let c : p ⁻¹' {p x} := ⟨x,rfl⟩
    have hba : b ≠ a := fun e => hw (hi.injective (congrArg Subtype.val e))
    by_cases hca : c = a
    · exact ⟨z,Subtype.ext (congrArg (Subtype.val : (p ⁻¹' {p x}) → X) hca.symm)⟩
    · have hbc := ((Nat.card_eq_two_iff' a).mp (two _)).unique hba hca
      exact ⟨w,Subtype.ext (congrArg (Subtype.val : (p ⁻¹' {p x}) → X) hbc)⟩
  exact (hp.restrictPreimage S).comp_homeomorph (hj.toHomeomorphOfSurjective hs)
lemma cut_cover [CompactSpace Z] [T2Space X] (f : C(X,W)) (U : Set W)
    (hf : Double f U) (i : C(Z,X)) (hi : Injective i)
    (m : C(Z,W)) (h : f.comp i = m)
    (pair : ∀ z, ∃ w ≠ z, cut m U w = cut m U z) :
    IsCoveringMap (rangeFactorization (cut m U)) := by
  refine boundary_cover _ hf.sheets hf.two (liftMark f U i m h) ?_ _ (marked_cut f U i m h) pair
  apply IsEmbedding.of_comp (liftMark f U i m h).continuous continuous_subtypeVal
  exact (i.continuous.isClosedEmbedding hi).isEmbedding.comp IsEmbedding.subtypeVal
lemma of_double [CompactSpace Z] [LocallyPathConnectedSpace Z] [T2Space X]
    [SimplyConnectedSpace W] (f : C(X,W)) (U : Set W) (hu : IsOpen U)
    (hf : Double f U) (i : C(Z,X)) (hi : Injective i)
    (m : C(Z,W)) (h : f.comp i = m) (hz : PreconnectedSpace ↥(m ⁻¹' U))
    (o : ↥(m ⁻¹' U)) (pair : ∀ z, ∃ w ≠ z, cut m U w = cut m U z)
    (charts : LocalCharts ↥U) (V : Set W) (hv : IsOpen V)
    (cover : ∀ w, w ∈ U ∨ w ∈ V)
    (r : C(↥(punctured U V), ↥(range (cut m U))))
    (H : ((incl (range (cut m U))).comp r).Homotopic (incl (punctured U V))) :
    Detects (cut m U) o := by
  let := hf.path
  let := hf.localPath
  have hs : Surjective (cut f U) := by
    intro x
    obtain ⟨a⟩ := (Nat.card_pos_iff.mp (show 0 < card (cut f U ⁻¹' {x}) by
      rw [hf.two]; decide)).1
    exact ⟨a.val,a.prop⟩
  let := hs.pathConnectedSpace (cut f U).continuous
  let := (hf.sheets.isQuotientMap hs).locallyPathConnectedSpace
  let := (hu.preimage m.continuous).locallyPathConnectedSpace
  let : ConnectedSpace ↥(m ⁻¹' U) := { toPreconnectedSpace := hz, toNonempty := ⟨o⟩ }
  let : PathConnectedSpace ↥(m ⁻¹' U) := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  exact detect_local hu hv cover charts (cut m U) o (cut_cover f U hf i hi m h pair) r H
end
section
open Set MatchBoundary PiHandle DetectCover CapHomology CapHomology.RealHandle
open LensTower (L9)
open scoped LensTower
variable {Y : Type} [TopologicalSpace Y] (p : C(L9,Y)) (D : Set Y)
  {P : Dual.Polar} {j : C(S1 × S1, ↥(p ⁻¹' D))} (F : Dual.Filling P j)
  (hF : ∀ x, F.i x = x.val)
include hF in
lemma at_seam (s t : S1) (r : I) :
    p (F.a ((0,P.q (s,r)),t)) ∈ D ↔ r = 1 := by
  constructor
  · intro h
    let x : ↥(p ⁻¹' D) := ⟨F.a ((0,P.q (s,r)),t),h⟩
    exact ((F.seam x s t r).mp (hF x)).2
  · rintro rfl
    rw [← F.along, hF]
    exact (j (s,t)).prop
include hF in
lemma outside_interior (z : S1 × S1) : p (j z).val ∉ interior D := by
  obtain ⟨s,t⟩ := z
  let g : C(I,Y) := ⟨fun r => p (F.a ((0,P.q (s,r)),t)),
    p.continuous.comp (F.a.continuous.comp ((continuous_const.prodMk
      (P.q.continuous.comp (continuous_const.prodMk continuous_id))).prodMk continuous_const))⟩
  intro h
  have hm : (1 : I) ∈ g ⁻¹' interior D := by
    change p (F.a ((0,P.q (s,1)),t)) ∈ interior D
    rwa [← F.along,hF]
  have he : g ⁻¹' interior D = {1} := by
    ext u
    exact ⟨fun hu => (at_seam p D F hF s t u).mp (interior_subset hu),
      fun hu => (show u = 1 from hu).symm ▸ hm⟩
  have hc : IsClopen (g ⁻¹' interior D) :=
    ⟨he.symm ▸ isClosed_singleton, isOpen_interior.preimage g.continuous⟩
  have h0 : (0 : I) ∈ g ⁻¹' interior D := (hc.eq_univ ⟨_,hm⟩).symm ▸ mem_univ _
  exact zero_ne_one ((at_seam p D F hF s t 0).mp (interior_subset h0))
include hF in
lemma in_marking (hop : IsOpenMap p) (x : ↥(p ⁻¹' D)) :
    x ∈ range j ↔ p x.val ∉ interior D := by
  constructor
  · rintro ⟨z,rfl⟩
    exact outside_interior p D F hF z
  · intro hn
    have hx : x.val ∈ range F.a := by
      by_contra hx
      have ho := hop _ (isCompact_range F.a.continuous).isClosed.isOpen_compl
      have sub : p '' (range F.a)ᶜ ⊆ D := by
        rintro _ ⟨v,hv,rfl⟩
        rcases F.cover v with ⟨w,rfl⟩ | h
        · rw [hF]
          exact w.prop
        · exact (hv h).elim
      exact hn ((interior_maximal sub ho) ⟨_,hx,rfl⟩)
    obtain ⟨⟨⟨k,d⟩,t⟩,he⟩ := hx
    obtain ⟨⟨s,r⟩,rfl⟩ := P.onto d
    rw [Subsingleton.elim k 0] at he
    exact ⟨(s,t),((F.seam x s t r).mp ((hF x).trans he.symm)).1.symm⟩
include hF in
lemma pair_filling (hop : IsOpenMap p) (U : Set ↥D) (hf : Double (cut p D) U)
    (m : C(S1 × S1,↥D)) (h : (cut p D).comp j = m) :
    ∀ z, ∃ w ≠ z, cut m U w = cut m U z := by
  subst m
  intro z
  let u := cut ((cut p D).comp j) U z
  let a : cut (cut p D) U ⁻¹' {u} := ⟨⟨j z.val,z.prop⟩,rfl⟩
  obtain ⟨b,hb,-⟩ := (Nat.card_eq_two_iff' a).mp (hf.two u)
  have he : cut p D b.val.val = cut p D (j z.val) := congrArg Subtype.val
    (show cut (cut p D) U b.val = u from b.prop)
  have hx : p b.val.val.val = p (j z.val).val := congrArg Subtype.val he
  have hm : b.val.val ∈ range j := (in_marking p D F hF hop _).mpr
    (hx.symm ▸ outside_interior p D F hF z.val)
  obtain ⟨w,hw⟩ := hm
  refine ⟨⟨w,show cut p D (j w) ∈ U from hw.symm ▸ b.val.prop⟩,?_,?_⟩
  · intro e
    apply hb
    exact Subtype.ext (Subtype.ext (hw.symm.trans (congrArg j (congrArg Subtype.val e))))
  · exact Subtype.ext ((congrArg (cut p D) hw).trans he)
include hF in
lemma of_filling [SimplyConnectedSpace ↥D] (hop : IsOpenMap p)
    (U : Set ↥D) (hu : IsOpen U) (hf : Double (cut p D) U)
    (m : C(S1 × S1,↥D)) (h : (cut p D).comp j = m) (hz : PreconnectedSpace ↥(m ⁻¹' U))
    (o : ↥(m ⁻¹' U)) (charts : LocalCharts ↥U) (V : Set ↥D) (hv : IsOpen V)
    (cover : ∀ w, w ∈ U ∨ w ∈ V)
    (r : C(↥(punctured U V), ↥(range (cut m U))))
    (H : ((incl (range (cut m U))).comp r).Homotopic (incl (punctured U V))) :
    Detects (cut m U) o := by
  let _ : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨by simp⟩
  let := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) S1
  exact of_double _ U hu hf j (Dual.torus_inj F) m h hz o
    (pair_filling p D F hF hop U hf m h) charts V hv cover r H
end
end
end DetectBoundary
namespace Chiral.SmoothData
section
open SphereBand BandCharts ChiralBand Set MatchBoundary
variable (R : SmoothData)
lemma box_data :
    Convex ℝ (box R.a) ∧ IsCompact (box R.a) ∧ (interior (box R.a)).Nonempty := by
  refine ⟨((convex_Icc _ _).prod (convex_Icc _ _)).prod (convex_Icc _ _),
    (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc,((1/2,1/2),0),?_⟩
  simp only [box,interior_prod_eq,interior_Icc,mem_prod,mem_Ioo]
  constructor
  · constructor <;> constructor <;> linarith [R.ha]
  · exact ⟨neg_lt_zero.mpr R.ha,R.ha⟩
lemma ball_away : R.ball ⊆ (interior R.exterior)ᶜ := by
  obtain ⟨c,k,n⟩ := box_data R
  have he : closure (interior (box R.a)) = box R.a :=
    (c.closure_interior_eq_closure_of_nonempty_interior n).trans k.isClosed.closure_eq
  have hc : ContinuousOn R.e (closure (interior (box R.a))) := by
    rw [he]
    exact R.e.continuousOn.mono R.source
  have hs : R.e '' interior (box R.a) ⊆ interior R.region :=
    interior_maximal (image_mono interior_subset)
      (R.e.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans R.source))
  have hi := hc.image_closure.trans (closure_mono hs)
  rw [he] at hi
  rw [exterior, interior_compl, compl_compl]
  exact (image_mono hi).trans (image_closure_subset_closure_image OnePoint.continuous_coe)
lemma rim_marked {j : C(S1 × S1, ↥(R.left ⁻¹' R.exterior))}
    (F : Dual.Filling Dual.standard j) (hF : ∀ x, F.i x = x.val)
    (m : C(S1 × S1, ↥R.exterior)) (h : (cut R.left R.exterior).comp j = m) :
    (Subtype.val : R.exterior → Space) ⁻¹' R.ball ⊆ range m := by
  intro y hy
  obtain ⟨x,hx⟩ := R.before.1.surjective y.val
  let v : ↥(R.left ⁻¹' R.exterior) := ⟨x,show R.left x ∈ R.exterior from
    (show R.left x = y.val from hx).symm ▸ y.prop⟩
  have hv : R.left v.val = y.val := hx
  have hj : v ∈ range j := (DetectBoundary.in_marking _ _ F hF R.before.2.1 v).mpr
    (by rw [hv]; exact R.ball_away hy)
  obtain ⟨z,hz⟩ := hj
  refine ⟨z,?_⟩
  rw [← h,ContinuousMap.comp_apply,hz]
  exact Subtype.ext hv
end
section
open SphereBand BandCharts ChiralBand Set Metric
abbrev Solid := ↥(Metric.closedBall (0 : A) 1)
def origin : Solid := ⟨0,mem_closedBall_self zero_le_one⟩
variable (R : SmoothData)
lemma roundModel : ∃ e : ↥R.ball ≃ₜ Solid,
    ∀ z : ↥R.ball, z.val ∈ R.exterior ↔ ‖(e z).val‖ = 1 := by
  obtain ⟨c,k,n⟩ := box_data R
  obtain ⟨g,_,hg,hf⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall c n k.isBounded
  rw [k.isClosed.closure_eq] at hg
  let f : ↥(box R.a) ≃ₜ Solid := (g.image _).trans (Homeomorph.setCongr hg)
  let u : ↥(box R.a) ≃ₜ ↥R.region :=
    R.e.homeomorphOfImageSubsetSource R.source rfl
  let v : ↥R.region ≃ₜ ↥R.ball := OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage _
  let e := u.trans v
  refine ⟨e.symm.trans f,fun z ↦ ?_⟩
  obtain ⟨p,rfl⟩ := e.surjective z
  change (e p).val ∈ R.exterior ↔ ‖(f (e.symm (e p))).val‖ = 1
  rw [e.symm_apply_apply]
  change (↑(R.e p.val) : Space) ∉ (↑) '' interior (R.e '' box R.a) ↔ ‖g p.val‖ = 1
  rw [OnePoint.coe_injective.mem_set_image,chart_interior R.source p.property,
    ← mem_sphere_zero_iff_norm, ← hf, g.injective.mem_set_image,
    k.isClosed.frontier_eq,mem_sdiff]
  exact ⟨fun h ↦ ⟨p.property,h⟩,fun h ↦ h.2⟩
def round : ↥R.ball ≃ₜ Solid := R.roundModel.choose
lemma round_rim (z : R.ball) : z.val ∈ R.exterior ↔ ‖(R.round z).val‖ = 1 :=
  R.roundModel.choose_spec z
def center : Space := (R.round.symm origin).val
lemma center_out : R.center ∉ R.exterior := by
  unfold center
  rw [R.round_rim,R.round.apply_symm_apply]
  simp [origin]
def puncture (x : Space) : ↥({x}ᶜ : Set Space) ≃ₜ E3 := by
  have : Fact (finrank ℝ (CapHomology.SphereCuts.R 4) = 3+1) :=
    ⟨by simp [CapHomology.SphereCuts.R]⟩
  exact (toSphere.subtype (show
    ∀ y, y ∈ ({x}ᶜ : Set Space) ↔ toSphere y ∈ ({toSphere x}ᶜ : Set _)
    from fun _ => toSphere.injective.ne_iff.symm)).trans (CapHomology.SphereCuts.chart 3 (toSphere x))
end
end Chiral.SmoothData
namespace DetectBoundary
open LensTower.Cyclic (LocalCharts)
open Set Metric DetectCover
variable {M W E : Type} [TopologicalSpace M] [TopologicalSpace W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set W}
lemma charts_of_retract [LocallyPathConnectedSpace ↥U] (hu : IsOpen U)
    (e : M ≃ₜ E) (r : C(M,W)) (s : C(W,M)) (h : LeftInverse r s) :
    LocalCharts ↥U := by
  let i : C(↥U,E) := ⟨fun x => e (s x.val),by fun_prop⟩
  let f : C(E,W) := ⟨fun z => r (e.symm z),by fun_prop⟩
  have hi (x : U) : f (i x) = x.val := by
    change r (e.symm (e (s x.val))) = x.val
    rw [e.symm_apply_apply, h x.val]
  intro x
  obtain ⟨d,hd,hsub⟩ := Metric.isOpen_iff.mp (hu.preimage f.continuous) (i x)
    (show f (i x) ∈ U from (hi x).symm ▸ x.prop)
  let D := ball (i x) d
  let := Metric.contractibleSpace_ball (x := i x) hd
  let g : C(↥D,↥U) := ⟨fun z => ⟨f z.val, hsub z.prop⟩,
    (f.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  let S := i ⁻¹' D
  have hx : x ∈ S := mem_ball_self hd
  refine ⟨pathComponentIn S x, (isOpen_ball.preimage i.continuous).pathComponentIn x,
    mem_pathComponentIn_self hx, isPathConnected_pathComponentIn hx, ?_⟩
  intro a b p q hp hq
  have hp' (t) : i (p t) ∈ D := show p t ∈ S from pathComponentIn_subset (hp t)
  have hq' (t) : i (q t) ∈ D := show q t ∈ S from pathComponentIn_subset (hq t)
  let a' : D := ⟨i a, by simpa using hp' 0⟩
  let b' : D := ⟨i b, by simpa using hp' 1⟩
  let lift (u : Path a b) (hu' : ∀ t, i (u t) ∈ D) : Path a' b' :=
    { toFun := fun t => ⟨i (u t),hu' t⟩
      source' := Subtype.ext (congrArg i u.source)
      target' := Subtype.ext (congrArg i u.target) }
  have ha : a = g a' := Subtype.ext (hi a).symm
  have hb : b = g b' := Subtype.ext (hi b).symm
  have hl (u : Path a b) (hu' : ∀ t, i (u t) ∈ D) :
      ((lift u hu').map g.continuous).cast ha hb = u :=
    Path.ext (funext fun t => Subtype.ext (hi (u t)))
  have hm := ((SimplyConnectedSpace.paths_homotopic (lift p hp') (lift q hq')).map g).pathCast ha hb
  rwa [hl, hl] at hm
end DetectBoundary
namespace Chiral.SmoothData
open SphereBand BandCharts ChiralBand Set Metric NormedSpace
open scoped Classical
variable (R : SmoothData)
abbrev P := ↥({R.center}ᶜ : Set Space)
def sec : C(↥R.exterior, R.P) :=
  ⟨fun z ↦ ⟨z.val,show z.val ≠ R.center from fun h ↦ R.center_out (h ▸ z.property)⟩,
    continuous_subtypeVal.subtype_mk _⟩
def core : Set R.P := Subtype.val ⁻¹' R.ball
def v (x : R.core) : A := (R.round ⟨x.val.val,x.property⟩).val
lemma vn (x : R.core) : R.v x ≠ 0 := by
  intro e
  have eq : R.round ⟨x.val.val,x.property⟩ = origin := Subtype.ext e
  have h := R.round.symm_apply_eq.mpr eq.symm
  exact x.val.property (congrArg Subtype.val h.symm)
lemma vc : Continuous R.v := by
  unfold v
  fun_prop
def unit (x : R.core) : Solid :=
  ⟨normalize (R.v x),mem_closedBall_zero_iff.mpr (norm_normalize (R.vn x)).le⟩
lemma uc : Continuous R.unit := by
  apply subtype_mk
  unfold NormedSpace.normalize
  exact (R.vc.norm.inv₀ fun x ↦ norm_ne_zero_iff.mpr (R.vn x)).smul R.vc
def proj (x : R.core) : Space := (R.round.symm (R.unit x)).val
lemma proj_in (x : R.core) : R.proj x ∈ R.exterior := by
  unfold proj
  rw [R.round_rim,R.round.apply_symm_apply]
  exact norm_normalize (R.vn x)
lemma proj_fixed (x : R.core) (hx : x.val.val ∈ R.exterior) : R.proj x = x.val.val := by
  have h : R.unit x = R.round ⟨x.val.val,x.property⟩ :=
    Subtype.ext (normalize_eq_self_of_norm_eq_one ((R.round_rim ⟨_,x.property⟩).mp hx))
  unfold proj
  rw [h,R.round.symm_apply_apply]
def extend (x : R.P) : Space := if h : x ∈ R.core then R.proj ⟨x,h⟩ else x.val
lemma extend_fixed (x : R.P) (h : x.val ∈ R.exterior) : R.extend x = x.val := by
  unfold extend
  split
  · exact R.proj_fixed _ h
  · rfl
lemma extend_in (x : R.P) : R.extend x ∈ R.exterior := by
  unfold extend
  split
  · exact R.proj_in _
  · have h : x.val ∈ R.ball ∪ R.exterior := by rw [R.covers]; trivial
    exact h.resolve_left (by assumption)
lemma extend_cont : Continuous R.extend := by
  have h₁ : ContinuousOn R.extend R.core := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : R.core.domRestrict R.extend = R.proj :=
      funext fun x ↦ dite_eq_left x.property
    rw [he]
    exact continuous_subtypeVal.comp (R.round.symm.continuous.comp R.uc)
  have h₂ : ContinuousOn R.extend (Subtype.val ⁻¹' R.exterior) :=
    continuous_subtypeVal.continuousOn.congr fun x hx ↦ R.extend_fixed x hx
  have hc := h₁.union_of_isClosed h₂ (R.closedBall.preimage continuous_subtypeVal)
    (R.closedExterior.preimage continuous_subtypeVal)
  unfold core at hc
  rw [← preimage_union,R.covers,preimage_univ,continuousOn_univ] at hc
  exact hc
def radial : C(R.P, ↥R.exterior) :=
  ⟨fun x ↦ ⟨R.extend x,R.extend_in x⟩, R.extend_cont.subtype_mk _⟩
lemma retract : LeftInverse R.radial R.sec :=
  fun z ↦ Subtype.ext (R.extend_fixed _ z.property)
lemma exterior_contractible : ContractibleSpace ↥R.exterior := by
  have : ContractibleSpace R.P := (puncture R.center).contractibleSpace
  have h := ((id_nullhomotopic R.P).comp_left R.sec).comp_right R.radial
  have he : R.radial.comp ((idMap R.P).comp R.sec) = idMap _ :=
    map_ext R.retract
  rw [he] at h
  exact (contractible_iff_id_nullhomotopic _).mpr h
lemma exterior_locally : LocallyPathConnectedSpace ↥R.exterior := by
  have : LocallyPathConnectedSpace R.P := (puncture R.center).symm.isQuotientMap.locallyPathConnectedSpace
  have hq : IsQuotientMap R.radial := by
    refine ⟨.of_isOpen_preimage_iff_isOpen fun s ↦ ⟨?_,fun h ↦ h.preimage R.radial.continuous⟩,
      R.retract.surjective⟩
    intro h
    have ht := h.preimage R.sec.continuous
    rwa [← preimage_comp,R.retract.comp_eq_id,preimage_id] at ht
  exact hq.locallyPathConnectedSpace
end Chiral.SmoothData
namespace DetectBoundary
section
open Set MatchBoundary PiHandle
variable {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace W]
lemma local_cover [LocallyPathConnectedSpace W] {p : X → W} (hp : IsCoveringMap p) :
    LocallyPathConnectedSpace X := by
  apply locallyPathConnectedSpace_iff_isOpen_pathComponentIn.mpr
  intro x S hS
  rw [isOpen_iff_forall_mem_open]
  intro y hy
  obtain ⟨e,hey,_⟩ := hp.isLocalHomeomorph y
  let := e.open_target.locallyPathConnectedSpace
  let := e.toHomeomorphSourceTarget.symm.isQuotientMap.locallyPathConnectedSpace
  let D := (Subtype.val : e.source → X) ⁻¹' S
  let a : e.source := ⟨y,hey⟩
  have ha : a ∈ D := show y ∈ S from pathComponentIn_subset hy
  refine ⟨Subtype.val '' pathComponentIn D a, ?_,
    e.open_source.isOpenMap_subtypeVal _ ((hS.preimage continuous_subtypeVal).pathComponentIn a),
    ⟨a,mem_pathComponentIn_self ha,rfl⟩⟩
  rintro _ ⟨b,hb,rfl⟩
  have j : JoinedIn D a b := hb
  exact JoinedIn.trans hy ((j.map continuous_subtypeVal.continuousOn).mono (image_preimage_subset _ _))
lemma reaches [ConnectedSpace W] [LocallyPathConnectedSpace W] {U V : Set W}
    (hu : IsOpen U) (hv : IsOpen V) (cover : ∀ w, w ∈ U ∨ w ∈ V)
    (m : C(Z,↥U)) (o : Z) (r : C(↥(punctured U V), ↥(range m)))
    (H : ((incl (range m)).comp r).Homotopic (incl (punctured U V)))
    (x : U) : ∃ z, Joined x (m z) := by
  by_cases hit : ∃ y, y ∈ pathComponentIn U x.val ∧ y ∈ V
  · obtain ⟨y,hy,hv'⟩ := hit
    let a : ↥(punctured U V) := ⟨⟨y,pathComponentIn_subset hy⟩,hv'⟩
    obtain ⟨z,hz⟩ := (r a).prop
    refine ⟨z,?_⟩
    rw [hz]
    have hxy : Joined x a.val := (joinedIn_iff_joined x.prop a.val.prop).mp hy
    exact hxy.trans ⟨(H.some.evalAt a).symm⟩
  · have hc : IsClosed (pathComponentIn U x.val) := by
      rw [← isOpen_compl_iff,isOpen_iff_forall_mem_open]
      intro y hy
      rcases cover y with h | h
      · refine ⟨pathComponentIn U y,?_,hu.pathComponentIn y,mem_pathComponentIn_self h⟩
        exact fun _ hz hz' => hy (JoinedIn.trans hz' (JoinedIn.symm hz))
      · exact ⟨V,fun z hz hz' => hit ⟨z,hz',hz⟩,hv,h⟩
    have he := (show IsClopen (pathComponentIn U x.val) from ⟨hc,hu.pathComponentIn _⟩).eq_univ
      ⟨x.val,mem_pathComponentIn_self x.prop⟩
    exact ⟨o,(joinedIn_iff_joined x.prop (m o).prop).mp (by change (m o).val ∈ pathComponentIn U x.val; rw [he]; trivial)⟩
lemma lift_connected [PathConnectedSpace Z] (p : C(X,Y)) (hp : IsCoveringMap p)
    (i : C(Z,X)) (m : C(Z,Y)) (sat : ∀ x, p x ∈ range m → x ∈ range i)
    (reach : ∀ x : Y, ∃ z, Joined x (m z)) : PathConnectedSpace X := by
  have conn (x : X) : ∃ z, Joined x (i z) := by
    obtain ⟨z,⟨a⟩⟩ := reach (p x)
    let l := hp.liftPath a.toContinuousMap x a.source
    have he : p (l 1) = m z := (congrFun (hp.liftPath_lifts a.toContinuousMap x a.source) 1).trans a.target
    obtain ⟨w,hw⟩ := sat _ ⟨z,he.symm⟩
    exact ⟨w,⟨⟨l,hp.liftPath_zero _ _ _,hw.symm⟩⟩⟩
  refine ⟨⟨i (arbitrary Z)⟩, fun x y => ?_⟩
  obtain ⟨z,hz⟩ := conn x
  obtain ⟨w,hw⟩ := conn y
  exact hz.trans (((PathConnectedSpace.joined z w).map i.continuous).trans hw.symm)
end
section
open Chiral SphereBand Set MatchBoundary CapHomology
open LensTower (L9)
open scoped LensTower
lemma swap_range {X : Type} [TopologicalSpace X] (k : C(S1 × S1,X)) :
    range k = range (Dual.swap k) := by
  ext x
  exact ⟨fun ⟨z,hz⟩ => ⟨z.swap,hz⟩,fun ⟨z,hz⟩ => ⟨z.swap,hz⟩⟩
lemma paths_of_htpy (R : SmoothData) (p : C(L9,Space)) (A : Set Space)
    (hp : IsDouble A p) (reg : ∀ b : R.exterior, b ∈ R.regular ↔ b.val ∉ A)
    {j : C(S1 × S1, ↥(p ⁻¹' R.exterior))}
    (F : Dual.Filling Dual.standard j) (hF : ∀ x, F.i x = x.val)
    (i : C(S1 × S1, ↥(p ⁻¹' R.exterior))) (hi : range i = range j)
    (m : C(S1 × S1, ↥R.exterior)) (h : (cut p R.exterior).comp i = m)
    (hz : PreconnectedSpace ↥(m ⁻¹' R.regular)) (o : ↥(m ⁻¹' R.regular))
    (near : ((Subtype.val : R.exterior → Space) ⁻¹' R.ball ⊆ range m) →
      ∃ V : Set ↥R.exterior, IsOpen V ∧ (∀ w, w ∈ R.regular ∨ w ∈ V) ∧
      ∃ r : C(↥(punctured R.regular V), ↥(range (cut m R.regular))),
        ((PiHandle.incl (range (cut m R.regular))).comp r).Homotopic
          (PiHandle.incl (punctured R.regular V))) :
    PathConnectedSpace ↥(cut p R.exterior ⁻¹' R.regular) ∧
    LocallyPathConnectedSpace ↥(cut p R.exterior ⁻¹' R.regular) := by
  let := R.exterior_contractible
  let := R.exterior_locally
  let := R.openRegular.locallyPathConnectedSpace
  have hc : IsCoveringMap (cut (cut p R.exterior) R.regular) :=
    IsCoveringMapOn.isCoveringMap_restrictPreimage _
      ((hp.2.2.1.restrictPreimage _).mono fun b hb => (reg b).mp hb)
  refine ⟨?_,local_cover hc⟩
  let _ : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨by simp⟩
  let := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) S1
  let := (R.openRegular.preimage m.continuous).locallyPathConnectedSpace
  let : ConnectedSpace ↥(m ⁻¹' R.regular) := { toPreconnectedSpace := hz, toNonempty := ⟨o⟩ }
  let : PathConnectedSpace ↥(m ⁻¹' R.regular) := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  have hj (x : ↥(p ⁻¹' R.exterior)) : x ∈ range i ↔ p x.val ∉ interior R.exterior :=
    hi.symm ▸ in_marking _ _ F hF hp.2.1 x
  have rim : (Subtype.val : R.exterior → Space) ⁻¹' R.ball ⊆ range m := by
    intro y hy
    obtain ⟨w,hw⟩ := hp.1.surjective y.val
    let a : ↥(p ⁻¹' R.exterior) := ⟨w,show p w ∈ R.exterior from hw.symm ▸ y.prop⟩
    have ha : p a.val = y.val := hw
    obtain ⟨z,hz⟩ := (hj a).mpr (by rw [ha]; exact R.ball_away hy)
    exact ⟨z,by rw [← h,ContinuousMap.comp_apply,hz]; exact Subtype.ext ha⟩
  obtain ⟨V,hv,cover,r,H⟩ := near rim
  apply lift_connected _ hc (liftMark _ _ i m h) (cut m R.regular) _
    (reaches R.openRegular hv cover _ o r H)
  rintro x ⟨z,hz⟩
  have he := congrArg Subtype.val hz
  have ht' : p (i z.val).val = p x.val.val :=
    congrArg Subtype.val ((congr_fun h z.val).trans he)
  have hx := (hj _).mp (mem_range_self (f := i) z.val)
  obtain ⟨w,hw⟩ := (hj x.val).mpr (by rw [← ht']; exact hx)
  have hwm : m w ∈ R.regular := by
    rw [← h,ContinuousMap.comp_apply,hw]
    exact x.prop
  exact ⟨⟨w,hwm⟩,Subtype.ext hw⟩
end
end DetectBoundary
namespace Pillow
open CapHomology.RealHandle
namespace Stretch
open Set
def clamp (u t : ℝ) := max (-u) (min t u)
lemma clamp_mono (u : ℝ) : Monotone (clamp u) :=
  fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl)
lemma rest_mono (u : ℝ) : Monotone (fun t => t - clamp u t) := by
  intro x y h
  unfold clamp
  simp only [max_def,min_def]
  split_ifs <;> linarith
def trans (a u t : ℝ) :=
  (clamp u t + u) / (2*u) + (t - clamp u t) * (a/(1-u))
lemma trans_mono {a u : ℝ} (ha : 0 < a) (hu : 0 < u) (hu' : u < 1) :
    StrictMono (trans a u) := by
  intro x y h
  have h₁ := clamp_mono u h.le
  have h₂ : x - clamp u x ≤ y - clamp u y := rest_mono u h.le
  have h₃ : 0 < a/(1-u) := div_pos ha (by linarith)
  have h₄ : 0 < 2*u := by positivity
  unfold trans
  rcases h₁.eq_or_lt with h' | h'
  · rw [h']
    exact add_lt_add_right (mul_lt_mul_of_pos_right (by linarith) h₃) _
  · exact add_lt_add_of_lt_of_le (div_lt_div_of_pos_right (by linarith) h₄)
      (mul_le_mul_of_nonneg_right h₂ h₃.le)
lemma trans_first {a u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    trans a u (-1) = -a := by
  rw [trans,clamp,min_eq_left (by linarith),max_eq_left (by linarith)]
  field_simp [show 1-u ≠ 0 by linarith]
  ring
lemma trans_last {a u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    trans a u 1 = 1+a := by
  rw [trans,clamp,min_eq_right hu'.le,max_eq_right (by linarith)]
  field_simp [show 1-u ≠ 0 by linarith]
  ring
lemma trans_lo {a u : ℝ} (hu : 0 < u) : trans a u (-u) = 0 := by
  rw [trans,clamp,min_eq_left (by linarith),max_self]
  ring
lemma trans_hi {a u : ℝ} (hu : 0 < u) : trans a u u = 1 := by
  rw [trans,clamp,min_self,max_eq_right (by linarith)]
  field_simp
  ring
lemma trans_cont (a u : ℝ) : Continuous (trans a u) := by
  unfold trans clamp
  fun_prop
lemma onto {f : ℝ → ℝ} (hc : Continuous f) {a b : ℝ}
    (h : f (-1) = a) (h' : f 1 = b) (v : ℝ) (hv : v ∈ Icc a b) :
    ∃ t : J, f t.val = v := by
  rw [← h,← h'] at hv
  obtain ⟨t,ht,e⟩ := intermediate_value_Icc (show (-1:ℝ) ≤ 1 by norm_num) hc.continuousOn hv
  exact ⟨⟨t,ht⟩,e⟩
lemma inside {f : ℝ → ℝ} (hm : StrictMono f) {a b : ℝ}
    (h : f (-1) = a) (h' : f 1 = b) (t : J) :
    f t.val ∈ Ioo a b ↔ |t.val| ≠ 1 := by
  rw [← h,← h',mem_Ioo,hm.lt_iff_lt,hm.lt_iff_lt]
  have he := abs_le.mpr t.property
  exact (abs_lt.symm).trans ⟨fun hx => hx.ne,fun hn => lt_of_le_of_ne he hn⟩
lemma within {f : ℝ → ℝ} (hm : StrictMono f) {a b : ℝ}
    (h : f (-1) = a) (h' : f 1 = b) (t : J) :
    f t.val ∈ Icc a b := by
  rw [← h,← h']
  exact ⟨hm.monotone t.property.1,hm.monotone t.property.2⟩
end Stretch
section
open Set Chiral SphereBand BandCharts ChiralBand
def along (x : ℝ) := (1+x)/2
def height (a x : ℝ) := a*x
lemma along_mono : StrictMono along := by
  intro x y h
  unfold along
  linarith
lemma height_mono {a : ℝ} (ha : 0 < a) : StrictMono (height a) :=
  fun _ _ h => mul_lt_mul_of_pos_left h ha
lemma along_first : along (-1) = 0 := by norm_num [along]
lemma along_last : along 1 = 1 := by norm_num [along]
lemma height_first (a : ℝ) : height a (-1) = -a := by simp [height]
lemma height_last (a : ℝ) : height a 1 = a := by simp [height]
variable (R : SmoothData)
def coords (p : Ball) : A :=
  ((along p.1.val, Stretch.trans R.a c (cart p.2).1.val),height R.a (cart p.2).2.val)
lemma coords_mem (p : Ball) : coords R p ∈ box R.a :=
  ⟨⟨Stretch.within along_mono along_first along_last p.1,
    Stretch.within (Stretch.trans_mono R.ha c_pos c_lt) (Stretch.trans_first c_pos c_lt)
      (Stretch.trans_last c_pos c_lt) (cart p.2).1⟩,
    Stretch.within (height_mono R.ha) (height_first _) (height_last _) (cart p.2).2⟩
def packBox : C(Ball,↥(box R.a)) := by
  have := Stretch.trans_cont R.a c
  refine ⟨fun z => ⟨coords R z,coords_mem R z⟩,?_⟩
  unfold coords along height
  fun_prop
lemma pack_bij : Bijective (packBox R) := by
  constructor
  · intro p q h
    have e : coords R p = coords R q := congrArg Subtype.val h
    simp only [coords,Prod.mk.injEq] at e
    exact Prod.ext (Subtype.ext (along_mono.injective e.1.1))
      (cart.injective (Prod.ext
        (Subtype.ext ((Stretch.trans_mono R.ha c_pos c_lt).injective e.1.2))
        (Subtype.ext ((height_mono R.ha).injective e.2))))
  · rintro ⟨⟨⟨x,y⟩,z⟩,h⟩
    obtain ⟨u,hu⟩ := Stretch.onto (show Continuous along by unfold along; fun_prop)
      along_first along_last x h.1.1
    obtain ⟨v,hv⟩ := Stretch.onto (Stretch.trans_cont R.a c)
      (Stretch.trans_first c_pos c_lt) (Stretch.trans_last c_pos c_lt) y h.1.2
    obtain ⟨w,hw⟩ := Stretch.onto (show Continuous (height R.a) by unfold height; fun_prop)
      (height_first _) (height_last _) z h.2
    refine ⟨(u,cart.symm (v,w)),Subtype.ext ?_⟩
    change coords R (u,cart.symm (v,w)) = ((x,y),z)
    simp only [coords,cart.apply_symm_apply,hu,hv,hw]
def toBox : Ball ≃ₜ ↥(box R.a) :=
  (Equiv.ofBijective (packBox R) (pack_bij R)).toHomeomorphOfContinuousClosed
    (packBox R).continuous (packBox R).continuous.isClosedMap
def chart : Ball ≃ₜ ↥R.ball :=
  let u : ↥(box R.a) ≃ₜ ↥R.region := R.e.homeomorphOfImageSubsetSource R.source rfl
  let v : ↥R.region ≃ₜ ↥R.ball := OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage _
  ((toBox R).trans u).trans v
lemma chart_apply (p : Ball) : (chart R p).val = (↑(R.e (coords R p)) : SphereBand.Space) := rfl
lemma cart_edge (w : PlaneDisk) :
    ‖w.val‖ = 1 ↔ |(cart w).1.val| = 1 ∨ |(cart w).2.val| = 1 := by
  rw [← cart_norm]
  obtain ⟨d,h⟩ := square.surjective (cart w)
  rw [← h]
  exact square_edge d
lemma chart_wall (p : Ball) : (chart R p).val ∈ R.exterior ↔ p ∈ wall := by
  change (↑(R.e (coords R p)) : SphereBand.Space) ∉ (↑) '' interior (R.e '' box R.a) ↔
    |p.1.val| = 1 ∨ ‖p.2.val‖ = 1
  rw [OnePoint.coe_injective.mem_set_image,chart_interior R.source (coords_mem R p),cart_edge]
  simp only [box,interior_prod_eq,interior_Icc,mem_prod,coords]
  rw [Stretch.inside along_mono along_first along_last,
    Stretch.inside (Stretch.trans_mono R.ha c_pos c_lt) (Stretch.trans_first c_pos c_lt)
      (Stretch.trans_last c_pos c_lt),
    Stretch.inside (height_mono R.ha) (height_first _) (height_last _)]
  tauto
def bit (b : Bool) : ℝ := if b then 1 else 0
lemma bit_mem (b : Bool) : bit b ∈ ({0,1} : Set ℝ) := by cases b <;> simp [bit]
lemma bits (x : ℝ) (hx : x ∈ ({0,1} : Set ℝ)) : ∃ b, bit b = x := by
  rcases hx with (h|h)
  · exact ⟨false,h.symm⟩
  · exact ⟨true,(show x = 1 from h).symm⟩
lemma coords_line (b : Bool) (u : J) : coords R (line b u) = ((along u.val,bit b),0) := by
  have h := cart_foot b
  have h₁ : (cart (foot b)).1.val = c*(sign b).val := congrArg Prod.fst h
  have h₂ : (cart (foot b)).2.val = 0 := congrArg Prod.snd h
  change ((along u.val,Stretch.trans R.a c (cart (foot b)).1.val),
    R.a * (cart (foot b)).2.val) = _
  rw [h₁,h₂,mul_zero]
  cases b <;> simp [sign,bit,Stretch.trans_lo c_pos,Stretch.trans_hi c_pos]
lemma chart_line (b : Bool) (u : J) :
    (chart R (line b u)).val = (↑(R.b (along u.val,bit b)) : SphereBand.Space) := by
  let p := (along u.val,bit b)
  have hp : p ∈ attachingEdges :=
    ⟨Stretch.within along_mono along_first along_last u,bit_mem b⟩
  have he : (widen R.ha).symm (p,0) = (p,0) :=
    Prod.ext (Prod.ext (compress_edge R.a p hp) rfl) rfl
  rw [chart_apply,coords_line]
  exact congrArg (fun z : E3 => (↑z : SphereBand.Space))
    ((congrArg R.e he.symm).trans (R.model p (edge_subset hp)))
lemma chart_branch (p : Ball) : (chart R p).val ∈ includeSet R.K ↔ p ∈ branch := by
  constructor
  · intro h
    have hr : (chart R p).val ∈ includeSet (R.e '' box R.a) ∩ includeSet R.K :=
      ⟨(chart R p).property,h⟩
    unfold includeSet at hr
    rw [← Set.image_inter OnePoint.coe_injective,R.k_in] at hr
    obtain ⟨_,⟨⟨x,y⟩,hp,rfl⟩,he⟩ := hr
    obtain ⟨b,hb⟩ := bits y hp.2
    obtain ⟨u,hu⟩ := Stretch.onto (show Continuous along by unfold along; fun_prop)
      along_first along_last x hp.1
    have eq : line b u = p := by
      apply (chart R).injective
      apply Subtype.ext
      rw [chart_line,hu,hb]
      exact he
    rw [← eq,line_union]
    cases b
    · exact Or.inl ⟨u,rfl⟩
    · exact Or.inr ⟨u,rfl⟩
  · have line_mem (b : Bool) (u : J) : (chart R (line b u)).val ∈ includeSet R.K := by
      rw [chart_line]
      have hp : (along u.val,bit b) ∈ attachingEdges :=
        ⟨Stretch.within along_mono along_first along_last u,bit_mem b⟩
      have h : R.b (along u.val,bit b) ∈ R.e '' box R.a ∩ R.K := by
        rw [R.k_in]
        exact mem_image_of_mem _ hp
      exact mem_image_of_mem _ h.2
    rw [line_union]
    rintro (⟨u,rfl⟩|⟨u,rfl⟩) <;> exact line_mem _ _
end
end Pillow
namespace Chiral.SmoothData
open SphereBand LensTower MatchBoundary Set
open DetectBoundary
variable (R : SmoothData)
structure Slices where
  front : R.MarkedBox (includeSet R.K)
  back : R.MarkedBox (includeSet R.J)
  seam : ∀ z : Pillow.Torus, back.e (Pillow.boundary z.swap) = front.e (Pillow.boundary z)
  initial : Pillow.Slice (front.q R.left)
  finalSlice : Pillow.Slice (back.q R.right)
namespace Slices
variable {R : SmoothData} (S : Slices R)
def F : R.TorusBox R.left := (S.front.sliced R.left R.before S.initial).choose
def G : R.TorusBox R.right := (S.back.sliced R.right R.after S.finalSlice).choose
def m : C(Pillow.Torus, ↥R.exterior) := (cut R.left R.exterior).comp S.F.j
def k : C(Pillow.Torus, ↥(R.right ⁻¹' R.exterior)) := Dual.swap S.G.j
lemma projected (z : Pillow.Torus) :
    (S.m z).val = (S.front.e (Pillow.boundary z)).val :=
  (S.front.sliced R.left R.before S.initial).choose_spec (Pillow.rim z)
lemma common : (cut R.right R.exterior).comp S.k = S.m := by
  apply map_ext
  intro z
  apply Subtype.ext
  exact ((S.back.sliced R.right R.after S.finalSlice).choose_spec (Pillow.rim z.swap)).trans
    ((congrArg Subtype.val (S.seam z)).trans (S.projected z).symm)
lemma reg : S.m ⁻¹' R.regular = Pillow.boundary ⁻¹' Pillow.branchᶜ := by
  ext z
  change S.m z ∈ R.regular ↔ Pillow.boundary z ∉ Pillow.branch
  rw [R.regularLeft,S.projected,S.front.branches]
lemma paths : PathConnectedSpace ↥(S.m ⁻¹' R.regular) := by
  rw [S.reg]
  exact Pillow.boundaryPaths
end Slices
end Chiral.SmoothData
namespace Pillow
section
open CapHomology.RealHandle
namespace Graph
lemma c_sq : c^2 = 1/2 := by unfold c; rw [scale_sq]; norm_num
lemma foot_re (b : Bool) : (foot b).val.re = c*(sign b).val := by
  cases b <;> simp [foot,sign,c]
lemma foot_im (b : Bool) : (foot b).val.im = 0 := rfl
lemma rim_second (s : S1) :
    (square (Dual.standard.q (s,1))).2.val = (unit (PiHandle.roundCircle s)).2 := by
  have h := square_apply (s,1)
  change plain (square (Dual.standard.q (s,1))) = (1 : ℝ) • unit (PiHandle.roundCircle s) at h
  rw [one_smul] at h
  exact congrArg Prod.snd h
lemma normalized (z : Circle) : (unit z).2 * ‖vec z‖ = y z := by
  change (‖vec z‖⁻¹ * y z) * ‖vec z‖ = y z
  rw [mul_right_comm,inv_mul_cancel₀ (vec_norm z),one_mul]
lemma norm_vec (z : Circle) : ‖vec z‖ = max |x z| |y z| := by
  rw [Prod.norm_def,norm_eq_abs,norm_eq_abs]
  rfl
lemma radius (r : I) (z : Circle) (he : r.val * scale (unit z).2 = c) :
    (r.val = |x z| ∧ c ≤ r.val) ∨ (r.val = c ∧ |x z| ≤ c) := by
  have h := congrArg (fun u : ℝ => u^2) he
  change (r.val * scale (unit z).2)^2 = c^2 at h
  rw [mul_pow,scale_sq,c_sq] at h
  have h' : r.val^2 * (‖vec z‖^2 + y z^2) = ‖vec z‖^2 := by
    rw [← normalized z,mul_pow]
    linear_combination 2 * ‖vec z‖^2 * h
  rw [norm_vec] at h'
  rcases le_total |y z| |x z| with hx|hy
  · rw [max_eq_left hx,sq_abs,circle,mul_one] at h'
    have e : r.val = |x z| := (sq_eq_sq₀ r.property.1 (abs_nonneg _)).mp
      (by rw [sq_abs,h'])
    have hi := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs,sq_abs] at hi
    exact Or.inl ⟨e,by nlinarith [c_sq,circle z,r.property.1,c_pos]⟩
  · rw [max_eq_right hy,sq_abs] at h'
    have hi := pow_le_pow_left₀ (abs_nonneg _) hy 2
    rw [sq_abs,sq_abs] at hi
    have hn : y z ^ 2 ≠ 0 := by nlinarith [circle z]
    have h2 : r.val^2 = 1/2 := mul_right_cancel₀ hn (by linarith)
    exact Or.inr ⟨(sq_eq_sq₀ r.property.1 c_pos.le).mp (h2.trans c_sq.symm),
      by nlinarith [c_pos,c_sq,circle z,sq_abs (x z),abs_nonneg (x z)]⟩
lemma outer (r : I) (d : ℝ) (z : Circle) (b : Bool)
    (he : r.val * (scale d * x z) = c * (sign b).val)
    (hi : r.val * (d * y z) = 0) :
    x z = (sign b).val ∧ y z = 0 ∧ r.val * scale d = c := by
  have hc := c_pos
  have hb := (abs_one _).mp (sign_abs b)
  have hn : c * (sign b).val ≠ 0 :=
    mul_ne_zero hc.ne' (by intro h; rw [h] at hb; norm_num at hb)
  have hr : r.val ≠ 0 := by intro h; rw [h,zero_mul] at he; exact hn he.symm
  have hy : y z = 0 := by
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left hr) with h|h
    · rw [h,show scale 0 = c from rfl,mul_left_comm] at he
      have ha := mul_left_cancel₀ hc.ne' he
      have he' : r.val ^ 2 * x z ^ 2 = 1 := by rw [← mul_pow,ha,hb]
      have hu : r.val ^ 2 ≤ 1 := by nlinarith [r.property.1,r.property.2]
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (x z)),circle z]
    · exact h
  have hx : x z ^ 2 = (sign b).val ^ 2 := by nlinarith [circle z]
  rw [← mul_assoc] at he
  have hq : r.val * scale d = c := by
    have hsq := congrArg (fun t : ℝ => t^2) he
    simp only [mul_pow,hx,hb,mul_one] at hsq
    rw [← mul_pow] at hsq
    exact (sq_eq_sq₀ (mul_nonneg r.property.1 (scale_pos _).le) hc.le).mp hsq
  rw [hq] at he
  exact ⟨mul_left_cancel₀ hc.ne' he,hy,hq⟩
lemma cone_re (p : wall) (r : I) :
    (cone (p,r)).2.val.re = r.val * p.val.2.val.re := by
  change (r.val • p.val.2.val).re = _
  rw [Complex.smul_re,smul_eq_mul]
lemma cone_im (p : wall) (r : I) :
    (cone (p,r)).2.val.im = r.val * p.val.2.val.im := by
  change (r.val • p.val.2.val).im = _
  rw [Complex.smul_im,smul_eq_mul]
lemma mark_re (s t : S1) :
    (mark (s,t)).val.2.val.re = scale (unit (PiHandle.roundCircle s)).2 *
      x (PiHandle.roundCircle t) := by
  rw [← rim_second]
  rfl
lemma mark_im (s t : S1) :
    (mark (s,t)).val.2.val.im = (unit (PiHandle.roundCircle s)).2 *
      y (PiHandle.roundCircle t) := by
  rw [← rim_second]
  rfl
lemma coordinates (b : Bool) (u : J) :
    ∃ (r : I) (z : Circle), r.val * scale (unit z).2 = c ∧
      (crossing b u).1.val = (sign b).val * r.val ∧
      (crossing b u).2.val.re = r.val * (c * x z) ∧ (crossing b u).2.val.im = 0 := by
  obtain ⟨⟨w,r⟩,h⟩ := cone_onto (line b u)
  obtain ⟨⟨s,t⟩,rfl⟩ := mark_onto w
  have he := congrArg (fun p : Ball => p.2.val.re) h
  have hi := congrArg (fun p : Ball => p.2.val.im) h
  change (cone (mark (s,t),r)).2.val.re = (foot b).val.re at he
  change (cone (mark (s,t),r)).2.val.im = (foot b).val.im at hi
  rw [cone_re,mark_re,foot_re] at he
  rw [cone_im,mark_im,foot_im] at hi
  obtain ⟨hx,hy,hs⟩ := outer r _ _ b he hi
  have ht := PiHandle.roundCircle.injective (eq_angle
    (hx.trans (tip_x b).symm) (hy.trans (tip_y b).symm))
  subst t
  have eq : crossing b u = cone (mark (tip b,s),r) := by
    change extend (line b u) = _
    rw [← h,extend_cone,rotate_mark]
    rfl
  refine ⟨r,PiHandle.roundCircle s,hs,?_⟩
  rw [eq,cone_re,cone_im,mark_re,mark_im,tip_unit]
  constructor
  · change r.val * (square (Dual.standard.q (tip b,1))).1.val = _
    rw [tip_square,mul_comm]
  · exact ⟨rfl,by simp⟩
def width (v : ℝ) := max c (sqrt (|v| / c))
lemma width_graph (b : Bool) (u : J) :
    |(crossing b u).2.val.re| ≤ c ∧ (crossing b u).2.val.im = 0 ∧
      (crossing b u).1.val = (sign b).val * width (crossing b u).2.val.re := by
  obtain ⟨r,z,h,hx,he,hi⟩ := coordinates b u
  have habs : |(crossing b u).2.val.re| = r.val * (c * |x z|) := by
    rw [he,abs_mul,abs_mul,abs_of_nonneg r.property.1,abs_of_nonneg c_pos.le]
  have hx1 : |x z| ≤ 1 := (Complex.abs_re_le_norm _).trans (Circle.norm_coe z).le
  have hc := c_pos
  refine ⟨?_,hi,?_⟩
  · rw [habs]
    exact (mul_le_of_le_one_left (mul_nonneg hc.le (abs_nonneg _)) r.property.2).trans
      (mul_le_of_le_one_right hc.le hx1)
  · have heq : width (crossing b u).2.val.re = r.val := by
      rw [width,habs,mul_left_comm,mul_div_cancel_left₀ _ hc.ne']
      rcases radius r z h with ⟨hr,ht⟩|⟨hr,ht⟩
      · rw [← hr,Real.sqrt_mul_self r.property.1,max_eq_right ht]
      · rw [hr,max_eq_left]
        exact (Real.sqrt_le_iff).mpr ⟨hc.le,by nlinarith⟩
    rw [heq,hx]
lemma covers_axis (b : Bool) (v : ℝ) (hv : |v| ≤ c) :
    ∃ u : J, (crossing b u).2.val.re = v := by
  let f (u : J) := (crossing b u).2.val.re
  have hf : Continuous f := by unfold f; fun_prop
  have hi : IsPreconnected (Set.range f) := by
    have : PreconnectedSpace ↥J := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
    exact isPreconnected_range hf
  have h₁ : -c ∈ Set.range f := by
    refine ⟨sign false,?_⟩
    change (crossing b (sign false)).2.val.re = _
    rw [crossing_end]
    change (foot false).val.re = _
    rw [foot_re]
    exact mul_neg_one _
  have h₂ : c ∈ Set.range f := by
    refine ⟨sign true,?_⟩
    change (crossing b (sign true)).2.val.re = _
    rw [crossing_end]
    change (foot true).val.re = _
    rw [foot_re]
    exact mul_one _
  exact hi.ordConnected.out h₁ h₂ (abs_le.mp hv)
lemma graph (b : Bool) (p : Ball) :
    p ∈ Set.range (crossing b) ↔ |p.2.val.re| ≤ c ∧ p.2.val.im = 0 ∧
      p.1.val = (sign b).val * width p.2.val.re := by
  constructor
  · rintro ⟨u,rfl⟩
    exact width_graph b u
  · rintro ⟨hv,hi,he⟩
    obtain ⟨u,hu⟩ := covers_axis b _ hv
    obtain ⟨_,hi',he'⟩ := width_graph b u
    rw [hu] at he'
    exact ⟨u,Prod.ext (Subtype.ext (he'.trans he.symm))
      (Subtype.ext (Complex.ext hu (hi'.trans hi.symm)))⟩
end Graph
section
open Set Chiral SphereBand BandCharts ChiralBand
namespace Free
def onAxis (v : ℝ) (hv : |v| ≤ 1) : PlaneDisk := by
  refine ⟨⟨v,0⟩,mem_closedBall_zero_iff.mpr ?_⟩
  have h : ‖(⟨v,0⟩ : ℂ)‖^2 = v^2 := by rw [sq]; simp
  nlinarith [(abs_le.mp hv).1,(abs_le.mp hv).2]
lemma choose_sign (v : ℝ) : ∃ b, |v| * (sign b).val = v := by
  rcases le_total 0 v with h|h
  · exact ⟨true,by simp [sign,abs_of_nonneg h]⟩
  · exact ⟨false,by simp [sign,abs_of_nonpos h]⟩
lemma cart_onAxis (v : ℝ) (hv : |v| ≤ 1) : plain (cart (onAxis v hv)) = (v,0) := by
  obtain ⟨b,hb⟩ := choose_sign v
  let r : I := ⟨|v|,abs_nonneg _,hv⟩
  have h : asCore.symm (Ordinary.polar (tip b) r) = onAxis v hv := by
    apply Subtype.ext
    change Complex.orthonormalBasisOneI.repr.symm (|v| • (tip b).val) = _
    rw [map_smul]
    change |v| • (PiHandle.roundCircle (tip b) : ℂ) = _
    apply Complex.ext
    · rw [Complex.smul_re,smul_eq_mul]
      change |v| * x (PiHandle.roundCircle (tip b)) = v
      rw [tip_x,hb]
    · rw [Complex.smul_im,smul_eq_mul]
      change |v| * y (PiHandle.roundCircle (tip b)) = 0
      rw [tip_y,mul_zero]
  rw [← h,cart_polar]
  change |v| • unit (PiHandle.roundCircle (tip b)) = _
  rw [tip_unit]
  exact Prod.ext hb (mul_zero _)
lemma axis (w : PlaneDisk) (v : ℝ) :
    plain (cart w) = (v,0) ↔ w.val.re = v ∧ w.val.im = 0 := by
  constructor
  · intro h
    have hv : |v| ≤ 1 := by
      have e : (cart w).1.val = v := congrArg Prod.fst h
      exact e ▸ abs_le.mpr (cart w).1.property
    have he : w = onAxis v hv := cart.injective (plain_inj (h.trans (cart_onAxis v hv).symm))
    rw [he]
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,hi⟩
    have hv := (Complex.abs_re_le_norm w.val).trans (mem_closedBall_zero_iff.mp w.property)
    have he : w = onAxis w.val.re hv := Subtype.ext (Complex.ext rfl hi)
    exact (congrArg (fun z => plain (cart z)) he).trans (cart_onAxis _ _)
variable (R : SmoothData)
lemma band_coord (p : Ball) : (chart R p).val ∈ includeSet R.J ↔
    ∃ b : Bool, ∃ y ∈ Icc (0:ℝ) 1,
      coords R p = (widen R.ha).symm ((bit b,y),0) := by
  constructor
  · intro h
    have hr : (chart R p).val ∈ includeSet (R.e '' box R.a) ∩ includeSet R.J :=
      ⟨(chart R p).property,h⟩
    unfold includeSet at hr
    rw [← Set.image_inter OnePoint.coe_injective,R.j_in] at hr
    obtain ⟨_,⟨⟨x,y⟩,hp,rfl⟩,he⟩ := hr
    obtain ⟨b,hb⟩ := bits x hp.1
    refine ⟨b,y,hp.2,?_⟩
    rw [hb]
    have hs := free_subset hp
    apply R.e.injOn (R.source (coords_mem R p)) (R.source (inward R.ha hs).1)
    rw [R.model _ hs]
    exact OnePoint.coe_injective he.symm
  · rintro ⟨b,y,hy,h⟩
    have hp : (bit b,y) ∈ freeEdges := ⟨bit_mem b,hy⟩
    rw [chart_apply,h,R.model _ (free_subset hp)]
    have hx : R.b (bit b,y) ∈ R.e '' box R.a ∩ R.J := by
      rw [R.j_in]
      exact mem_image_of_mem _ hp
    exact mem_image_of_mem _ hx.2
lemma compressed (t y : ℝ) (b : Bool) :
    along t = compress R.a ((bit b,y),0) ↔
      t = (sign b).val * (1 / (1+2*R.a*bulge y)) := by
  have hn := bulge_nn y
  have ha := R.ha
  have hd : 1+2*R.a*bulge y ≠ 0 := by positivity
  cases b <;> simp only [along,compress,bit,sign,Bool.false_eq_true,ite_false,ite_true] <;>
    constructor <;> intro h <;> field_simp [hd] at h ⊢ <;> linarith
lemma trans_inside (v : ℝ) :
    Stretch.trans R.a c v ∈ Icc (0:ℝ) 1 ↔ |v| ≤ c := by
  have h := Stretch.trans_mono R.ha c_pos c_lt
  rw [mem_Icc,abs_le]
  exact and_congr
    ((show 0 ≤ Stretch.trans R.a c v ↔ Stretch.trans R.a c (-c) ≤ Stretch.trans R.a c v
      by rw [Stretch.trans_lo c_pos]).trans h.le_iff_le)
    ((show Stretch.trans R.a c v ≤ 1 ↔ Stretch.trans R.a c v ≤ Stretch.trans R.a c c
      by rw [Stretch.trans_hi c_pos]).trans h.le_iff_le)
lemma free (p : Ball) : (chart R p).val ∈ includeSet R.J ↔
    |p.2.val.re| ≤ c ∧ p.2.val.im = 0 ∧
      ∃ b : Bool, p.1.val = (sign b).val *
        (1/(1+2*R.a*bulge (Stretch.trans R.a c p.2.val.re))) := by
  rw [band_coord]
  constructor
  · rintro ⟨b,y,hy,h⟩
    have hz : R.a * (cart p.2).2.val = 0 := congrArg Prod.snd h
    have hzero := (mul_eq_zero.mp hz).resolve_left R.ha.ne'
    have he := (axis p.2 (cart p.2).1.val).mp (Prod.ext rfl hzero)
    have ht : Stretch.trans R.a c (cart p.2).1.val = y :=
      congrArg (fun z : A => z.1.2) h
    have hu : along p.1.val = compress R.a ((bit b,y),0) :=
      congrArg (fun z : A => z.1.1) h
    rw [he.1]
    refine ⟨(trans_inside R _).mp (ht.symm ▸ hy),he.2,b,?_⟩
    rw [ht]
    exact (compressed R _ _ _).mp hu
  · rintro ⟨hv,hi,b,h⟩
    have he := (axis p.2 p.2.val.re).mpr ⟨rfl,hi⟩
    have he₁ : (cart p.2).1.val = p.2.val.re := congrArg Prod.fst he
    have he₂ : (cart p.2).2.val = 0 := congrArg Prod.snd he
    refine ⟨b,_,(trans_inside R _).mpr hv,?_⟩
    refine Prod.ext (Prod.ext ((compressed R _ _ _).mpr h) ?_) ?_
    · exact congrArg (Stretch.trans R.a c) he₁
    · change R.a * (cart p.2).2.val = 0
      rw [he₂,mul_zero]
end Free
end
end
section
open Filter
namespace Adjust
open Stretch
def slope (a b : ℝ) : ℝ := 1 + (a-b)/(1-a)
def tailPart (a b t : ℝ) := (t - clamp a t) * slope a b
def shift (a b t : ℝ) := clamp a t * (b/a) + tailPart a b t
variable {a b : ℝ}
lemma slope_eq (he : a = 1 ↔ b = 1) :
    (1-a) * slope a b = 1-b := by
  by_cases h : a = 1
  · simp [h,he.mp h]
  · unfold slope
    field_simp [sub_ne_zero.mpr (Ne.symm h)]
    ring
lemma slope_pos (ha : a ≤ 1) (hb : b ≤ 1) (he : a = 1 ↔ b = 1) :
    0 < slope a b := by
  rcases ha.eq_or_lt with h | h
  · simp [slope,h]
  · have hh : b < 1 := lt_of_le_of_ne hb (he.not.mp h.ne)
    have h' := slope_eq he
    exact pos_of_mul_pos_right (h'.symm ▸ sub_pos.mpr hh) (sub_nonneg.mpr h.le)
lemma strict (ha : 0 < a ∧ a ≤ 1) (hb : 0 < b ∧ b ≤ 1) (he : a = 1 ↔ b = 1) :
    StrictMono (shift a b) := by
  intro x y h
  have h₁ := clamp_mono a h.le
  have h₂ : x - clamp a x ≤ y - clamp a y := rest_mono a h.le
  have h₃ := slope_pos ha.2 hb.2 he
  have h₄ := div_pos hb.1 ha.1
  unfold shift tailPart
  rcases h₁.eq_or_lt with e | e
  · rw [e]
    exact add_lt_add_right (mul_lt_mul_of_pos_right (by linarith) h₃) _
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_right e h₄)
      (mul_le_mul_of_nonneg_right h₂ h₃.le)
lemma one (ha : 0 < a ∧ a ≤ 1) (he : a = 1 ↔ b = 1) :
    shift a b 1 = 1 := by
  rw [shift,tailPart,clamp,min_eq_right ha.2,max_eq_right (by linarith [ha.1]),slope_eq he]
  rw [mul_comm a,div_mul_cancel₀ _ ha.1.ne']
  ring
lemma neg_one (ha : 0 < a ∧ a ≤ 1) (he : a = 1 ↔ b = 1) :
    shift a b (-1) = -1 := by
  rw [shift,tailPart,clamp,min_eq_left (by linarith [ha.1]),
      max_eq_left (by linarith [ha.2]),show -1 - -a = -(1-a) by ring,neg_mul (1-a),slope_eq he,neg_mul]
  rw [mul_comm a,div_mul_cancel₀ _ ha.1.ne']
  ring
lemma at_mark (ha : 0 < a) (b : ℝ) (s : Bool) :
    shift a b ((sign s).val * a) = (sign s).val * b := by
  cases s
  · simp [sign,shift,tailPart,clamp,min_eq_left (by linarith : -a ≤ a)]
    field_simp
  · simp [sign,shift,tailPart,clamp,max_eq_right (by linarith : -a ≤ a)]
    field_simp
lemma tail_bound (ha : 0 < a ∧ a ≤ 1) (hb : 0 < b ∧ b ≤ 1) (he : a = 1 ↔ b = 1)
    (t : J) : ‖tailPart a b t.val‖ ≤ 1-b := by
  have hu : |t.val - clamp a t.val| ≤ 1-a := by
    have h0 := t.property.1
    have h1 := t.property.2
    have h2 := ha.1
    have h3 := ha.2
    rw [abs_le]
    simp only [clamp,max_def,min_def]
    split_ifs <;> constructor <;> linarith
  rw [norm_eq_abs,tailPart,abs_mul,abs_of_pos (slope_pos ha.2 hb.2 he),← slope_eq he]
  exact mul_le_mul_of_nonneg_right hu (slope_pos ha.2 hb.2 he).le
variable (f g : C(↥PlaneDisk,ℝ)) (hf : ∀ z, 0 < f z ∧ f z ≤ 1)
    (hg : ∀ z, 0 < g z ∧ g z ≤ 1) (he : ∀ z, f z = 1 ↔ g z = 1)
include hf hg he
lemma tail_cont : Continuous (fun p : Ball => tailPart (f p.2) (g p.2) p.1.val) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases h : f p.2 = 1
  · have hh := (he _).mp h
    have hz : tailPart (f p.2) (g p.2) p.1.val = 0 := by
      have ht := tail_bound (hf p.2) (hg p.2) (he p.2) p.1
      rw [hh,sub_self] at ht
      rw [hh]
      exact norm_eq_zero.mp (le_antisymm ht (norm_nonneg _))
    unfold ContinuousAt
    simp only [hz]
    apply squeeze_zero_norm (fun q : Ball => tail_bound (hf q.2) (hg q.2) (he q.2) q.1)
    have hc : Continuous (fun q : Ball => 1 - g q.2) := by fun_prop
    simpa [hh,ContinuousAt] using hc.continuousAt (x := p)
  · have h' : 1 - f p.2 ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    unfold tailPart clamp slope
    fun_prop (disch := exact h')
lemma shift_cont : Continuous (fun p : Ball => shift (f p.2) (g p.2) p.1.val) := by
  unfold shift
  apply Continuous.add _ (tail_cont f g hf hg he)
  unfold clamp
  fun_prop (disch := exact fun p => (hf p.2).1.ne')
def mapBall : C(Ball,Ball) where
  toFun p := (⟨shift (f p.2) (g p.2) p.1.val,
    Stretch.within (strict (hf _) (hg _) (he _)) (neg_one (hf _) (he _))
    (one (hf _) (he _)) p.1⟩,p.2)
  continuous_toFun := ((shift_cont f g hf hg he).subtype_mk _).prodMk continuous_snd
lemma bijective : Bijective (mapBall f g hf hg he) := by
  constructor
  · rintro ⟨x,z⟩ ⟨y,w⟩ h
    have hw : z = w := congrArg Prod.snd h
    subst w
    have hxy : shift (f z) (g z) x.val = shift (f z) (g z) y.val :=
      congrArg (fun p : Ball => p.1.val) h
    exact Prod.ext (Subtype.ext ((strict (hf z) (hg z) (he z)).injective hxy)) rfl
  · rintro ⟨x,z⟩
    have hc : Continuous (shift (f z) (g z)) := by
      unfold shift tailPart clamp
      fun_prop
    obtain ⟨y,hy⟩ := Stretch.onto hc (neg_one (hf z) (he z))
      (one (hf z) (he z)) x.val x.property
    exact ⟨(y,z),Prod.ext (Subtype.ext hy) rfl⟩
end Adjust
end
section
open BandCharts
namespace Widths
open Stretch
def v (z : PlaneDisk) := clamp c z.val.re
def target (R : Chiral.SmoothData) (u : ℝ) :=
  1/(1+2*R.a*bulge (trans R.a c u))
lemma v_le (z : PlaneDisk) : |v z| ≤ c := by
  rw [abs_le]
  exact ⟨le_max_left _ _,max_le (by linarith [c_pos]) (min_le_right _ _)⟩
lemma width_bounds {u : ℝ} (hu : |u| ≤ c) : 0 < Graph.width u ∧ Graph.width u ≤ 1 :=
  ⟨lt_of_lt_of_le c_pos (le_max_left _ _),max_le c_lt.le
    ((Real.sqrt_le_iff).mpr ⟨by norm_num,by simpa using (div_le_one c_pos).mpr hu⟩)⟩
lemma width_one {u : ℝ} (_hu : |u| ≤ c) : Graph.width u = 1 ↔ |u| = c := by
  constructor
  · intro h
    have hs : sqrt (|u|/c) = 1 := by
      have ht : sqrt (|u|/c) ≤ 1 := (le_max_right _ _).trans h.le
      exact le_antisymm ht ((le_max_iff.mp h.ge).resolve_left (not_le.mpr c_lt))
    have hh := sq_sqrt (div_nonneg (abs_nonneg u) c_pos.le)
    rw [hs,one_pow] at hh
    exact (div_eq_one_iff_eq c_pos.ne').mp hh.symm
  · intro h
    unfold Graph.width
    rw [h,div_self c_pos.ne',Real.sqrt_one,max_eq_right c_lt.le]
variable (R : Chiral.SmoothData)
lemma denominator (u : ℝ) : 1 ≤ 1+2*R.a*bulge (trans R.a c u) := by
  have := R.ha
  have := bulge_nn (trans R.a c u)
  exact le_add_of_nonneg_right (by positivity)
lemma target_bounds (u : ℝ) : 0 < target R u ∧ target R u ≤ 1 := by
  have h := denominator R u
  have hp : 0 < 1+2*R.a*bulge (trans R.a c u) := by linarith
  exact ⟨div_pos one_pos hp,(div_le_one hp).mpr h⟩
lemma target_one (u : ℝ) : target R u = 1 ↔ |u| = c := by
  have hh : 1+2*R.a*bulge (trans R.a c u) ≠ 0 := by linarith [denominator R u]
  rw [target,div_eq_one_iff_eq hh,eq_comm,add_eq_left,mul_eq_zero_iff_left
    (mul_ne_zero (by norm_num) R.ha.ne'),bulge_zero,abs_eq c_pos.le]
  have h := (trans_mono R.ha c_pos c_lt).injective
  change (trans R.a c u = 0 ∨ trans R.a c u = 1) ↔ _
  rw [← trans_lo (a := R.a) c_pos,← trans_hi (a := R.a) c_pos,h.eq_iff,h.eq_iff,or_comm]
def f : C(↥PlaneDisk,ℝ) := ⟨fun z => (Graph.width (v z)),by
  unfold Graph.width v clamp
  fun_prop⟩
def g : C(↥PlaneDisk,ℝ) := ⟨fun z => (target R (v z)),by
  have hc := bulge_smooth.continuous
  have ht := trans_cont R.a c
  have hd : ∀ z : PlaneDisk, 1+2*R.a*bulge (trans R.a c (v z)) ≠ 0 :=
    fun z => by linarith [denominator R (v z)]
  unfold target v clamp
  fun_prop (disch := exact hd)⟩
lemma f_bounds (z : PlaneDisk) : 0 < f z ∧ f z ≤ 1 :=
  width_bounds (v_le z)
lemma g_bounds (z : PlaneDisk) : 0 < g R z ∧ g R z ≤ 1 :=
  target_bounds R _
lemma coincide (z : PlaneDisk) : f z = 1 ↔ g R z = 1 :=
  (width_one (v_le z)).trans (target_one R _).symm
open Adjust SphereBand Set
def reparam : Ball ≃ₜ Ball :=
  let m := mapBall f (g R) f_bounds (g_bounds R) (coincide R)
  (Equiv.ofBijective m (bijective f (g R) f_bounds (g_bounds R) (coincide R))).toHomeomorphOfContinuousClosed
    m.continuous m.continuous.isClosedMap
lemma match_mark (p : Ball) (b : Bool) (hv : |p.2.val.re| ≤ c) :
    (reparam R p).1.val = (sign b).val * target R p.2.val.re ↔
      p.1.val = (sign b).val * Graph.width p.2.val.re := by
  have e : shift (f p.2) (g R p.2) p.1.val =
      shift (f p.2) (g R p.2) ((sign b).val * f p.2) ↔ p.1.val = (sign b).val * f p.2 :=
    (strict (f_bounds p.2) (g_bounds R p.2) (coincide R p.2)).injective.eq_iff
  rw [at_mark (f_bounds p.2).1] at e
  have h : v p.2 = p.2.val.re := by
    rw [v,clamp,min_eq_left (abs_le.mp hv).2,max_eq_right (abs_le.mp hv).1]
  rw [← h]
  exact e
lemma wall_change (p : Ball) : reparam R p ∈ wall ↔ p ∈ wall := by
  let j := shift (f p.2) (g R p.2)
  have hi : Injective j := (strict (f_bounds _) (g_bounds R _) (coincide R _)).injective
  change (|j p.1.val| = 1 ∨ ‖p.2.val‖ = 1) ↔ (|p.1.val| = 1 ∨ ‖p.2.val‖ = 1)
  rw [abs_eq zero_le_one,abs_eq zero_le_one]
  have h : j 1 = 1 := one (f_bounds _) (coincide R _)
  have h' : j (-1) = -1 := neg_one (f_bounds _) (coincide R _)
  have fixed (x : ℝ) (hx : j x = x) : j p.1.val = x ↔ p.1.val = x :=
    ⟨fun e => hi (e.trans hx.symm),fun e => (congrArg j e).trans hx⟩
  exact or_congr (or_congr (fixed 1 h) (fixed (-1) h')) Iff.rfl
def front : Ball ≃ₜ ↥R.ball := (reparam R).trans (chart R)
lemma wall_iff (p : Ball) : (front R p).val ∈ R.exterior ↔ p ∈ wall :=
  (chart_wall R _).trans (wall_change R p)
lemma old (p : Ball) : (front R p).val ∈ includeSet R.K ↔ p ∈ branch := by
  refine (chart_branch R (reparam R p)).trans ?_
  rw [straight,straight]
  rfl
lemma moved (p : Ball) : (front R p).val ∈ includeSet R.J ↔ p ∈ other := by
  refine (Free.free R (reparam R p)).trans ?_
  rw [crossing_union,mem_union,Graph.graph,Graph.graph]
  constructor
  · rintro ⟨hv,hi,b,h⟩
    have he := (match_mark R p b hv).mp h
    cases b
    · exact Or.inl ⟨hv,hi,he⟩
    · exact Or.inr ⟨hv,hi,he⟩
  · rintro (⟨hv,hi,he⟩|⟨hv,hi,he⟩)
    · exact ⟨hv,hi,false,(match_mark R p false hv).mpr he⟩
    · exact ⟨hv,hi,true,(match_mark R p true hv).mpr he⟩
end Widths
end
end Pillow
namespace Chiral.SmoothData
section
open SphereBand LensTower MatchBoundary Set
section
abbrev RegularBall := ↥(Pillow.branchᶜ : Set Pillow.Ball)
local instance : LocallyPathConnectedSpace RegularBall := Pillow.regularLocal
lemma twist {Y : Type} [TopologicalSpace Y] (A : Slit.Atlas RegularBall)
    (f : C(Y,Pillow.Ball)) (N : Bool → Set Pillow.Ball)
    (he : ∀ i, A.test i = Subtype.val ⁻¹' N i)
    (hn : ∀ i, ∀ s : C(↥(N i ∩ Pillow.branchᶜ),Y), (∀ z, f (s z) = z.val) → False) :
    Slit.Twists A (cut f Pillow.branchᶜ) := by
  intro i g hg
  let r : C(↥(N i ∩ Pillow.branchᶜ),↥(A.test i)) :=
    ⟨fun z ↦ ⟨⟨z.val,z.property.2⟩,by rw [he]; exact z.property.1⟩,
      by apply subtype_mk; exact continuous_subtypeVal.subtype_mk _⟩
  let s : C(↥(N i ∩ Pillow.branchᶜ),Y) :=
    ⟨fun z ↦ (g (r z)).val,continuous_subtypeVal.comp (g.continuous.comp r.continuous)⟩
  exact hn i s (fun z ↦ congrArg Subtype.val (hg (r z)))
lemma footInterior (i : Bool) : (Pillow.middle,Pillow.foot i) ∉ Pillow.wall := by
  intro h
  rcases h with h|h
  · exact zero_ne_one ((abs_zero : |(0 : ℝ)| = 0).symm.trans h)
  · have hh := Pillow.cart_norm (Pillow.foot i)
    rw [Pillow.cart_foot,Prod.norm_def,norm_eq_abs,abs_mul,Pillow.sign_abs,mul_one,
      norm_zero,abs_of_pos Pillow.c_pos,max_eq_left Pillow.c_pos.le] at hh
    exact Pillow.c_lt.ne (hh.trans h)
variable {R : SmoothData} {K : Set Space}
lemma MarkedBox.slice (B : MarkedBox R K) (p : C(L9,Space)) (hp : IsDouble K p)
    (A : Slit.Atlas RegularBall)
    (N : Bool → Set Pillow.Ball) (ho : ∀ i, IsOpen (N i))
    (hm : ∀ i, (Pillow.middle,Pillow.foot i) ∈ N i)
    (he : ∀ i, A.test i = Subtype.val ⁻¹' N i) : Pillow.Slice (B.q p) := by
  have hf := twist A Pillow.proj N he (fun i ↦ Pillow.noSection i (N i) (ho i) (hm i))
  have ht := twist A (B.q p) N he (fun i ↦ B.noSection p hp (ho i) (hm i)
    (by rw [Pillow.straight]; cases i <;> simp) (footInterior i))
  have two (y : RegularBall) : card (cut (B.q p) Pillow.branchᶜ ⁻¹' {y}) = 2 :=
    (card_congr (fibres _ _ _)).trans ((card_congr (B.fibreMap p y.val)).trans
      (hp.2.2.2.2.1 _ ((not_congr (B.branches _)).mpr y.property)))
  obtain ⟨E,hE⟩ := Slit.matching Pillow.double.sheets (B.cover p hp) Pillow.double.two two hf ht
  have hm' (z : Pillow.OpenAnnulus) :
      Pillow.proj (Pillow.axes.symm (Pillow.middle,z.val)) ∈ Pillow.branchᶜ := by
    rw [Pillow.proj_axes]
    exact z.property
  let r : C(Pillow.OpenAnnulus,Pillow.OpenSolid) :=
    ⟨fun z ↦ ⟨_,hm' z⟩,
      (Pillow.axes.symm.continuous.comp
        (continuous_const.prodMk continuous_subtypeVal)).subtype_mk _⟩
  refine ⟨⟨fun z ↦ (E (r z)).val,continuous_subtypeVal.comp (E.continuous.comp r.continuous)⟩,?_,?_⟩
  · intro a b h
    have e := E.injective (Subtype.ext h)
    have t := Pillow.axes.symm.injective (congrArg Subtype.val e)
    exact Subtype.ext (congrArg Prod.snd t)
  · intro z
    exact (congrArg Subtype.val (hE (r z))).trans (Pillow.proj_axes _ _ _)
end
def tangles (R : SmoothData) : Slices R := by
  have := Pillow.regularLocal
  let A : R.MarkedBox (includeSet R.K) :=
    ⟨Pillow.Widths.front R,Pillow.Widths.wall_iff R,Pillow.Widths.old R⟩
  let B : R.MarkedBox (includeSet R.J) :=
    ⟨Pillow.turn.trans A.e,fun p => (A.wall _).trans (Pillow.turn_wall_iff p),
      fun p => (Pillow.Widths.moved R (Pillow.turn p)).trans Pillow.turn.injective.mem_set_image⟩
  refine ⟨A,B,?_,
    A.slice R.left R.before Pillow.regularAtlas Pillow.half Pillow.half_open
      Pillow.half_mem Pillow.half_eq,
    B.slice R.right R.after Pillow.regularAtlas Pillow.half Pillow.half_open
      Pillow.half_mem Pillow.half_eq⟩
  intro z
  change A.e (Pillow.turn (Pillow.boundary z.swap)) = _
  rw [Pillow.turn_boundary,Prod.swap_swap]
end
section
open SphereBand Pillow Set NormedSpace
open scoped Classical
variable (R : SmoothData)
def midArc (b : Bool) : SphereBand.Space := (chart R (line b middle)).val
lemma mid_in (b : Bool) : R.midArc b ∈ includeSet R.K := by
  rw [midArc,chart_branch,straight]
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl
lemma mid_out (b : Bool) : R.midArc b ∉ R.exterior := by
  rw [midArc,chart_wall,wall_line]
  simp [middle]
lemma mid_ne : R.midArc false ≠ R.midArc true := fun h =>
  distinct (congrArg Prod.snd ((chart R).injective (Subtype.ext h)))
def avoid : Set Ball := {p | p.1 = middle ∨ ‖p.2.val‖ = 1}
lemma avoid_closed : IsClosed avoid :=
  (isClosed_eq continuous_fst continuous_const).union
    (isClosed_eq (by fun_prop : Continuous fun p : Ball => ‖p.2.val‖) continuous_const)
def caps : Set SphereBand.Space :=
  ((fun p => (chart R p).val) '' avoid)ᶜ
lemma caps_open : IsOpen R.caps :=
  (avoid_closed.isCompact.image (continuous_subtypeVal.comp (chart R).continuous)).isClosed.isOpen_compl
lemma caps_knot (x : SphereBand.Space) (hx : x ∈ includeSet R.K)
    (hp : x ≠ R.midArc false) (hq : x ≠ R.midArc true) : x ∈ R.caps := by
  rintro ⟨z,hz,rfl⟩
  rw [chart_branch,line_union] at hx
  have e (b : Bool) (u : Pillow.J) (h : line b u ∈ avoid) : u = middle := by
    rcases h with e|e
    · exact e
    · have he := (wall_line b middle).mp (Or.inr e)
      simp [middle] at he
  rcases hx with ⟨u,rfl⟩|⟨u,rfl⟩
  · exact hp (by rw [e false u hz]; rfl)
  · exact hq (by rw [e true u hz]; rfl)
def halves : Set ↥R.caps := Subtype.val ⁻¹' R.ball
def insideCoords (x : R.halves) := (chart R).symm ⟨x.val.val,x.prop⟩
lemma restore (x : R.halves) : (chart R (R.insideCoords x)).val = x.val.val :=
  congrArg Subtype.val ((chart R).apply_symm_apply _)
lemma avoids (x : R.halves) : R.insideCoords x ∉ avoid :=
  fun e => x.val.prop ⟨_,e,R.restore x⟩
lemma noncentral (x : R.halves) : (R.insideCoords x).1.val ≠ 0 :=
  fun e => R.avoids x (Or.inl (Subtype.ext e))
def endCoord (x : R.halves) : Pillow.J := ⟨NormedSpace.normalize (R.insideCoords x).1.val,by
  have hn := norm_normalize (R.noncentral x)
  rw [norm_eq_abs] at hn
  exact abs_le.mp hn.le⟩
lemma end_cont : Continuous R.endCoord := by
  have hu : Continuous (fun x => (R.insideCoords x).1.val) := by unfold insideCoords; fun_prop
  apply subtype_mk
  unfold NormedSpace.normalize
  exact (hu.norm.inv₀ fun x => norm_ne_zero_iff.mpr (R.noncentral x)).smul hu
def capImage (x : R.halves) : SphereBand.Space :=
  (chart R (R.endCoord x,(R.insideCoords x).2)).val
lemma cap_in (x : R.halves) : R.capImage x ∈ R.exterior := by
  rw [capImage,chart_wall]
  exact Or.inl ((norm_eq_abs _).symm.trans (norm_normalize (R.noncentral x)))
lemma cap_fixed (x : R.halves) (h : x.val.val ∈ R.exterior) : R.capImage x = x.val.val := by
  rw [← R.restore x,chart_wall] at h
  have he : R.endCoord x = (R.insideCoords x).1 :=
    Subtype.ext (normalize_eq_self_of_norm_eq_one
      ((norm_eq_abs _).trans (h.resolve_right fun hn => R.avoids x (Or.inr hn))))
  rw [capImage,he,Prod.mk.eta,R.restore]
lemma cap_knot (x : R.halves) : R.capImage x ∈ includeSet R.K ↔ x.val.val ∈ includeSet R.K := by
  rw [← R.restore x,capImage,chart_branch,chart_branch,straight,straight]
def pushCap (x : R.caps) : SphereBand.Space :=
  if h : x ∈ R.halves then R.capImage ⟨x,h⟩ else x.val
lemma push_fixed (x : R.caps) (h : x.val ∈ R.exterior) : R.pushCap x = x.val := by
  unfold pushCap
  split
  · exact R.cap_fixed _ h
  · rfl
lemma push_exterior (x : R.caps) : R.pushCap x ∈ R.exterior := by
  unfold pushCap
  split
  · exact R.cap_in _
  · exact (show x.val ∈ R.ball ∪ R.exterior by rw [R.covers]; trivial).resolve_left (by assumption)
lemma push_rim (x : R.caps) (h : x.val ∉ R.exterior) : R.pushCap x ∈ R.ball := by
  have hx : x ∈ R.halves :=
    (show x.val ∈ R.ball ∪ R.exterior by rw [R.covers]; trivial).resolve_right h
  rw [pushCap,dite_eq_left hx]
  exact (chart R _).prop
lemma push_knot (x : R.caps) : R.pushCap x ∈ includeSet R.K ↔ x.val ∈ includeSet R.K := by
  unfold pushCap
  split
  · exact R.cap_knot _
  · rfl
lemma push_cont : Continuous R.pushCap := by
  have h₁ : ContinuousOn R.pushCap R.halves := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : R.halves.domRestrict R.pushCap = R.capImage :=
      funext fun x => dite_eq_left x.prop
    rw [he]
    have hi : Continuous R.insideCoords := by unfold insideCoords; fun_prop
    exact continuous_subtypeVal.comp ((chart R).continuous.comp (R.end_cont.prodMk hi.snd))
  have h₂ : ContinuousOn R.pushCap (Subtype.val ⁻¹' R.exterior) :=
    continuous_subtypeVal.continuousOn.congr fun x hx => R.push_fixed x hx
  have hc := h₁.union_of_isClosed h₂ (R.closedBall.preimage continuous_subtypeVal)
    (R.closedExterior.preimage continuous_subtypeVal)
  unfold halves at hc
  rw [← preimage_union,R.covers,preimage_univ,continuousOn_univ] at hc
  exact hc
end
end Chiral.SmoothData
namespace DetectBoundary
open Set MatchBoundary PiHandle
variable {W Z : Type} [TopologicalSpace W] [TopologicalSpace Z]
def Moves (U K : Set W) : Prop :=
  ∃ V : Set W, IsOpen V ∧ (∀ w, w ∈ U ∨ w ∈ V) ∧
    ∃ H : C(I × ↥V,W), (∀ x, H (0,x) ∈ K) ∧ (∀ x, H (1,x) = x.val) ∧
      ∀ t x, x.val ∈ U → H (t,x) ∈ U
lemma Moves.homotopy {U K : Set W} (ht : Moves U K) (m : C(Z,W)) (hs : K ⊆ range m) :
    ∃ V : Set W, IsOpen V ∧ (∀ w, w ∈ U ∨ w ∈ V) ∧
    ∃ r : C(↥(punctured U V), ↥(range (cut m U))),
    ((incl (range (cut m U))).comp r).Homotopic (incl (punctured U V)) := by
  obtain ⟨V,hv,hcov,H,h0,h1,hr⟩ := ht
  let A := ↥(punctured U V)
  let j : C(A,↥V) := ⟨fun x => ⟨x.val.val,x.prop⟩,
    (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _⟩
  let f : C(I × A,↥U) := ⟨fun z => ⟨H (z.1,j z.2),hr _ _ z.2.val.prop⟩,
    (H.continuous.comp (continuous_fst.prodMk (j.continuous.comp continuous_snd))).subtype_mk _⟩
  have hf (x : A) : f (0,x) ∈ range (cut m U) := by
    obtain ⟨z,hz⟩ := hs (h0 (j x))
    exact ⟨⟨z,show m z ∈ U by rw [hz]; exact (f (0,x)).prop⟩,Subtype.ext hz⟩
  let r : C(A,↥(range (cut m U))) := ⟨fun x => ⟨f (0,x),hf x⟩,
    (f.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  exact ⟨V,hv,hcov,r,⟨⟨f,fun _ => rfl,fun x => Subtype.ext (h1 (j x))⟩⟩⟩
lemma stop {D B : Set W} (hD : IsClosed D) (hB : IsOpen B)
    (T : Set Z) (ht : IsCompact T) (H : C(I × Z,W))
    (safe : ∀ t : I, t < 1 → ∀ z ∈ T, H (t,z) ∈ B)
    (land : ∀ z ∈ T, H (1,z) ∉ D) :
    ∃ (d : I) (O : Set Z), IsOpen O ∧ T ⊆ O ∧ (∀ z ∈ O, H (d,z) ∉ D) ∧
      ∀ t : I, ∀ z ∈ O, H (σ t * d,z) ∈ B := by
  have sub : ({1} : Set I) ×ˢ T ⊆ H ⁻¹' Dᶜ := by
    rintro ⟨u,z⟩ ⟨hu,hz⟩
    exact (show u = 1 from hu).symm ▸ (show H (1,z) ∈ Dᶜ from land z hz)
  obtain ⟨J,U,hJ,hU,h1,hT,hJU⟩ :=
    generalized_tube_lemma isCompact_singleton ht (hD.isOpen_compl.preimage H.continuous) sub
  have ex : ∃ d ∈ J, d < (1 : I) := by
    by_contra! hn
    have eq : J = {1} := Subset.antisymm
      (fun d hd => le_antisymm (unitInterval.le_one d) (hn d hd)) h1
    have hc : IsClopen J := ⟨eq.symm ▸ isClosed_singleton,hJ⟩
    have h0 : (0 : I) ∈ J := (hc.eq_univ ⟨_,h1 rfl⟩).symm ▸ mem_univ _
    exact zero_ne_one (le_antisymm zero_le_one (hn 0 h0))
  obtain ⟨d,hd,hd1⟩ := ex
  let G : C(I × Z,W) := ⟨fun p => H (σ p.1 * d,p.2),by fun_prop⟩
  have sub' : (univ : Set I) ×ˢ T ⊆ G ⁻¹' B := by
    rintro ⟨u,z⟩ ⟨-,hz⟩
    have h : σ u * d ≤ d :=
      show ((σ u).val * d.val) ≤ d.val from mul_le_of_le_one_left d.prop.1 (σ u).prop.2
    exact safe _ (lt_of_le_of_lt h hd1) z hz
  obtain ⟨_,V,-,hV,hu,ht',hUV⟩ :=
    generalized_tube_lemma isCompact_univ ht (hB.preimage G.continuous) sub'
  exact ⟨d,U ∩ V,hU.inter hV,subset_inter hT ht',fun _ h => hJU ⟨hd,h.1⟩,
    fun t z h => hUV (show (t,z) ∈ _ ×ˢ V from ⟨hu (mem_univ t),h.2⟩)⟩
end DetectBoundary
namespace Chiral.SmoothData
open Set SphereBand DetectBoundary BandCharts
lemma move_from_flow (R : SmoothData) (A : Set Space) (ha : IsOpen A)
    (ha' : ∀ x ∈ includeSet R.K, x ≠ R.midArc true → x ∈ A)
    (H : C(I × ↥A,Space)) (h0 : ∀ x, H (0,x) = x.val)
    (reg : ∀ t x, H (t,x) ∈ includeSet R.K ↔ x.val ∈ includeSet R.K)
    (h : ∀ x : ↥A, x.val ∈ includeSet R.K → x.val ≠ R.midArc false → x.val ≠ R.midArc true →
      (∀ t : I, t < 1 → H (t,x) ≠ R.midArc false ∧ H (t,x) ≠ R.midArc true) ∧
      H (1,x) = R.midArc false) :
    Moves R.regular ((Subtype.val : R.exterior → Space) ⁻¹' R.ball) := by
  let D := R.exterior ∩ includeSet R.K
  have neq {x} (hx : x ∈ R.exterior) (b : Bool) : x ≠ R.midArc b :=
    fun e => R.mid_out b (e ▸ hx)
  have sub : D ⊆ A := fun x hx => ha' x hx.2 (neq hx.1 _)
  let T := (Subtype.val : A → Space) ⁻¹' D
  have hk : IsCompact D :=
    ((knot_cpt R.smooth).image OnePoint.continuous_coe).inter_left R.closedExterior
  have ht : IsCompact T := (IsEmbedding.subtypeVal.isCompact_preimage_iff
    (show D ⊆ range (Subtype.val : A → Space) from fun _ hx => ⟨⟨_,sub hx⟩,rfl⟩)).mpr hk
  have safe (t : I) (hlt : t < 1) (z : ↥A) (hz : z ∈ T) : H (t,z) ∈ R.caps := by
    obtain ⟨hp,hq⟩ := (h z hz.2 (neq hz.1 _) (neq hz.1 _)).1 t hlt
    exact R.caps_knot _ ((reg t z).mpr hz.2) hp hq
  have land (z : ↥A) (hz : z ∈ T) : H (1,z) ∉ R.exterior := by
    rw [(h z hz.2 (neq hz.1 _) (neq hz.1 _)).2]
    exact R.mid_out _
  obtain ⟨d,O,ho,hT,hl,hs⟩ := stop R.closedExterior R.caps_open T ht H safe land
  let V : Set ↥R.exterior := Subtype.val ⁻¹' ((Subtype.val : A → Space) '' O)
  have hv : IsOpen V := (ha.isOpenMap_subtypeVal O ho).preimage continuous_subtypeVal
  have cover (w : R.exterior) : w ∈ R.regular ∨ w ∈ V := by
    by_cases hw : w.val ∈ includeSet R.K
    · exact Or.inr ⟨⟨w.val,sub ⟨w.prop,hw⟩⟩,hT ⟨w.prop,hw⟩,rfl⟩
    · exact Or.inl hw
  let a : C(↥V,↥A) := ⟨fun x => ⟨x.val.val,(image_subset_range _ _ x.prop).elim
    fun y hy => hy ▸ y.prop⟩,by fun_prop⟩
  have ao (x) : a x ∈ O := Subtype.val_injective.mem_set_image.mp x.prop
  let f : C(I × ↥V, ↥R.caps) := ⟨fun p =>
    ⟨H (σ p.1 * d,a p.2),hs _ _ (ao _)⟩,by fun_prop⟩
  let g : C(I × ↥V, ↥R.exterior) :=
    ⟨fun p => ⟨R.pushCap (f p),R.push_exterior _⟩,(R.push_cont.comp f.continuous).subtype_mk _⟩
  refine ⟨V,hv,cover,g,?_,?_,?_⟩
  · intro x
    apply R.push_rim (f (0,x))
    change H (σ (0 : I) * d,a x) ∉ R.exterior
    rw [unitInterval.symm_zero,one_mul]
    exact hl _ (ao _)
  · intro x
    have he : (f (1,x)).val = x.val.val := by
      change H (σ (1 : I) * d,a x) = (a x).val
      rw [unitInterval.symm_one,zero_mul,h0]
    exact Subtype.ext ((R.push_fixed (f (1,x)) (he.symm ▸ x.val.prop)).trans he)
  · intro t x hx
    exact fun hn => hx ((reg _ _).mp ((R.push_knot (f (t,x))).mp hn))
end Chiral.SmoothData
namespace Chiral.Orbit
section
open SphereBand LensTower LensBranch Set
def turn (t : ℝ) (x : S3) : S3 :=
  ⟨!₂[phase t ^ 9 * x.val 0, phase t ^ 2 * x.val 1], by
    apply circle_mem
    simp only [norm_mul,norm_pow,norm_phase,one_pow,one_mul]
    rw [← TorusChart.normV,mem_sphere_zero_iff_norm.mp x.property,one_pow]⟩
lemma turn_cont : Continuous (fun v : ℝ × S3 => turn v.1 v.2) := by
  apply subtype_mk
  change Continuous (fun v : ℝ × S3 =>
    (!₂[phase v.1 ^ 9 * v.2.val 0, phase v.1 ^ 2 * v.2.val 1] : V))
  unfold phase
  fun_prop
lemma phase_add (t u : ℝ) : phase (t+u) = phase t * phase u := by
  rw [phase,ofReal_add,add_mul,Complex.exp_add]
  rfl
lemma phase_ne (t : ℝ) : phase t ≠ 0 := Complex.exp_ne_zero _
lemma turn_zero (x : S3) : turn 0 x = x := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [turn,phase]
lemma turn_cancel (t : ℝ) (x : S3) : turn (-t) (turn t x) = x := by
  have h : phase (-t) = (phase t)⁻¹ := by simp [phase,Complex.exp_neg]
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [turn,h,phase_ne t]
def amp : ℂ := ↑(sqrt (1/2 : ℝ))
lemma amp_ne : amp ≠ 0 := by unfold amp; exact ofReal_ne_zero.mpr (by positivity)
lemma coord0 (t : ℝ) : (standard t).val 0 = amp * phase t^9 := by
  rw [standard_zero,phase_pow]
  norm_num [amp]
lemma coord1 (t : ℝ) : (standard t).val 1 = amp * phase t^2 := by
  rw [standard_one,phase_pow]
  norm_num [amp]
lemma turn_standard (t u : ℝ) : turn t (standard u) = standard (t+u) := by
  apply Subtype.ext
  ext i
  fin_cases i
  · change phase t ^ 9 * (standard u).val 0 = (standard (t+u)).val 0
    rw [coord0,coord0,phase_add]
    ring
  · change phase t ^ 2 * (standard u).val 1 = (standard (t+u)).val 1
    rw [coord1,coord1,phase_add]
    ring
lemma turn_range (t : ℝ) (x : S3) :
    turn t x ∈ range standard ↔ x ∈ range standard := by
  constructor
  · rintro ⟨u,h⟩
    exact ⟨-t+u,by rw [← turn_standard,h,turn_cancel]⟩
  · rintro ⟨u,rfl⟩
    exact ⟨t+u,(turn_standard t u).symm⟩
def key (x : S3) : ℂ := (x.val 0) * (conj (x.val 1))^4 / amp^5
lemma key_cont : Continuous key := by unfold key; fun_prop
lemma key_standard (t : ℝ) : key (standard t) = phase t := by
  have hc : conj (phase t) = (phase t)⁻¹ := by
    simp [phase,← Complex.exp_conj,Complex.exp_neg]
  have ha : conj amp = amp := by simp [amp]
  have h := amp_ne
  have hn := phase_ne t
  rw [key,coord0,coord1,map_mul,map_pow,hc,ha]
  field_simp
lemma separates : InjOn key (range standard) := by
  rintro _ ⟨t,rfl⟩ _ ⟨u,rfl⟩ he
  rw [key_standard,key_standard] at he
  apply Subtype.ext
  ext i
  fin_cases i
  · exact (coord0 t).trans (by rw [he]; exact (coord0 u).symm)
  · exact (coord1 t).trans (by rw [he]; exact (coord1 u).symm)
lemma key_norm (x : S3) (hx : x ∈ range standard) : ‖key x‖ = 1 := by
  obtain ⟨t,rfl⟩ := hx
  rw [key_standard,norm_phase]
lemma key_turn (t : ℝ) (x : S3) (hx : x ∈ range standard) :
    key (turn t x) = phase t * key x := by
  obtain ⟨u,rfl⟩ := hx
  rw [turn_standard,key_standard,key_standard,phase_add]
end
section
open LensTower LensBranch Set Real
def shifted (q x : S3) := -(key x / key q)
def angle (q x : S3) := Complex.arg (shifted q x)
def domain (q : S3) := shifted q ⁻¹' Complex.slitPlane
lemma shifted_cont (q : S3) : Continuous (shifted q) := key_cont.div_const _ |>.neg
lemma domain_open (q : S3) : IsOpen (domain q) :=
  Complex.isOpen_slitPlane.preimage (shifted_cont q)
lemma angle_cont (q : S3) : ContinuousOn (angle q) (domain q) := by
  intro x hx
  exact ((Complex.continuousAt_arg hx).comp (shifted_cont q).continuousAt).continuousWithinAt
lemma shifted_self {q : S3} (hq : q ∈ range standard) : shifted q q = -1 := by
  have hn : key q ≠ 0 := norm_ne_zero_iff.mp ((key_norm q hq).trans_ne one_ne_zero)
  rw [shifted,div_self hn]
lemma shifted_norm {q x : S3} (hq : q ∈ range standard) (hx : x ∈ range standard) :
    ‖shifted q x‖ = 1 := by
  rw [shifted,norm_neg,norm_div,key_norm q hq,key_norm x hx,div_one]
lemma angle_inj {q : S3} (hq : q ∈ range standard) :
    InjOn (angle q) (range standard) := by
  intro x hx y hy h
  have hh := Complex.ext_norm_arg ((shifted_norm hq hx).trans (shifted_norm hq hy).symm) h
  have hn : key q ≠ 0 := norm_ne_zero_iff.mp ((key_norm q hq).trans_ne one_ne_zero)
  exact separates hx hy ((div_left_inj₀ hn).mp (neg_injective hh))
lemma at_cut {q : S3} (hq : q ∈ range standard) : angle q q = π := by
  rw [angle,shifted_self hq,Complex.arg_neg_one]
lemma in_domain {q x : S3} (hq : q ∈ range standard) (hx : x ∈ range standard)
    (h : x ≠ q) : x ∈ domain q := by
  apply Complex.mem_slitPlane_iff_arg.mpr
  refine ⟨?_, norm_ne_zero_iff.mp ((shifted_norm hq hx).trans_ne one_ne_zero)⟩
  intro hh
  exact h (angle_inj hq hx hq (hh.trans (at_cut hq).symm))
lemma angle_lt {q x : S3} (hx : x ∈ domain q) : angle q x < π :=
  lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.slitPlane_arg_ne_pi hx)
def delta (p q : S3) (t : I) (x : S3) := t.val * (angle q p - angle q x)
def move (p q : S3) (t : I) (x : S3) := turn (delta p q t x) x
lemma angle_move {p q x : S3} (hp : p ∈ domain q) (hq : q ∈ range standard)
    (hx : x ∈ range standard) (hd : x ∈ domain q) (t : I) :
    angle q (move p q t x) = delta p q t x + angle q x := by
  have hk : phase (angle q x) = shifted q x := by
    simpa [phase,angle,shifted_norm hq hx] using Complex.norm_mul_exp_arg_mul_I (shifted q x)
  have hh : shifted q (move p q t x) = phase (delta p q t x + angle q x) := by
    rw [phase_add,hk,move,shifted,shifted,key_turn _ x hx]
    ring
  change Complex.arg (shifted q (move p q t x)) = _
  rw [hh]
  have hp' : -π < angle q p := Complex.neg_pi_lt_arg _
  have hx' : -π < angle q x := Complex.neg_pi_lt_arg _
  have u : 0 ≤ 1-t.val := sub_nonneg.mpr t.property.2
  have l : 0 ≤ t.val := t.property.1
  have h₁ : -π < delta p q t x + angle q x := by
    unfold delta
    rcases l.eq_or_lt with h|h
    · rw [← h,zero_mul,zero_add]
      exact hx'
    nlinarith [mul_lt_mul_of_pos_left hp' h,mul_le_mul_of_nonneg_left hx'.le u]
  have h₂ : delta p q t x + angle q x ≤ π := by
    unfold delta
    nlinarith [mul_le_mul_of_nonneg_left (angle_lt hp).le l,
      mul_le_mul_of_nonneg_left (angle_lt hd).le u]
  simpa only [Circle.coe_exp,phase] using Circle.arg_exp h₁ h₂
lemma reach {p q x : S3} (hp : p ∈ range standard) (hq : q ∈ range standard)
    (hn : p ≠ q) (hx : x ∈ range standard) (hd : x ∈ domain q) :
    move p q 1 x = p := by
  apply angle_inj hq ((turn_range _ _).mpr hx) hp
  change angle q (move p q 1 x) = angle q p
  rw [angle_move (in_domain hq hp hn) hq hx hd]
  simp [delta]
lemma avoid {p q x : S3} (hp : p ∈ range standard) (hq : q ∈ range standard)
    (hn : p ≠ q) (hx : x ∈ range standard) (hd : x ∈ domain q) (hx' : x ≠ p)
    {t : I} (ht : t < 1) : move p q t x ≠ p ∧ move p q t x ≠ q := by
  have hd' := in_domain hq hp hn
  have hh := angle_move hd' hq hx hd t
  have h : t.val < 1 := ht
  unfold delta at hh
  constructor
  · intro hmp
    rw [hmp] at hh
    apply hx' (angle_inj hq hx hp ?_)
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (1-t.val) * (angle q x-angle q p) = 0 by
      linarith)).resolve_left (sub_pos.mpr h).ne'
  · intro hmq
    rw [hmq,at_cut hq] at hh
    nlinarith [mul_lt_mul_of_pos_left (angle_lt hd) (sub_pos.mpr h),
      mul_le_mul_of_nonneg_left (angle_lt hd').le t.property.1]
end
end Chiral.Orbit
namespace Chiral.SmoothData
section
open SphereBand LensTower LensBranch TorusChart Set Orbit
def regionOf (e : Space ≃ₜ S3) (q : Space) : Set Space := e ⁻¹' domain (e q)
def pointFlow (e : Space ≃ₜ S3) (p q : Space) (w : I × ↥(regionOf e q)) :=
  e.symm (move (e p) (e q) w.1 (e w.2.val))
lemma ang_cont (e : Space ≃ₜ S3) (q : Space) :
    Continuous (fun x : ↥(regionOf e q) => angle (e q) (e x.val)) :=
  (angle_cont (e q)).comp_continuous (e.continuous.comp continuous_subtypeVal)
    (fun x => x.property)
lemma delta_cont (e : Space ≃ₜ S3) (p q : Space) :
    Continuous (fun w : I × ↥(regionOf e q) => delta (e p) (e q) w.1 (e w.2.val)) := by
  unfold delta
  have ht : Continuous (fun w : I × ↥(regionOf e q) => w.1.val) := by fun_prop
  have ha : Continuous (fun w : I × ↥(regionOf e q) => angle (e q) (e w.2.val)) :=
    (ang_cont e q).comp continuous_snd
  exact ht.mul (continuous_const.sub ha)
def runFlow (e : Space ≃ₜ S3) (p q : Space) : C(I × ↥(regionOf e q),Space) := by
  refine ⟨pointFlow e p q,?_⟩
  have hu : Continuous (fun w : I × ↥(regionOf e q) => e w.2.val) := by fun_prop
  have hd := (delta_cont e p q).prodMk hu
  have ht := turn_cont.comp hd
  have hh := e.symm.continuous.comp ht
  exact hh
lemma action (e : Space ≃ₜ S3) (p q : Space) (t : I) (x : ↥(regionOf e q)) :
    e (runFlow e p q (t,x)) = move (e p) (e q) t (e x.val) := by
  change e (e.symm (move (e p) (e q) t (e x.val))) = _
  rw [e.apply_symm_apply]
open DetectBoundary (Moves)
lemma exterior_motion (R : SmoothData) :
    Moves R.regular ((Subtype.val : R.exterior → Space) ⁻¹' R.ball) := by
  obtain ⟨e,he,-⟩ := R.before.2.2.2.2.2
  have he (x : Space) : e x ∈ range standard ↔ x ∈ includeSet R.K := by
    rw [← he,e.injective.mem_set_image]
  let p := R.midArc false
  let q := R.midArc true
  have hp' := (he p).mpr (R.mid_in false)
  have hq' := (he q).mpr (R.mid_in true)
  have hn : e p ≠ e q := e.injective.ne R.mid_ne
  refine R.move_from_flow (regionOf e q) ((domain_open (e q)).preimage e.continuous)
    ?_ (runFlow e p q) ?_ ?_ ?_
  · intro x hx hx'
    exact in_domain hq' ((he x).mpr hx) (e.injective.ne hx')
  · intro x
    apply e.injective
    rw [action,move]
    simp [delta,turn_zero]
  · intro t x
    rw [← he,← he x.val,action,move,turn_range]
  · intro x hx hx' _
    have hxK := (he x.val).mpr hx
    have hA : e x.val ∈ domain (e q) := x.property
    constructor
    · intro t ht
      obtain ⟨hp'',hq''⟩ := Orbit.avoid hp' hq' hn hxK hA (e.injective.ne hx') ht
      rw [← action e p q t x] at hp'' hq''
      exact ⟨fun h => hp'' (congrArg e h),fun h => hq'' (congrArg e h)⟩
    · apply e.injective
      rw [action,reach hp' hq' hn hxK hA]
end
section
open SphereBand Set MatchBoundary DetectBoundary
lemma detect_auto (R : SmoothData)
    (paths : PathConnectedSpace ↥(cut R.left R.exterior ⁻¹' R.regular))
    (localPaths : LocallyPathConnectedSpace ↥(cut R.left R.exterior ⁻¹' R.regular))
    {j : C(S1 × S1, ↥(R.left ⁻¹' R.exterior))}
    (F : Dual.Filling Dual.standard j) (hF : ∀ x, F.i x = x.val)
    (m : C(S1 × S1, ↥R.exterior)) (h : (cut R.left R.exterior).comp j = m)
    (hz : PreconnectedSpace ↥(m ⁻¹' R.regular)) (o : ↥(m ⁻¹' R.regular)) :
    Detects (cut m R.regular) o := by
  let := R.exterior_contractible
  let := R.exterior_locally
  let := R.openRegular.locallyPathConnectedSpace
  have charts := charts_of_retract R.openRegular (puncture R.center) R.radial R.sec R.retract
  have hf := restrDouble R.left _ R.before _ _ R.regularLeft paths localPaths
  obtain ⟨V,hv,cover,r,H⟩ := R.exterior_motion.homotopy m (R.rim_marked F hF m h)
  exact of_filling _ _ F hF R.before.2.1 _ R.openRegular hf m h hz o charts V hv cover r H
end
end Chiral.SmoothData
namespace DetectBoundary
open Chiral SphereBand Set MatchBoundary CapHomology
open LensTower (L9)
open scoped LensTower
lemma paths_auto (R : SmoothData) (p : C(L9,Space)) (A : Set Space)
    (hp : IsDouble A p) (reg : ∀ b : R.exterior, b ∈ R.regular ↔ b.val ∉ A)
    {j : C(S1 × S1, ↥(p ⁻¹' R.exterior))}
    (F : Dual.Filling Dual.standard j) (hF : ∀ x, F.i x = x.val)
    (i : C(S1 × S1, ↥(p ⁻¹' R.exterior))) (hi : range i = range j)
    (m : C(S1 × S1, ↥R.exterior)) (h : (cut p R.exterior).comp i = m)
    (hz : PreconnectedSpace ↥(m ⁻¹' R.regular)) (o : ↥(m ⁻¹' R.regular)) :
    PathConnectedSpace ↥(cut p R.exterior ⁻¹' R.regular) ∧
    LocallyPathConnectedSpace ↥(cut p R.exterior ⁻¹' R.regular) :=
  paths_of_htpy R p A hp reg F hF i hi m h hz o (R.exterior_motion.homotopy m)
end DetectBoundary
namespace Chiral.SmoothData
open SphereBand LensTower MatchBoundary Set
open DetectBoundary
namespace Slices
variable {R : SmoothData} (S : Slices R)
lemma identified : ∃ E : ↥(R.left ⁻¹' R.exterior) ≃ₜ ↥(R.right ⁻¹' R.exterior),
    (∀ x, R.right (E x).val = R.left x.val) ∧ (∀ z, E (S.F.j z) = S.k z) := by
  have := S.paths
  have hz : PreconnectedSpace ↥(S.m ⁻¹' R.regular) := inferInstance
  let o := arbitrary ↥(S.m ⁻¹' R.regular)
  have hX := paths_auto R R.left _ R.before R.regularLeft
    S.F.filling (fun _ ↦ rfl) S.F.j rfl S.m rfl hz o
  have hY := paths_auto R R.right _ R.after R.regularRight
    S.G.filling (fun _ ↦ rfl) S.k (swap_range S.k) S.m S.common hz o
  have hd := R.detect_auto hX.1 hX.2 S.F.filling (fun _ ↦ rfl) S.m rfl hz o
  have : CompactSpace ↥(R.left ⁻¹' R.exterior) := isCompact_iff_compactSpace.mp
    (R.closedExterior.preimage R.left.continuous).isCompact
  have : CompactSpace ↥(R.right ⁻¹' R.exterior) := isCompact_iff_compactSpace.mp
    (R.closedExterior.preimage R.right.continuous).isCompact
  have hf := restrDouble R.left _ R.before _ _ R.regularLeft hX.1 hX.2
  have hg := restrDouble R.right _ R.after _ _ R.regularRight hY.1 hY.2
  have hk : Injective S.k := by
    intro a b e
    have eq : Dual.swap S.k a.swap = Dual.swap S.k b.swap := e
    have he := Dual.torus_inj S.G.filling eq
    exact Prod.swap_injective he
  obtain ⟨E,he,hj⟩ := branched _ _ _ R.openRegular hf hg S.F.j S.k (Dual.torus_inj S.F.filling) hk
    _ (show (cut R.left R.exterior).comp S.F.j = S.m from rfl) S.common hz o hd
  exact ⟨E,fun x ↦ congrArg Subtype.val (he x),hj⟩
def dual : Dual.Pair := by
  have : CompactSpace ↥(R.left ⁻¹' R.exterior) :=
    isCompact_iff_compactSpace.mp (R.closedExterior.preimage R.left.continuous).isCompact
  exact ⟨_,S.F.j,S.F.filling,Dual.pullSecond (k := S.k) S.G.filling S.identified.choose
    S.identified.choose_spec.2⟩
lemma dual_agrees : Agrees R S.dual := by
  intro x
  exact (S.identified.choose_spec.1 x).symm
end Slices
def surgery (R : SmoothData) : Dual.Pair := R.tangles.dual
end Chiral.SmoothData
namespace Chiral
open CapHomology.RealHandle LensTower LensTower.Cyclic Exterior
def Vanishing (M : Dual.Pair) : Prop :=
  ∃ r : Path point point, Path.Homotopic.Quotient.mk r = Dual.angularTurn.toPath ∧
    ∀ a b : Weight M.X, a.cup b (Dual.torus M.j r) = 0
lemma from_product (M : Dual.Pair) (h : Vanishing M) : M.trace.HasCharacter := by
  obtain ⟨r,hr,hs⟩ := h
  let s := Dual.torus M.j r
  let u : Longitude (M.trace.A false) (horiz s 0) :=
    M.F.longitude _ rfl r hr _ (by
      intro t
      change M.j (r 0,r t) = _
      rw [r.source])
  let v : Longitude (M.trace.A true) (vert s 0) :=
    M.G.longitude _ rfl r hr _ (by
      intro t
      change M.j (r t,r 0) = M.j (r t,point)
      rw [r.source])
  obtain ⟨α,hα⟩ := connectedLensCharacter ((M.trace.A false).attachingCircle u.d u.t)
  obtain ⟨β,hβ⟩ := connectedLensCharacter ((M.trace.A true).attachingCircle v.d v.t)
  have hz : (weight α u.f).w (vert s 0) = 0 :=
    EdgeWeight.trivial α u.f _ (M.F.diskLoop _ rfl r)
  have hv : vert s 1 = vert s 0 := by
    ext1 t
    change M.j (r t,r 1) = M.j (r t,r 0)
    rw [r.source,r.target]
  have he : (weight α u.f).cup (weight β v.f) s = 0 := hs _ _
  rw [Weight.cup,hz,zero_mul,sub_zero,hv] at he
  exact (mul_eq_zero.mp he).elim (Exterior.extend u α hα) (Exterior.extend v β hβ)
end Chiral
namespace Exterior.Singular
open Simplicial
abbrev S (X : Type) [TopologicalSpace X] := TopCat.toSSet.obj (TopCat.of X)
abbrev Tri := Convexity.StdSimplex ℝ (Fin 3)

variable {X : Type} [TopologicalSpace X]

def edge (b : (S X) _⦋1⦌) : Edge X :=
  (TopCat.toSSetObjEquiv (TopCat.of X) _ b).comp
    ⟨Convexity.StdSimplex.homeomorphI.symm,Convexity.StdSimplex.homeomorphI.symm.continuous⟩

def realize (b : (S X) _⦋2⦌) : C(Tri,X) :=
  TopCat.toSSetObjEquiv (TopCat.of X) _ b

def face (i : Fin 3) (t : I) : Tri :=
  Convexity.StdSimplex.map i.succAbove (Convexity.StdSimplex.homeomorphI.symm t)

lemma edge_apply (b : (S X) _⦋2⦌) (i : Fin 3) (t : I) :
    edge ((S X).δ i b) t = realize b (face i t) := by rfl

lemma face_apply (i j : Fin 3) (t : I) :
    (face i t).weights j = (if i.succAbove 0 = j then 1 - t.val else 0) +
      (if i.succAbove 1 = j then t.val else 0) := by
  rw [face,Convexity.StdSimplex.weights_map,Finsupp.mapDomain_fintype,Fin.sum_univ_two,
    add_apply,Finsupp.single_apply,Finsupp.single_apply]
  congr 2 <;> simp [eq_comm,Convexity.StdSimplex.homeomorphI,Convexity.StdSimplex.equivIcc,Convexity.StdSimplex.duple]

def u (z : Tri) : I := ⟨1 - z.weights 0,sub_nonneg.mpr (Convexity.StdSimplex.weights_apply_le_one z _),
  sub_le_self _ (Convexity.StdSimplex.weights_nonneg (w := z) _)⟩
def v (z : Tri) : I := ⟨z.weights 2,Convexity.StdSimplex.weights_nonneg (w := z) _,Convexity.StdSimplex.weights_apply_le_one z _⟩

lemma cont_u : Continuous u :=
  (continuous_const.sub (Convexity.StdSimplex.continuous_weights_apply ℝ _)).subtype_mk _
lemma cont_v : Continuous v :=
  (Convexity.StdSimplex.continuous_weights_apply ℝ _).subtype_mk _

def lower (s : Sq X) : (S X) _⦋2⦌ :=
  (TopCat.toSSetObjEquiv (TopCat.of X) _).symm
    (s.comp ⟨fun z => (u z,v z),cont_u.prodMk cont_v⟩)
def upper (s : Sq X) : (S X) _⦋2⦌ :=
  (TopCat.toSSetObjEquiv (TopCat.of X) _).symm
    (s.comp ⟨fun z => (v z,u z),cont_v.prodMk cont_u⟩)
def diag (s : Sq X) : Edge X := ⟨fun t => s (t,t),by fun_prop⟩
lemma edges (s : Sq X) :
    edge ((S X).δ 0 (lower s)) = vert s 1 ∧ edge ((S X).δ 1 (lower s)) = diag s ∧
    edge ((S X).δ 2 (lower s)) = horiz s 0 ∧ edge ((S X).δ 0 (upper s)) = horiz s 1 ∧
    edge ((S X).δ 1 (upper s)) = diag s ∧ edge ((S X).δ 2 (upper s)) = vert s 0 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals
    ext t
    rw [edge_apply]
    apply congrArg s
    apply Prod.ext <;> apply Subtype.ext <;> simp [u,v,Homeomorph.ulift,face_apply,Fin.succAbove]
def collapse (p : I × I) : Tri := by
  refine (Convexity.StdSimplex.toOld (Fin 3)).symm ?_
  refine ⟨![(1-p.1.val)*(1-p.2.val),p.1.val*(1-p.2.val),p.2.val],?_,?_⟩
  · intro i
    fin_cases i
    · exact mul_nonneg (sub_nonneg.mpr p.1.property.2) (sub_nonneg.mpr p.2.property.2)
    · exact mul_nonneg p.1.property.1 (sub_nonneg.mpr p.2.property.2)
    · exact p.2.property.1
  · simp [Fin.sum_univ_succ]
    ring
lemma cont_collapse : Continuous collapse := by
  unfold collapse
  apply Continuous.comp (Convexity.StdSimplex.toOld (Fin 3)).symm.continuous
  fun_prop
lemma triangle (a : Weight X) (b : (S X) _⦋2⦌) :
    a.w (edge ((S X).δ 1 b)) =
      a.w (edge ((S X).δ 2 b)) + a.w (edge ((S X).δ 0 b)) := by
  let s : Sq X := (realize b).comp ⟨collapse,cont_collapse⟩
  have edges : horiz s 0 = edge ((S X).δ 2 b) ∧ vert s 1 = edge ((S X).δ 0 b) ∧
      vert s 0 = edge ((S X).δ 1 b) := by
    refine ⟨?_,?_,?_⟩
    all_goals
      ext t
      rw [edge_apply]
      apply congrArg (realize b)
      apply (Convexity.StdSimplex.toOld (Fin 3)).injective; apply Subtype.ext
      funext j
      change (collapse _).weights j = (face _ _).weights j
      rw [face_apply]
      fin_cases j <;> simp [collapse,Convexity.StdSimplex.toOld,Fin.succAbove]
  obtain ⟨bottom,right,left⟩ := edges
  have top : horiz s 1 = .const I (realize b (collapse (0,1))) := by
    ext t
    change realize b (collapse (t,1)) = realize b (collapse (0,1))
    apply congrArg (realize b)
    apply (Convexity.StdSimplex.toOld (Fin 3)).injective; apply Subtype.ext
    rw [collapse,collapse,Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply]; simp
  have h := a.closed s
  rw [bottom,right,left,top,a.zero,add_zero] at h
  exact h.symm
end Exterior.Singular
end
namespace SingularTest
open AlgebraicTopology Simplicial
variable (X : SSet.{0}) (a b : X _⦋1⦌ → ZMod 3)
def product (f : X _⦋2⦌) : ZMod 3 := a (X.δ 2 f) * b (X.δ 0 f)
lemma tetrahedron
    (ha : ∀ s : X _⦋2⦌, a (X.δ 1 s) = a (X.δ 2 s) + a (X.δ 0 s))
    (hb : ∀ s : X _⦋2⦌, b (X.δ 1 s) = b (X.δ 2 s) + b (X.δ 0 s))
    (z : X _⦋3⦌) :
    product X a b (X.δ 0 z) - product X a b (X.δ 1 z) +
      product X a b (X.δ 2 z) - product X a b (X.δ 3 z) = 0 := by
  have e₀ : X.δ 0 (X.δ 1 z) = X.δ 0 (X.δ 0 z) :=
    X.δ_comp_δ_apply (i := 0) (j := 0) (by decide) z
  have e₁ : X.δ 2 (X.δ 1 z) = X.δ 1 (X.δ 3 z) :=
    (X.δ_comp_δ_apply (i := 1) (j := 2) (by decide) z).symm
  have e₂ : X.δ 2 (X.δ 2 z) = X.δ 2 (X.δ 3 z) :=
    (X.δ_comp_δ_apply (i := 2) (j := 2) (by decide) z).symm
  have e₃ : X.δ 0 (X.δ 2 z) = X.δ 1 (X.δ 0 z) :=
    X.δ_comp_δ_apply (i := 0) (j := 1) (by decide) z
  have e₄ : X.δ 0 (X.δ 3 z) = X.δ 2 (X.δ 0 z) :=
    X.δ_comp_δ_apply (i := 0) (j := 2) (by decide) z
  unfold product
  rw [e₀,e₁,e₂,e₃,ha,hb,e₄]
  ring
end SingularTest
noncomputable section
namespace SingularTest
open AlgebraicTopology Simplicial
abbrev F := ModuleCat.of (ZMod 3) (ZMod 3)
variable (X : SSet.{0})
def tri (a : X _⦋2⦌) : (X.chainComplex F).X 2 :=
  (X.ιChainComplex (R := F) a).hom (1 : ZMod 3)
def pairing (f : (X _⦋2⦌) → ZMod 3) : (X.chainComplex F).X 2 ⟶ F :=
  Sigma.desc (fun a : X _⦋2⦌ => f a • 𝟙 F)
lemma generator (f : (X _⦋2⦌) → ZMod 3) (a : X _⦋2⦌) :
    X.ιChainComplex a ≫ pairing X f = f a • 𝟙 F :=
  Sigma.ι_comp_desc (f := fun _ : X _⦋2⦌ => F) _ a
lemma pairing_tri (f : (X _⦋2⦌) → ZMod 3) (a : X _⦋2⦌) :
    (pairing X f).hom (tri X a) = f a := by
  have h := congrArg (fun u : F ⟶ F => u.hom (1 : ZMod 3)) (generator X f a)
  change (pairing X f).hom (tri X a) = f a * 1 at h
  exact h.trans (mul_one _)
lemma kills (f : (X _⦋2⦌) → ZMod 3) (hf : ∀ τ : X _⦋3⦌,
    f (X.δ 0 τ) - f (X.δ 1 τ) + f (X.δ 2 τ) - f (X.δ 3 τ) = 0) :
    (X.chainComplex F).d 3 2 ≫ pairing X f = 0 := by
  apply SSet.chainComplex_hom_ext (X := X) (R := F)
  intro τ
  erw [← assoc,SSet.ιChainComplex_d,sum_comp,comp_zero]
  simp only [Preadditive.zsmul_comp,generator]
  norm_num [Fin.sum_univ_succ]
  have h := congrArg (fun a : ZMod 3 => a • 𝟙 F) (hf τ)
  simp only [neg_smul,add_smul,zero_smul,sub_eq_add_neg,add_assoc] at h
  exact h
lemma evaluate (f : (X _⦋2⦌) → ZMod 3) (hf : ∀ τ : X _⦋3⦌,
    f (X.δ 0 τ) - f (X.δ 1 τ) + f (X.δ 2 τ) - f (X.δ 3 τ) = 0)
    (a b : X _⦋2⦌) (h : tri X a - tri X b ∈ LinearMap.range ((X.chainComplex F).d 3 2).hom) :
    f a = f b := by
  obtain ⟨c,hc⟩ := h
  have h0 := congrArg (fun u : (X.chainComplex F).X 3 ⟶ F => u.hom c) (kills X f hf)
  change (pairing X f).hom (((X.chainComplex F).d 3 2).hom c) = 0 at h0
  rw [hc,map_sub,pairing_tri,pairing_tri] at h0
  exact sub_eq_zero.mp h0
end SingularTest
namespace Chiral
open Exterior Exterior.Singular SingularTest CapHomology.RealHandle
open AlgebraicTopology Simplicial LensTower.Cyclic
def Filled {X : Type} [TopologicalSpace X] (s : Sq X) : Prop :=
  tri (S X) (lower s) - tri (S X) (upper s) ∈ LinearMap.range (((S X).chainComplex F).d 3 2).hom
lemma stokes {X : Type} [TopologicalSpace X] (s : Sq X) (h : Filled s)
    (a b : Weight X) : a.cup b s = 0 := by
  have he := evaluate (S X) _
    (tetrahedron (S X) (a.w ∘ edge) (b.w ∘ edge) (triangle a) (triangle b))
    (lower s) (upper s) h
  simp only [product,Function.comp_apply,edges] at he
  exact sub_eq_zero.mpr he
end Chiral
namespace Exterior.Singular
open AlgebraicTopology Simplicial SingularTest
variable {X : Type} [TopologicalSpace X]
lemma edge_inj : Injective (edge (X := X)) := by
  intro b c h
  apply (TopCat.toSSetObjEquiv (TopCat.of X) _).injective
  ext z
  obtain ⟨t,rfl⟩ := Convexity.StdSimplex.homeomorphI.symm.surjective z
  exact congr_fun h t
lemma torus_cycle (s : Sq X) (hh : horiz s 0 = horiz s 1) (hv : vert s 0 = vert s 1) :
    tri (S X) (lower s) - tri (S X) (upper s) ∈
      LinearMap.ker (((S X).chainComplex F).d 2 1).hom := by
  have h₀ : (S X).δ 0 (lower s) = (S X).δ 2 (upper s) :=
    edge_inj (by simp only [edges,hv])
  have h₁ : (S X).δ 1 (lower s) = (S X).δ 1 (upper s) :=
    edge_inj (by simp only [edges])
  have h₂ : (S X).δ 2 (lower s) = (S X).δ 0 (upper s) :=
    edge_inj (by simp only [edges,hh])
  have eq : (S X).ιChainComplex (lower s) ≫ ((S X).chainComplex F).d 2 1 =
      (S X).ιChainComplex (upper s) ≫ ((S X).chainComplex F).d 2 1 := by
    erw [SSet.ιChainComplex_d,SSet.ιChainComplex_d]
    norm_num [Fin.sum_univ_succ]
    rw [h₀,h₁,h₂]
    abel
  rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
  exact congrArg (fun u : F ⟶ ((S X).chainComplex F).X 1 => u.hom (1 : ZMod 3)) eq
open CapHomology.RealHandle (point)
variable (j : C(S1 × S1,X)) (r : Path point point)
lemma torus_horiz : horiz (Dual.torus j r) 0 = horiz (Dual.torus j r) 1 := by
  ext t
  change j (r 0,r t) = j (r 1,r t)
  rw [r.source,r.target]
lemma torus_vert : vert (Dual.torus j r) 0 = vert (Dual.torus j r) 1 := by
  ext t
  change j (r t,r 0) = j (r t,r 1)
  rw [r.source,r.target]
end Exterior.Singular
namespace ModHom
open AlgebraicTopology Simplicial
section
abbrev V := ModuleCat.{0} (ZMod 3)
abbrev Chain := ChainComplex V ℕ
abbrev Q := ModuleCat.of (ZMod 3) (ZMod 3)
abbrev singular : TopCat.{0} ⥤ Chain := (singularChainComplexFunctor V).obj Q
abbrev chains (X : TopCat.{0}) : Chain := singular.obj X
abbrev chainOf (X : Type) [TopologicalSpace X] := chains (TopCat.of X)
abbrev homologyOf (X : Type) [TopologicalSpace X] := (chainOf X).homology
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
export CapHomology.Coefficients (homol_comp contractibleHomol)
abbrev homologyIso (e : X ≃ₕ Y) :=
  CapHomology.Coefficients.homologyIso Q e
end
export CapHomology (glueSequence glueExact sumZero)
def push_two {L W E : TopCat.{0}} (i : L ⟶ W) (j : L ⟶ E) [Mono i]
    [ContractibleSpace W] [ContractibleSpace E] :
    (pushout (singular.map i) (singular.map j)).homology 2 ≅ (chains L).homology 1 :=
  (glueExact (singular.map i) (singular.map j)).δIso 2 1 rfl
    (sumZero 2 (contractibleHomol Q W 2 (by decide)) (contractibleHomol Q E 2 (by decide)))
    (sumZero 1 (contractibleHomol Q W 1 one_ne_zero) (contractibleHomol Q E 1 one_ne_zero))
namespace Cuts
export CapHomology.Cuts (puncture into)
end Cuts
end ModHom
namespace ModHom.OpenCover
open AlgebraicTopology Simplicial
variable {X : Type} [TopologicalSpace X] (U V : Set X)
export CapHomology.OpenCover (left right into)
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
lemma mono (hU : IsOpen U) (hV : IsOpen V) (cov : U ∪ V = Set.univ) :
    Mono (homologyMap (comparison U V) 2) := by
  have := iso U V hU hV cov 2
  infer_instance
end ModHom.OpenCover
namespace Heegaard
open LensTower DiskCaps Metric Set NormedSpace
def ninth (i : Fin 2) : L9 → ℂ := Quotient.lift (fun x : S3 => (x.val i)^9) (by
  intro x y h
  obtain ⟨g,rfl⟩ := (show ∃ g : G, g • y = x from h)
  simp only [smul_coord,mul_pow,LensBranch.root_pow,one_mul])
lemma ninth_cont (i : Fin 2) : Continuous (ninth i) := by unfold ninth; fun_prop
def mixed (i j : Fin 2) : L9 → ℂ := Quotient.lift
    (fun x : S3 => x.val j * (x.val i)^8) (by
  intro x y h
  obtain ⟨g,rfl⟩ := (show ∃ g : G, g • y = x from h)
  simp only [smul_coord]
  calc
    _ = (g.val : ℂ)^9 * (y.val j * (y.val i)^8) := by ring
    _ = _ := by rw [LensBranch.root_pow,one_mul])
lemma mixed_cont (i j : Fin 2) : Continuous (mixed i j) := by unfold mixed; fun_prop
def solid (i : Fin 2) := {x : L9 | ninth i x ≠ 0}
lemma solid_open (i : Fin 2) : IsOpen (solid i) :=
  isOpen_ne_fun (ninth_cont i) continuous_const
lemma mem_solid (i : Fin 2) (x : S3) : q9 x ∈ solid i ↔ x.val i ≠ 0 := by
  change x.val i ^ 9 ≠ 0 ↔ _
  simp
def phase (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨NormedSpace.normalize z,mem_sphere_zero_iff_norm.mpr (norm_normalize hz)⟩
def chart (i j : Fin 2) (x : ↥(solid i)) : Circle × ℂ :=
  (phase (ninth i x) x.prop, mixed i j x / ninth i x)
lemma chart_cont (i j : Fin 2) : Continuous (chart i j) := by
  have h := (ninth_cont i).comp (continuous_subtypeVal (p := (· ∈ solid i)))
  have hn : ∀ x : ↥(solid i), ninth i x ≠ 0 := fun x => x.prop
  exact (((h.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (hn x))).smul h).subtype_mk _).prodMk
    (((mixed_cont i j).comp continuous_subtypeVal).div h hn)
lemma chart_ratio (i j : Fin 2) (x : S3) (h : q9 x ∈ solid i) :
    (chart i j ⟨q9 x,h⟩).2 = x.val j / x.val i := by
  have hi := (mem_solid _ _).mp h
  change x.val j * x.val i ^ 8 / x.val i ^ 9 = _
  field_simp
lemma chart_inj {i j : Fin 2} (hij : i ≠ j) : Injective (chart i j) := by
  rintro ⟨u,hu⟩ ⟨v,hv⟩ e
  obtain ⟨x,rfl⟩ := covering9.toIsQuotientMap.surjective u
  obtain ⟨y,rfl⟩ := covering9.toIsQuotientMap.surjective v
  have er := congrArg Prod.snd e
  have hx := (mem_solid _ _).mp hu
  have hy := (mem_solid _ _).mp hv
  rw [chart_ratio,chart_ratio,div_eq_div_iff hx hy] at er
  let g := x.val i / y.val i
  have hg : g • y.val = x.val := by
    ext k
    change g * y.val k = x.val k
    rcases (by omega : k = i ∨ k = j) with rfl|rfl
    · exact div_mul_cancel₀ _ hy
    · unfold g
      rw [div_mul_eq_mul_div,mul_comm,← er,mul_div_cancel_right₀ _ hy]
  have hn := congrArg norm hg
  rw [norm_smul,mem_sphere_zero_iff_norm.mp y.prop,
    mem_sphere_zero_iff_norm.mp x.prop,mul_one] at hn
  have ep := congrArg (fun p : Circle × ℂ => (p.1 : ℂ)) e
  change NormedSpace.normalize (x.val i ^ 9) = NormedSpace.normalize (y.val i ^ 9) at ep
  rw [← hg,PiLp.smul_apply,smul_eq_mul,mul_pow] at ep
  simp only [NormedSpace.normalize,norm_mul,norm_pow,hn,one_pow,one_mul] at ep
  have h9 : g ^ 9 = 1 := (mul_eq_right₀ (pow_ne_zero _ hy)).mp
    (smul_right_injective ℂ (inv_ne_zero (pow_ne_zero 9 (norm_ne_zero_iff.mpr hy))) ep)
  exact Subtype.ext (covering9.apply_eq_iff_mem_orbit.mpr
    ⟨rootsOfUnity.mkOfPowEq _ h9,Subtype.ext hg⟩)
def vector (i : Fin 2) : ℂ → V := if i = 0 then southV else northV
lemma vector_head (i : Fin 2) (z : ℂ) : vector i z i = 1 := by
  fin_cases i <;> rfl
lemma vector_tail {i j : Fin 2} (h : i ≠ j) (z : ℂ) : vector i z j = z := by
  fin_cases i <;> fin_cases j <;> first | contradiction | rfl
lemma vector_ne (i : Fin 2) (z : ℂ) : vector i z ≠ 0 := by
  intro e
  have := vector_head i z
  rw [e] at this
  exact zero_ne_one (α := ℂ) this
def base (i : Fin 2) (z : ℂ) : S3 := unit _ (vector_ne i z)
lemma base_cont (i : Fin 2) : Continuous (base i) := by
  fin_cases i
  · exact south_cont
  · exact north_cont
def rotated (i : Fin 2) (g : Circle) (z : ℂ) : S3 :=
  ⟨(g : ℂ) • (base i z).val, by
    rw [mem_sphere_zero_iff_norm, norm_smul, g.norm_coe, one_mul]
    exact mem_sphere_zero_iff_norm.mp (base i z).prop⟩
lemma rotated_cont (i : Fin 2) : Continuous (fun p : Circle × ℂ => rotated i p.1 p.2) :=
  subtype_mk ((continuous_subtypeVal.comp continuous_fst).smul
    ((base_cont i).comp continuous_snd).subtypeVal) _
lemma rotated_apply (i k : Fin 2) (g : Circle) (z : ℂ) :
    (rotated i g z).val k = (g : ℂ) * ((‖vector i z‖ : ℂ)⁻¹ * vector i z k) := by
  change (g : ℂ) * (unit _ (vector_ne i z)).val k = _
  rw [unit_apply]
lemma rotated_mem (i : Fin 2) (g : Circle) (z : ℂ) : q9 (rotated i g z) ∈ solid i := by
  rw [mem_solid,rotated_apply,vector_head,mul_one]
  exact mul_ne_zero (g.coe_ne_zero) (inv_ne_zero (ofReal_ne_zero.mpr
    (norm_ne_zero_iff.mpr (vector_ne i z))))
lemma chart_phase (i : Fin 2) (g : Circle) (z : ℂ) :
    phase (ninth i (q9 (rotated i g z))) (rotated_mem i g z) = g^9 := by
  apply Circle.ext
  change NormedSpace.normalize ((rotated i g z).val i ^ 9) = _
  have hn := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (vector_ne i z))
  simp only [rotated_apply,vector_head,mul_one,NormedSpace.normalize,norm_pow,norm_mul,
    g.norm_coe,norm_inv,norm_real,norm_of_nonneg (norm_nonneg _),
    Complex.real_smul,ofReal_inv,Circle.coe_pow,mul_pow]
  field_simp
  rw [Complex.ofReal_div,ofReal_one,ofReal_pow]
  field_simp
def sheet (i : Fin 2) (p : Circle × ℂ) : ↥(solid i) :=
  ⟨q9 (rotated i p.1 p.2),rotated_mem _ _ _⟩
lemma sheet_cont (i : Fin 2) : Continuous (sheet i) :=
  (covering9.toIsQuotientMap.continuous.comp (rotated_cont i)).subtype_mk _
lemma chart_sheet {i j : Fin 2} (h : i ≠ j) (g : Circle) (z : ℂ) :
    chart i j (sheet i (g,z)) = (g^9,z) := by
  apply Prod.ext (chart_phase i g z)
  change (chart i j ⟨q9 (rotated i g z),rotated_mem i g z⟩).2 = z
  rw [chart_ratio,rotated_apply,rotated_apply,vector_head,vector_tail h,mul_one]
  have hn := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (vector_ne i z))
  have hg := g.coe_ne_zero
  field_simp
lemma ninth_pow_quot : IsQuotientMap (fun g : Circle => g^9) :=
  (Circle.isQuotientCoveringMap_npow 9).toIsQuotientMap
lemma chart_bij {i j : Fin 2} (h : i ≠ j) : Bijective (chart i j) := by
  refine ⟨chart_inj h, ?_⟩
  rintro ⟨g,z⟩
  obtain ⟨a,rfl⟩ := ninth_pow_quot.surjective g
  exact ⟨_, chart_sheet h a z⟩
def coordinates {i j : Fin 2} (h : i ≠ j) : ↥(solid i) ≃ₜ Circle × ℂ := by
  let e := Equiv.ofBijective _ (chart_bij h)
  refine ⟨e,chart_cont _ _,ninth_pow_quot.continuous_lift_prod_left ?_⟩
  refine (sheet_cont i).congr ?_
  rintro ⟨g,z⟩
  exact e.eq_symm_apply.mpr (chart_sheet h g z)
def pole := q9 (north 0)
def slit : Set L9 := Subtype.val '' {x : ↥(solid 1) | (chart 1 0 x).1 ≠ 1}
lemma slit_open : IsOpen slit :=
  (solid_open 1).isOpenMap_subtypeVal _ (isOpen_ne_fun (chart_cont 1 0).fst continuous_const)
lemma slit_sub : slit ⊆ solid 1 := by
  rintro _ ⟨x,_,rfl⟩
  exact x.prop
lemma mem_slit (x : ↥(solid 1)) : x.val ∈ slit ↔ (chart 1 0 x).1 ≠ 1 := by
  constructor
  · rintro ⟨y,hy,e⟩
    exact (Subtype.ext e : y = x) ▸ (show (chart 1 0 y).1 ≠ 1 from hy)
  · exact fun h => ⟨x,h,rfl⟩
lemma mem_first (x : ↥(solid 1)) : x.val ∈ solid 0 ↔ (chart 1 0 x).2 ≠ 0 := by
  rcases x with ⟨u,hu⟩
  obtain ⟨y,rfl⟩ := covering9.toIsQuotientMap.surjective u
  change q9 y ∈ solid 0 ↔ _
  rw [mem_solid, chart_ratio]
  have hy := (mem_solid _ _).mp hu
  simp [hy]
lemma union_solid : solid 0 ∪ solid 1 = univ := by
  refine eq_univ_of_forall ?_
  intro u
  obtain ⟨x,rfl⟩ := covering9.toIsQuotientMap.surjective u
  rw [mem_union,mem_solid,mem_solid]
  by_contra! h
  apply vne x
  ext i
  fin_cases i
  · exact h.1
  · exact h.2
lemma pole_eq : pole = (sheet 1 (1,0)).val := by
  apply congrArg q9
  apply Subtype.ext
  change (north 0).val = (1 : ℂ) • (north 0).val
  rw [one_smul]
lemma chart_pole (x : ↥(solid 1)) : x.val = pole ↔ chart 1 0 x = (1,0) := by
  rw [pole_eq, ← Subtype.ext_iff, ← (chart_inj (by decide : (1 : Fin 2) ≠ 0)).eq_iff,
    chart_sheet (by decide : (1 : Fin 2) ≠ 0),one_pow]
lemma union_slit : solid 0 ∪ slit = {pole}ᶜ := by
  ext u
  by_cases hu : u ∈ solid 1
  · let x : ↥(solid 1) := ⟨u,hu⟩
    change (x.val ∈ solid 0 ∨ x.val ∈ slit) ↔ ¬x.val = pole
    rw [mem_first,mem_slit,chart_pole,Prod.ext_iff]
    tauto
  · have hm : u ∈ solid 0 := (show u ∈ solid 0 ∪ solid 1 by rw [union_solid]; trivial).resolve_right hu
    have hn : u ≠ pole := by
      intro e
      rw [e,pole_eq] at hu
      exact hu (sheet 1 (1,0)).prop
    exact iff_of_true (Or.inl hm) hn
abbrev Cut := ({1}ᶜ : Set Circle)
abbrev Tilt := ({0}ᶜ : Set ℂ)
abbrev Narrow := solid 0 ∩ slit
abbrev Wide := solid 0 ∩ solid 1
def northChart := coordinates (by decide : (1 : Fin 2) ≠ 0)
def rectangular (S : Set L9) (T : Set Circle) (D : Set ℂ)
    (sub : S ⊆ solid 1) (hr : ∀ x : ↥(solid 1),
      x.val ∈ S ↔ (chart 1 0 x).1 ∈ T ∧ (chart 1 0 x).2 ∈ D) :
    ↥S ≃ₜ ↥T × ↥D := by
  let a := (FreePlug.A2.inside sub).symm
  let b : {x : ↥(solid 1) // x.val ∈ S} ≃ₜ ↥(T ×ˢ D) := northChart.subtype hr
  exact (a.trans b).trans (Homeomorph.Set.prod T D)
def slitChart : ↥slit ≃ₜ ↥Cut × ↥(univ : Set ℂ) :=
  rectangular _ _ _ slit_sub (fun x => by rw [mem_slit]; exact (and_iff_left trivial).symm)
def narrowChart : ↥Narrow ≃ₜ ↥Cut × ↥Tilt :=
  rectangular _ _ _ (inter_subset_right.trans slit_sub) (fun x => by
    rw [mem_inter_iff,mem_first,mem_slit]; exact and_comm)
def wideChart : ↥Wide ≃ₜ ↥(univ : Set Circle) × ↥Tilt :=
  rectangular _ _ _ inter_subset_right (fun x => by
    rw [mem_inter_iff,mem_first,and_iff_left x.prop]
    exact (and_iff_right trivial).symm)
end Heegaard
namespace Puncture
open CapHomology PiHandle
lemma avoid : ContractibleSpace ↥({1}ᶜ : Set Circle) := by
  let a : SphereCuts.unit ℂ := (1 : Circle)
  let : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  exact (SphereCuts.chart 1 a).contractibleSpace
end Puncture
namespace Dual.Filling
open CapHomology.RealHandle LensTower
open CapHomology.Cuts
variable {X : Type} [TopologicalSpace X] {D : Polar} {j : C(S1 × S1,X)} (F : Filling D j)
def solid : C((S1 × S1) × I,L9) :=
  ⟨fun z => F.a ((0,D.q (z.1.1,z.2)),z.1.2),by fun_prop⟩
lemma solid_eq (s t s' t' : S1) (r r' : I) :
    F.solid ((s,t),r) = F.solid ((s',t'),r') ↔
    (r = r' ∧ (r = 0 ∨ s = s')) ∧ t = t' := by
  change F.a ((0,D.q (s,r)),t) = F.a ((0,D.q (s',r')),t') ↔ _
  rw [F.emb.injective.eq_iff]
  simp only [Prod.mk.injEq,true_and,D.eq]
def glue : C(X ⊕ ((S1 × S1) × I),L9) :=
  ⟨_, F.i.continuous.sumElim F.solid.continuous⟩
lemma quotGlue [CompactSpace X] : IsQuotientMap F.glue := by
  apply F.glue.continuous.isClosedMap.isQuotientMap F.glue.continuous
  intro y
  rcases F.cover y with ⟨x,rfl⟩ | ⟨⟨⟨k,d⟩,t⟩,rfl⟩
  · exact ⟨.inl x,rfl⟩
  · obtain ⟨⟨s,r⟩,rfl⟩ := D.onto d
    rw [show k = 0 from Subsingleton.elim _ _]
    exact ⟨.inr ((s,t),r),rfl⟩
def core : C(S1,L9) := ⟨fun t => F.solid ((point,t),0),by fun_prop⟩
def slice : C(Disk,L9) := ⟨fun d => F.a ((0,d),point),by fun_prop⟩
def p : L9 := F.core point
def U : Set (puncture F.p) := Subtype.val ⁻¹' (Set.range F.core)ᶜ
def V : Set (puncture F.p) := Subtype.val ⁻¹' ((Set.range F.i)ᶜ ∩ (Set.range F.slice)ᶜ)
lemma openU : IsOpen F.U :=
  (isCompact_range F.core.continuous).isClosed.isOpen_compl.preimage continuous_subtypeVal
lemma openV [CompactSpace X] : IsOpen F.V :=
  ((isCompact_range F.i.continuous).isClosed.isOpen_compl.inter
    (isCompact_range F.slice.continuous).isClosed.isOpen_compl).preimage continuous_subtypeVal
lemma exterior_off (x : X) : F.i x ∉ Set.range F.core := by
  rintro ⟨t,h⟩
  exact zero_ne_one ((F.seam x point t 0).mp h.symm).2
lemma solid_off (s t : S1) (r : I) :
    F.solid ((s,t),r) ∉ Set.range F.core ↔ 0 < r := by
  constructor
  · intro h
    apply lt_of_le_of_ne (show (0 : I) ≤ r from unitInterval.nonneg r)
    intro hr
    exact h ⟨t,(F.solid_eq point t s t 0 r).mpr ⟨⟨hr,Or.inl rfl⟩,rfl⟩⟩
  · rintro hr ⟨u,h⟩
    exact hr.ne ((F.solid_eq point u s t 0 r).mp h).1.1
lemma solid_inner (s t : S1) (r : I) :
    F.solid ((s,t),r) ∈ ((Set.range F.i)ᶜ ∩ (Set.range F.slice)ᶜ) ↔
    r < 1 ∧ t ≠ point := by
  constructor
  · rintro ⟨h,k⟩
    constructor
    · apply lt_of_le_of_ne (show r ≤ (1 : I) from unitInterval.le_one r)
      intro hr
      exact h ⟨j (s,t),(F.seam _ s t r).mpr ⟨rfl,hr⟩⟩
    · rintro rfl
      exact k ⟨D.q (s,r),rfl⟩
  · rintro ⟨hr,ht⟩
    constructor
    · rintro ⟨x,h⟩
      exact hr.ne ((F.seam x s t r).mp h).2
    · rintro ⟨d,h⟩
      exact ht (congrArg Prod.snd (F.emb.injective h.symm))
lemma union : F.U ∪ F.V = Set.univ := by
  ext y
  refine iff_true_intro ?_
  by_cases h : y.val ∈ Set.range F.core
  · obtain ⟨t,he⟩ := h
    right
    change y.val ∈ ((Set.range F.i)ᶜ ∩ (Set.range F.slice)ᶜ)
    rw [← he]
    exact (F.solid_inner point t 0).mpr ⟨zero_lt_one,fun ht =>
      y.property (he.symm.trans (congrArg F.core ht))⟩
  · exact Or.inl h
end Dual.Filling
namespace ModHom
open AlgebraicTopology
open CapHomology (S1 ZeroSphere card_two punctureToZeroSphere)
open CapHomology.SphereCuts
lemma circleOverlapZero (a : S1) :
    IsZero (homologyOf ↥(({a}ᶜ ∩ {-a}ᶜ : Set S1)) 1) := by
  have : Fact (finrank ℝ (R 2) = 1 + 1) := ⟨by simp [R]⟩
  let e := (CapHomology.Mesh.overlapHomeo a (-a)).toHomotopyEquiv.trans
    ((overlapChart 1 a).toHomotopyEquiv.trans punctureToZeroSphere)
  have : Finite ZeroSphere := Nat.finite_of_card_ne_zero (by rw [card_two]; decide)
  have : TotallyDisconnectedSpace (TopCat.of ZeroSphere) :=
    inferInstanceAs (TotallyDisconnectedSpace ZeroSphere)
  exact (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace V 1 Q
    (TopCat.of ZeroSphere) one_ne_zero).of_iso (homologyIso e 1)
lemma circleZero : IsZero (homologyOf S1 2) := by
  let a := CapHomology.RealHandle.point
  let U := ({a}ᶜ : Set S1)
  let V := ({-a}ᶜ : Set S1)
  have : Fact (finrank ℝ (R 2) = 1 + 1) := ⟨by simp [R]⟩
  have : ContractibleSpace ↥U := (chart 1 a).contractibleSpace
  have : ContractibleSpace ↥V := (chart 1 (-a)).contractibleSpace
  have h : U ∪ V = Set.univ := CapHomology.Mesh.cover a
  have := OpenCover.epi U V isClosed_singleton.isOpen_compl isClosed_singleton.isOpen_compl h
  exact IsZero.of_epi (homologyMap (OpenCover.comparison U V) 2)
    ((circleOverlapZero a).of_iso (push_two (OpenCover.left U V) (OpenCover.right U V)))
end ModHom
namespace Puncture
section
open ModHom
section Glue
variable {A B C D E F : Chain} {i : A ⟶ B} {j : A ⟶ C} {k : D ⟶ E} {l : D ⟶ F}
    (a : A ⟶ D) (b : B ⟶ E) (c : C ⟶ F) (hi : i ≫ b = a ≫ k) (hj : j ≫ c = a ≫ l)
def glueMap : pushout i j ⟶ pushout k l :=
  pushout.desc (b ≫ pushout.inl _ _) (c ≫ pushout.inr _ _) (by
    rw [← assoc,hi,assoc,pushout.condition,← assoc,← hj,
      assoc])
lemma glueMap_inl : pushout.inl i j ≫ glueMap a b c hi hj = b ≫ pushout.inl k l :=
  pushout.inl_desc _ _ _
lemma glueMap_inr : pushout.inr i j ≫ glueMap a b c hi hj = c ≫ pushout.inr k l :=
  pushout.inr_desc _ _ _
def glueMorphism : glueSequence i j ⟶ glueSequence k l := by
  refine ShortComplex.homMk a (biprod.map b c) (glueMap a b c hi hj) ?_ ?_
  · change a ≫ biprod.lift k (-l) = biprod.lift i (-j) ≫ biprod.map b c
    apply biprod.hom_ext
    · rw [assoc,biprod.lift_fst,assoc,biprod.map_fst,
        ← assoc,biprod.lift_fst,hi]
    · rw [assoc,biprod.lift_snd,assoc,biprod.map_snd,
        ← assoc,biprod.lift_snd,neg_comp,comp_neg,hj]
  · change biprod.map b c ≫ biprod.desc (pushout.inl k l) (pushout.inr k l) =
      biprod.desc (pushout.inl i j) (pushout.inr i j) ≫ glueMap a b c hi hj
    apply biprod.hom_ext'
    · rw [← assoc,biprod.inl_map,assoc,biprod.inl_desc,
        ← assoc,biprod.inl_desc,glueMap_inl]
    · rw [← assoc,biprod.inr_map,assoc,biprod.inr_desc,
        ← assoc,biprod.inr_desc,glueMap_inr]
lemma glueMap_mono [Mono i] [Mono k] (hB : IsZero (B.homology 2))
    (hC : IsZero (C.homology 2)) (ha : Mono (homologyMap a 1)) :
    Mono (homologyMap (glueMap a b c hi hj) 2) := by
  have s := glueExact i j
  have t := glueExact k l
  have sm := s.mono_δ 2 1 rfl (sumZero 2 hB hC)
  have he := HomologySequence.δ_naturality (glueMorphism a b c hi hj) s t 2 1 rfl
  change s.δ 2 1 rfl ≫ homologyMap a 1 =
    homologyMap (glueMap a b c hi hj) 2 ≫ t.δ 2 1 rfl at he
  refine @mono_of_mono _ _ _ _ _ (homologyMap (glueMap a b c hi hj) 2) (t.δ 2 1 rfl) ?_
  rw [← he]
  exact @mono_comp _ _ _ _ _ _ sm _ ha
lemma glueLeft_mono (i : A ⟶ B) (j : A ⟶ C) [Mono i] (hA : IsZero (A.homology 2)) :
    Mono (homologyMap (pushout.inl i j) 2) := by
  have s := glueExact i j
  have hm : Mono (homologyMap (glueSequence i j).g 2) :=
    (s.homology_exact₂ 2).mono_g (hA.eq_of_src _ _)
  have h : Mono (homologyMap (biprod.inl : B ⟶ B ⊞ C) 2) := by
    have : Mono (homologyMap (biprod.inl : B ⟶ B ⊞ C) 2 ≫ homologyMap biprod.fst 2) := by
      rw [← homologyMap_comp,biprod.inl_fst,homologyMap_id]
      infer_instance
    exact mono_of_mono _ (homologyMap biprod.fst 2)
  have eq : biprod.inl ≫ biprod.desc (pushout.inl i j) (pushout.inr i j) =
      pushout.inl i j := biprod.inl_desc _ _
  rw [← eq, homologyMap_comp]
  exact @mono_comp _ _ _ _ _ _ h _ hm
end Glue
lemma mono_descends {A B C : ModHom.V} (u : A ⟶ B) (v : B ⟶ C)
    (e : Epi u) (h : Mono (u ≫ v)) : Mono v := by
  apply (ModuleCat.mono_iff_injective _).mpr
  intro x y hxy
  obtain ⟨x,rfl⟩ := (ModuleCat.epi_iff_surjective u).mp e x
  obtain ⟨y,rfl⟩ := (ModuleCat.epi_iff_surjective u).mp e y
  exact congrArg u.hom (((ModuleCat.mono_iff_injective _).mp h) hxy)
end
section
open ModHom ModHom.OpenCover
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (U V : Set X) (S T : Set Y)
lemma into_mono (mono : Mono (homologyMap (comparison U V) 2))
    (h : IsZero (homologyOf ↥(U ∩ V) 2)) :
    Mono (homologyMap (singular.map (into U)) 2) := by
  have hm := glueLeft_mono (singular.map (left U V)) (singular.map (right U V)) h
  have e : pushout.inl (singular.map (left U V)) (singular.map (right U V)) ≫
      comparison U V = singular.map (into U) := pushout.inl_desc _ _ _
  rw [← e,homologyMap_comp]
  exact @mono_comp _ _ _ _ _ _ hm _ mono
def restrict {U : Set X} {S : Set Y} (f : C(X,Y)) (hf : Set.MapsTo f U S) : C(↥U,↥S) :=
  ⟨fun x => ⟨f x.val,hf x.prop⟩,(f.continuous.comp continuous_subtypeVal).subtype_mk _⟩
variable (f : C(X,Y)) (hf : Set.MapsTo f U S) (hg : Set.MapsTo f V T)
lemma nat_left :
    singular.map (left U V) ≫ singular.map (ofHom (restrict f hf)) =
    singular.map (ofHom (restrict f (hf.inter_inter hg))) ≫ singular.map (left S T) := by
  rw [← singular.map_comp,← singular.map_comp]
  rfl
lemma nat_right :
    singular.map (right U V) ≫ singular.map (ofHom (restrict f hg)) =
    singular.map (ofHom (restrict f (hf.inter_inter hg))) ≫ singular.map (right S T) := by
  rw [← singular.map_comp,← singular.map_comp]
  rfl
def mapSmall : small U V ⟶ small S T :=
  glueMap _ _ _ (nat_left U V S T f hf hg) (nat_right U V S T f hf hg)
lemma nat_small :
    comparison U V ≫ singular.map (ofHom f) = mapSmall U V S T f hf hg ≫ comparison S T := by
  apply pushout.hom_ext
  · rw [← assoc,comparison,pushout.inl_desc,← assoc,mapSmall,
      glueMap_inl,assoc,comparison,pushout.inl_desc,← singular.map_comp,
      ← singular.map_comp]
    rfl
  · rw [← assoc,comparison,pushout.inr_desc,← assoc,mapSmall,
      glueMap_inr,assoc,comparison,pushout.inr_desc,← singular.map_comp,
      ← singular.map_comp]
    rfl
lemma mv (hU : IsZero (homologyOf ↥U 2))
    (hV : IsZero (homologyOf ↥V 2))
    (epi : Epi (homologyMap (comparison U V) 2))
    (mono : Mono (homologyMap (comparison S T) 2))
    (hi : Mono (homologyMap (singular.map (ofHom (restrict f (hf.inter_inter hg)))) 1)) :
    Mono (homologyMap (singular.map (ofHom f)) 2) := by
  have h : Mono (homologyMap (mapSmall U V S T f hf hg) 2) :=
    glueMap_mono _ _ _ (nat_left U V S T f hf hg) (nat_right U V S T f hf hg) hU hV hi
  apply mono_descends _ _ epi
  rw [← homologyMap_comp,nat_small U V S T f hf hg,homologyMap_comp]
  exact @mono_comp _ _ _ _ _ _ h _ mono
end
end Puncture
namespace Heegaard
open LensTower Set
open ModHom ModHom.OpenCover
section
open FreePlug.A2 (inside contractRight)
abbrev Hole := ↥({pole}ᶜ : Set L9)
def incl : C(Hole,L9) := ⟨Subtype.val,continuous_subtypeVal⟩
lemma sub_solid : solid 0 ⊆ {pole}ᶜ := by rw [← union_slit]; exact subset_union_left
lemma sub_slit : slit ⊆ {pole}ᶜ := by rw [← union_slit]; exact subset_union_right
abbrev U := incl ⁻¹' solid 0
abbrev W := incl ⁻¹' slit
lemma open_cover : U ∪ W = univ := by
  rw [U,W, ← preimage_union,union_slit]
  exact eq_univ_of_forall (fun x => x.prop)
lemma zero_U : IsZero (homologyOf ↥U 2) :=
  circleZero.of_iso (homologyIso
    ((((inside sub_solid).trans (coordinates (by decide : (0 : Fin 2) ≠ 1))).toHomotopyEquiv.trans
      (contractRight _ _)).trans PiHandle.roundCircle.symm.toHomotopyEquiv) 2)
lemma zero_W : IsZero (homologyOf ↥W 2) := by
  let : ContractibleSpace ↥Cut := Puncture.avoid
  let : ContractibleSpace ↥(univ : Set ℂ) := (Homeomorph.Set.univ ℂ).contractibleSpace
  let : ContractibleSpace ↥W := ((inside sub_slit).trans slitChart).contractibleSpace
  exact contractibleHomol Q _ 2 (by decide)
lemma map_U : MapsTo incl U (solid 0) := fun _ h => h
lemma map_W : MapsTo incl W (solid 1) := fun _ h => slit_sub h
def forget : ↥(U ∩ W) ≃ₜ ↥Narrow :=
  inside (inter_subset_left.trans sub_solid : Narrow ⊆ {pole}ᶜ)
lemma mono_overlap : Mono (homologyMap
    (singular.map (ofHom (Puncture.restrict incl (map_U.inter_inter map_W)))) 1) := by
  let : ContractibleSpace ↥Cut := Puncture.avoid
  let e := ((forget.trans narrowChart).trans
    (Homeomorph.prodComm _ _)).toHomotopyEquiv.trans (contractRight _ _)
  let g : C(↥Wide,↥Tilt) := ⟨fun x => (wideChart x).2,wideChart.continuous.snd⟩
  refine @mono_of_mono _ _ _ _ _ _ (homologyMap (singular.map (ofHom g)) 1) ?_
  rw [← homologyMap_comp,← singular.map_comp]
  exact inferInstanceAs (Mono (homologyIso e 1).hom)
lemma mono_pole (h : Mono (homologyMap (comparison (solid 0) (solid 1)) 2)) :
    Mono (homologyMap (singular.map (into ({pole}ᶜ : Set L9))) 2) :=
  Puncture.mv U W (solid 0) (solid 1) incl map_U map_W zero_U zero_W
    (OpenCover.epi U W ((solid_open 0).preimage incl.continuous)
      (slit_open.preimage incl.continuous) open_cover) h mono_overlap
end
def punctureEquiv {p q : L9} (e : L9 ≃ₜ L9) (h : e p = q) :
    ↥({p}ᶜ : Set L9) ≃ₜ ↥({q}ᶜ : Set L9) :=
  e.subtype (fun x => by
    change x ≠ p ↔ e x ≠ q
    rw [← h,Ne,Ne,e.injective.eq_iff])
lemma mono (h : Mono (homologyMap (comparison (solid 0) (solid 1)) 2)) (p : L9) :
    Mono (homologyMap (singular.map (into ({p}ᶜ : Set L9))) 2) := by
  obtain ⟨e,he⟩ := Puncture.transitive p pole
  let f := punctureEquiv e he
  let u : TopCat.of L9 ⟶ TopCat.of L9 := ofHom ⟨e,e.continuous⟩
  let v := ofHom f.toHomotopyEquiv.toFun
  have nat : into ({p}ᶜ : Set L9) ≫ u = v ≫ into ({pole}ᶜ : Set L9) := rfl
  have : IsIso (homologyMap (singular.map v) 2) := (homologyIso f.toHomotopyEquiv 2).isIso_hom
  have hv : Mono (homologyMap (singular.map v) 2) := inferInstance
  refine @mono_of_mono _ _ _ _ _ _ (homologyMap (singular.map u) 2) ?_
  rw [← homologyMap_comp,← singular.map_comp,nat,singular.map_comp,homologyMap_comp]
  exact @mono_comp _ _ _ _ _ _ hv _ (mono_pole h)
end Heegaard
namespace Dual.Filling
open CapHomology.RealHandle LensTower
open CapHomology.Cuts
variable {X : Type} [TopologicalSpace X] {D : Polar} {j : C(S1 × S1,X)} (F : Filling D j)
def longitudeProj : C(S1 × S1,S1) := ⟨Prod.snd,continuous_snd⟩
def seamHtpy : ContinuousMap.Homotopy (F.core.comp longitudeProj) (F.i.comp j) := by
  refine ⟨⟨fun z => F.solid (z.2,z.1),F.solid.continuous.comp continuous_swap⟩,?_,?_⟩
  · rintro ⟨s,t⟩
    exact (F.solid_eq s t point t 0 0).mpr ⟨⟨rfl,Or.inl rfl⟩,rfl⟩
  · rintro ⟨s,t⟩
    exact ((F.seam (j (s,t)) s t 1).mpr ⟨rfl,rfl⟩).symm
end Dual.Filling
namespace ModHom
open AlgebraicTopology Simplicial
lemma cycle_maps_to_boundary {A B : Chain} (f : A ⟶ B) (n p q : ℕ)
    (hp : (ComplexShape.down ℕ).prev n = p) (hq : (ComplexShape.down ℕ).next n = q)
    (h : homologyMap f n = 0)
    (x : A.X n) (hx : x ∈ LinearMap.ker (A.d n q).hom) :
    (f.f n).hom x ∈ LinearMap.range (B.d p n).hom := by
  subst p q
  have e : A.iCycles n ≫ f.f n ≫ B.pOpcycles n = 0 := by
    rw [← assoc,← cyclesMap_i,assoc,← homology_π_ι,
      ← assoc,← homologyπ_naturality,h,comp_zero,zero_comp]
  have ee : (A.sc n).moduleCatLeftHomologyData.i ≫ f.f n ≫ B.pOpcycles n = 0 := by
    rw [← ShortComplex.moduleCatCyclesIso_inv_iCycles,assoc]
    change (A.sc n).moduleCatCyclesIso.inv ≫ A.iCycles n ≫ f.f n ≫ B.pOpcycles n = 0
    erw [e,comp_zero]
  apply ((B.sc n).moduleCat_pOpcycles_eq_zero_iff _).mp
  exact congrArg (fun u : (A.sc n).moduleCatLeftHomologyData.K ⟶ B.opcycles n =>
    u.hom ⟨x,hx⟩) ee
open SingularTest Exterior Exterior.Singular CapHomology.RealHandle
variable {X : Type} [TopologicalSpace X] {j : C(S1 × S1,X)}
lemma triangle_map (Y : Type) [TopologicalSpace Y] (g : C(Y,X)) (τ : (S Y) _⦋2⦌) :
    ((singular.map (ofHom g)).f 2).hom (tri (S Y) τ) =
      tri (S X) ((TopCat.toSSet.map (ofHom g)).app _ τ) := by
  have e := SSet.ι_chainComplexMap_f _ _ (TopCat.toSSet.map (ofHom g)) F τ
  exact congrArg (fun u : F ⟶ ((S X).chainComplex F).X 2 => u.hom (1 : ZMod 3)) e
lemma marked_zero (h : homologyMap (singular.map (ofHom j)) 2 = 0)
    (r : Path CapHomology.RealHandle.point CapHomology.RealHandle.point) : Chiral.Filled (Dual.torus j r) := by
  let k := idMap (S1 × S1)
  let s := Dual.torus k r
  have he := cycle_maps_to_boundary (singular.map (ofHom j)) 2 3 1
    ((ComplexShape.down ℕ).prev_eq' rfl) ((ComplexShape.down ℕ).next_eq' rfl) h _
    (torus_cycle s (torus_horiz k r) (torus_vert k r))
  erw [map_sub,triangle_map,triangle_map] at he
  exact he
end ModHom
namespace Dual.Filling
variable {X : Type} [TopologicalSpace X] {D : Polar} {j : C(S1 × S1,X)} (F : Filling D j)
section
open CapHomology.RealHandle LensTower
open CapHomology.Cuts
section
lemma partQuot {A B C' T : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C'] [TopologicalSpace T] {f : A → B} (hf : IsQuotientMap f)
    (i : C(T,B)) (hi : Injective i) {q : C' → T} (hc : Continuous q)
    (k : C' → A) (hk : IsOpenMap k) (comm : ∀ z, f (k z) = i (q z))
    (full : ∀ x y, f x = i y → ∃ z, k z = x) : IsQuotientMap q := by
  constructor
  · refine .of_isOpen_preimage_iff_isOpen fun s => ⟨fun hs => ?_, fun hs => hs.preimage hc⟩
    have eq : f ⁻¹' (i '' s) = k '' (q ⁻¹' s) := by
      ext x
      constructor
      · rintro ⟨y,hy,he⟩
        obtain ⟨z,rfl⟩ := full x y he.symm
        have h : q z = y := hi ((comm z).symm.trans he.symm)
        exact ⟨z,show q z ∈ s from h.symm ▸ hy, rfl⟩
      · rintro ⟨z,hz,rfl⟩
        exact ⟨q z,hz,(comm z).symm⟩
    have ho := hf.isCoinducing.isOpen_preimage.mp (eq.symm ▸ hk _ hs :
      IsOpen (f ⁻¹' (i '' s)))
    simpa only [Set.preimage_image_eq _ hi] using ho.preimage i.continuous
  · intro y
    obtain ⟨x,hx⟩ := hf.surjective (i y)
    obtain ⟨z,rfl⟩ := full x y hx
    exact ⟨z,hi ((comm z).symm.trans hx)⟩
def intoLens {p : L9} (S : Set (puncture p)) : C(↥S,L9) :=
  ⟨fun z => z.val.val, continuous_subtypeVal.comp continuous_subtypeVal⟩
lemma intoLens_inj {p : L9} (S : Set (puncture p)) : Injective (intoLens S) :=
  fun _ _ h => Subtype.ext (Subtype.ext h)
def away {x : L9} (h : x ∉ Set.range F.core) : ↥F.U :=
  ⟨⟨x,fun he => h ⟨point,Eq.symm he⟩⟩,h⟩
def base : C(X,↥F.U) :=
  ⟨fun x => F.away (F.exterior_off x), (F.i.continuous.subtype_mk _).subtype_mk _⟩
open CapHomology.RealHandle.Adjunction (Pos)
def shell : C((S1 × S1) × Pos,↥F.U) :=
  ⟨fun z => F.away ((F.solid_off z.1.1 z.1.2 z.2).mpr z.2.property),
    ((F.solid.continuous.comp
      (continuous_fst.prodMk continuous_snd.subtypeVal)).subtype_mk _).subtype_mk _⟩
def qU : C(X ⊕ ((S1 × S1) × Pos),↥F.U) :=
  ⟨_,F.base.continuous.sumElim F.shell.continuous⟩
lemma quotientU [CompactSpace X] : IsQuotientMap F.qU := by
  refine partQuot F.quotGlue (intoLens F.U) (intoLens_inj F.U) F.qU.continuous
    (Sum.map id (Prod.map id Subtype.val))
    (IsOpenMap.id.sumMap (IsOpenMap.id.prodMap isOpen_Ioi.isOpenMap_subtypeVal))
    (by rintro (x|x) <;> rfl) ?_
  rintro (x|⟨⟨s,t⟩,r⟩) y he
  · exact ⟨.inl x,rfl⟩
  · have h : F.solid ((s,t),r) ∉ Set.range F.core := by
      change F.glue (.inr ((s,t),r)) ∉ Set.range F.core
      rw [he]
      exact y.property
    exact ⟨.inr ((s,t),⟨r,(F.solid_off s t r).mp h⟩),rfl⟩
def preBack (j : C(S1 × S1,X)) : C(X ⊕ ((S1 × S1) × Pos),X) :=
  ⟨_,continuous_id.sumElim (j.continuous.comp continuous_fst)⟩
lemma factors : FactorsThrough (preBack j) F.qU := by
  rintro (x|⟨⟨s,t⟩,r⟩) (y|⟨⟨a,b⟩,u⟩) h
  · exact F.inj (congrArg (intoLens F.U) h)
  · exact ((F.seam x a b u).mp (congrArg (intoLens F.U) h)).1
  · exact ((F.seam y s t r).mp (congrArg (intoLens F.U) h.symm)).1.symm
  · obtain ⟨⟨_,hs⟩,ht⟩ := (F.solid_eq s t a b r u).mp (congrArg (intoLens F.U) h)
    exact congrArg j (Prod.ext (hs.resolve_left (ne_of_gt r.property)) ht)
variable [CompactSpace X]
def back : C(↥F.U,X) := F.quotientU.lift (preBack j) F.factors
lemma back_base (x : X) : F.back (F.base x) = x :=
  lift_apply F.quotientU (preBack j) F.factors (.inl x)
end
section
open CapHomology.RealHandle.Adjunction (Middle contractMiddle)
abbrev CutAnnulus := (S1 × puncture point) × Middle
def qM : C(CutAnnulus,↥(F.U ∩ F.V)) := by
  refine ⟨fun z => ⟨(F.away ((F.solid_off z.1.1 z.1.2 z.2).mpr z.2.property.1)).val,
    (F.solid_off z.1.1 z.1.2 z.2).mpr z.2.property.1,
    (F.solid_inner z.1.1 z.1.2 z.2).mpr ⟨z.2.property.2,z.1.2.property⟩⟩,?_⟩
  exact ((F.solid.continuous.comp
    ((continuous_fst.fst.prodMk continuous_fst.snd.subtypeVal).prodMk
      continuous_snd.subtypeVal)).subtype_mk _).subtype_mk _
lemma quotientM [CompactSpace X] : IsQuotientMap F.qM := by
  refine partQuot F.quotGlue (intoLens (F.U ∩ F.V))
    (intoLens_inj (F.U ∩ F.V)) F.qM.continuous
    (Sum.inr ∘ Prod.map (Prod.map id Subtype.val) Subtype.val)
    (isOpenMap_inr.comp ((IsOpenMap.id.prodMap
      isClosed_singleton.isOpen_compl.isOpenMap_subtypeVal).prodMap
      isOpen_Ioo.isOpenMap_subtypeVal)) (fun _ => rfl) ?_
  rintro (x|⟨⟨s,t⟩,r⟩) y he
  · exact (y.property.2.1 ⟨x,he⟩).elim
  · change F.solid ((s,t),r) = y.val.val at he
    have hu : y.val.val ∉ Set.range F.core := y.property.1
    have hv : y.val.val ∈ ((Set.range F.i)ᶜ ∩ (Set.range F.slice)ᶜ) := y.property.2
    rw [← he,F.solid_off] at hu
    rw [← he,F.solid_inner] at hv
    exact ⟨((s,⟨t,hv.2⟩),⟨r,hu,hv.1⟩),rfl⟩
lemma injM : Injective F.qM := by
  rintro ⟨⟨s,t⟩,r⟩ ⟨⟨a,b⟩,u⟩ h
  obtain ⟨⟨hr,hs⟩,ht⟩ := (F.solid_eq s t a b r u).mp
    (congrArg (intoLens (F.U ∩ F.V)) h)
  exact Prod.ext (Prod.ext (hs.resolve_left (ne_of_gt r.property.1)) (Subtype.ext ht))
    (Subtype.ext hr)
variable [CompactSpace X]
def annulus : CutAnnulus ≃ₜ ↥(F.U ∩ F.V) :=
  (Equiv.ofBijective F.qM ⟨F.injM,F.quotientM.surjective⟩).toHomeomorphOfContinuousOpen
    F.qM.continuous (F.quotientM.isCoinducing.isOpenMap_of_injective F.injM)
def overlapEquiv : ↥(F.U ∩ F.V) ≃ₕ S1 := by
  letI : Fact (finrank ℝ (CapHomology.SphereCuts.R 2) = 1 + 1) :=
    ⟨by simp [CapHomology.SphereCuts.R]⟩
  letI := (CapHomology.SphereCuts.chart 1 point).contractibleSpace
  letI := contractMiddle
  exact (F.annulus.symm.toHomotopyEquiv.trans forget).trans forget
end
end
section
open ModHom Exterior.Singular
open CapHomology.RealHandle (point)
lemma filled_zero :
    homologyMap (singular.map (ofHom j)) 2 ≫
      homologyMap (singular.map (ofHom F.i)) 2 = 0 := by
  have h : TopCat.Homotopy (ofHom j ≫ ofHom F.i)
      (ofHom longitudeProj ≫ ofHom F.core) := F.seamHtpy.symm
  rw [← homologyMap_comp,← singular.map_comp]
  refine (TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor h Q 2).trans ?_
  change homologyMap (singular.map (ofHom longitudeProj ≫ ofHom F.core)) 2 = 0
  rw [singular.map_comp,homologyMap_comp]
  have e : homologyMap (singular.map (ofHom F.core)) 2 = 0 := circleZero.eq_of_src _ _
  rw [e,comp_zero]
lemma marked_of_mono (hi : Mono (homologyMap (singular.map (ofHom F.i)) 2))
    (r : Path CapHomology.RealHandle.point CapHomology.RealHandle.point) : Chiral.Filled (Dual.torus j r) := by
  apply marked_zero _ r
  rw [← cancel_mono (homologyMap (singular.map (ofHom F.i)) 2), F.filled_zero,
    zero_comp]
variable [CompactSpace X]
lemma base_mono : Mono (homologyMap (singular.map (ofHom F.base)) 2) := by
  have h : F.back.comp F.base = idMap X :=
    map_ext (fun x => F.back_base x)
  have hi : (F.back.comp F.base).Homotopic (idMap X) := by rw [h]
  have m : Mono (homologyMap (singular.map (ofHom F.base)) 2 ≫
      homologyMap (singular.map (ofHom F.back)) 2) := by
    rw [homol_comp Q _ _ hi]
    infer_instance
  exact mono_of_mono _ (homologyMap (singular.map (ofHom F.back)) 2)
lemma exterior_mono (hp : Mono (homologyMap (singular.map (Cuts.into F.p)) 2))
    (hm : Mono (homologyMap (OpenCover.comparison F.U F.V) 2)) :
    Mono (homologyMap (singular.map (ofHom F.i)) 2) := by
  have hu := Puncture.into_mono F.U F.V hm (circleZero.of_iso (homologyIso F.overlapEquiv 2))
  have hb := F.base_mono
  have e : ofHom F.i = ofHom F.base ≫ OpenCover.into F.U ≫ Cuts.into F.p := rfl
  rw [e,singular.map_comp,singular.map_comp,homologyMap_comp,homologyMap_comp]
  infer_instance
end
end Dual.Filling
namespace ModHom
open LensTower Heegaard
lemma punctured_mono (p : L9) :
    Mono (homologyMap (singular.map (Cuts.into p)) 2) :=
  Heegaard.mono (OpenCover.mono _ _ (solid_open 0) (solid_open 1) union_solid) p
end ModHom
namespace Dual.Filling
open ModHom Exterior.Singular
open CapHomology.RealHandle (point)
variable {X : Type} [TopologicalSpace X] [CompactSpace X] {D : Polar}
    {j : C(S1 × S1,X)} (F : Filling D j)
lemma incl_mono :
    Mono (homologyMap (singular.map (ofHom F.i)) 2) :=
  F.exterior_mono (punctured_mono F.p) (OpenCover.mono _ _ F.openU F.openV F.union)
include F in
lemma marked_zero (r : Path CapHomology.RealHandle.point CapHomology.RealHandle.point) : Chiral.Filled (Dual.torus j r) :=
  F.marked_of_mono F.incl_mono r
end Dual.Filling
namespace Chiral
section
open CapHomology.RealHandle LensTower.Cyclic
lemma character (R : SmoothData) : R.surgery.trace.HasCharacter := by
  obtain ⟨r,hr⟩ := Path.Homotopic.Quotient.mk_surjective Dual.angularTurn.toPath
  exact from_product R.surgery ⟨r,hr,stokes _ (R.surgery.F.marked_zero r)⟩
end
section
open Calibration LensTower.Cyclic
lemma order_three (hm : (ChiralBand.ConvertibleBySingleSmoothing (ChiralBand.torusKnot 9) (ChiralBand.torusKnot (-9)))) :
    ∃ R : SmoothData, R.surgery.trace.HasCharacter := by
  obtain ⟨R⟩ := smoothData hm
  exact ⟨R,character R⟩
end
end Chiral
namespace Chiral.Cap
section
open CapHomology CapHomology.RealHandle LensTower LensTower.Cyclic GlueCover
def lens : C(L3,L9) := ⟨LensTower.project,quotProject.continuous⟩
variable (T : TwoEnded) {b : T.W} (χ : FundamentalGroup T.W b →* Deck)
def drop : C(Total χ,T.W) := ⟨pr χ,cont_pr χ⟩
def bottom (i : Fin 2) : C(L9,T.W) := (T.A (decide (i = 1))).incoming
lemma liftEnd (hs : Surjective χ) (i : Fin 2) :
    ∃ a : C(L3,Total χ), Cartesian a (bottom T i) lens (drop T χ) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty L9)
  obtain ⟨e,he⟩ := Cyclic.lensRestr χ (HandleChart.charts (T.A false)) hs
    (bottom T i) x ((T.A (decide (i = 1))).endOnto x)
  let a : C(L3,Total χ) := ⟨fun z => (e z).val.2,
    continuous_snd.comp (continuous_subtypeVal.comp e.continuous)⟩
  have fst (z : L3) : (e z).val.1 = lens z := congrFun he z
  refine ⟨a,fun z => ?_,fun v w eq => ?_⟩
  · exact (congrArg (bottom T i) (fst z)).symm.trans (e z).prop
  · let y : Pull (bottom T i) (pr χ) := ⟨(v,w),eq⟩
    refine ⟨e.symm y,⟨?_,?_⟩,?_⟩
    · rw [← fst,e.apply_symm_apply]
    · change (e (e.symm y)).val.2 = _
      rw [e.apply_symm_apply]
    · rintro z ⟨hz,ha⟩
      exact e.injective (by
        rw [e.apply_symm_apply]
        exact Subtype.ext (Prod.ext ((fst z).trans hz) ha))
lemma topCompact [CompactSpace T.W] : CompactSpace (Total χ) :=
  Filling.cptFiniteCover (HandleChart.cyclicCover (T.A false) χ)
    (fun y => Set.finite_coe_iff.mp (Nat.finite_of_card_ne_zero (by rw [Cyclic.degree]; decide)))
lemma topHaus [T2Space T.W] : T2Space (Total χ) := by
  exact LensTower.coverHausdorff (HandleChart.cyclicCover (T.A false) χ)
lemma traceCompact (R : SmoothData) : CompactSpace R.surgery.trace.W :=
  Ordinary.compact R.surgery.F.a
lemma traceHaus (R : SmoothData) : T2Space R.surgery.trace.W := R.surgery.haus
end
section
open LensTower FreePlug GlueCover
def lowRim : C(L9,Lower) := by
  let f : L9 → Lower := Quotient.lift (fun x => FreePlug.π (rim (q3 x))) (by
    intro x y h
    obtain ⟨g,rfl⟩ := (show ∃ g : G, g • y = x from h)
    exact FreePlug.orbit g (q3 y))
  exact ⟨f,covering9.toIsQuotientMap.continuous_iff.mpr
    (FreePlug.π.continuous.comp (rim.continuous.comp covering3.toIsQuotientMap.continuous))⟩
lemma capComm (x : L3) : lowRim (lens x) = FreePlug.π (rim x) := by
  obtain ⟨z,rfl⟩ := covering3.toIsQuotientMap.surjective x
  rfl
lemma capSquare : Cartesian rim lowRim lens FreePlug.π where
  comm := capComm
  fiber x y e := by
    let f : (lens ⁻¹' {x}) → (FreePlug.π ⁻¹' {lowRim x}) :=
      fun z => ⟨rim z.val,(capComm z.val).symm.trans (congrArg lowRim z.prop)⟩
    have hx : card (lens ⁻¹' {x}) = 3 := degree3 x
    have hy := FreePlug.degree (lowRim x)
    have := Nat.finite_of_card_ne_zero (show card (lens ⁻¹' {x}) ≠ 0 by rw [hx]; decide)
    have := Nat.finite_of_card_ne_zero
      (show card (FreePlug.π ⁻¹' {lowRim x}) ≠ 0 by rw [hy]; decide)
    have bij := (Nat.bijective_iff_injective_and_card f).mpr
      ⟨fun _ _ h => Subtype.ext (rim_inj (congrArg Subtype.val h)),hx.trans hy.symm⟩
    obtain ⟨a,h⟩ := bij.surjective ⟨y,e.symm⟩
    have ha := congrArg Subtype.val h
    exact ⟨a.val,⟨a.prop,ha⟩,fun _ hz => rim_inj (hz.2.trans ha.symm)⟩
end
section
open LensTower LensTower.Cyclic FreePlug GlueCover DoubleCyl
variable (R : SmoothData) {b : R.surgery.trace.W}
  (χ : FundamentalGroup R.surgery.trace.W b →* Deck) (hs : Surjective χ)
def ends (i : Fin 2) : C(L3,Total χ) := (liftEnd R.surgery.trace χ hs i).choose
lemma squares : Cartesian (both (ends R χ hs)) (both (bottom R.surgery.trace))
    (two lens) (drop R.surgery.trace χ) :=
  bothCartesian (fun i => (liftEnd R.surgery.trace χ hs i).choose_spec)
abbrev Base := D (both (bottom R.surgery.trace)) (two lowRim)
abbrev Top := D (both (ends R χ hs)) (two rim)
def projection : C(Top R χ hs,Base R) :=
  GlueCover.project (squares R χ hs) capSquare.two
lemma lowerHaus : T2Space Lower := by infer_instance
local instance lowerHaus_loc62 : type_of% @lowerHaus := @lowerHaus
lemma baseCompact : CompactSpace (Base R) := by
  have := traceCompact R
  infer_instance
lemma baseHaus : T2Space (Base R) := by
  have := traceHaus R
  infer_instance
lemma totalCompact : CompactSpace (Top R χ hs) := by
  have := traceCompact R
  have := topCompact R.surgery.trace χ
  infer_instance
lemma totalHaus : T2Space (Top R χ hs) := by
  have := traceHaus R
  have := topHaus R.surgery.trace χ
  infer_instance
lemma covering : IsCoveringMap (projection R χ hs) := by
  have := traceCompact R
  have := traceHaus R
  have := topCompact R.surgery.trace χ
  have := topHaus R.surgery.trace χ
  exact GlueCover.cover (squares R χ hs) capSquare.two
    (HandleChart.cyclicCover (R.surgery.trace.A false) χ) (twoCover FreePlug.covering)
lemma degree (x : Base R) : card (projection R χ hs ⁻¹' {x}) = 3 :=
  GlueCover.degree (squares R χ hs) capSquare.two (Cyclic.degree χ)
    (twoDegree (q := FreePlug.π) FreePlug.degree) x
end
end Chiral.Cap
namespace FreePlug.Van
open DoubleCyl Chiral.Pinch
variable {L L' A A' : Type} [TopologicalSpace L] [TopologicalSpace L']
  [TopologicalSpace A] [TopologicalSpace A'] {g : C(L,A)} {g' : C(L',A')}
  {q : C(L',L)} {r : C(A',A)} (k : g.comp q = r.comp g')
def inducedCone : C(Cone g',Cone g) :=
  desc (pt L') g' (constMap _ (vertex g))
    ⟨right (pt L) g ∘ r,(right_cont _ _).comp r.continuous⟩
    ⟨fun z => mid (pt L) g (q z.1,z.2),
      (mid_cont _ _).comp ((q.continuous.comp continuous_fst).prodMk continuous_snd)⟩
    (by intro l; rw [coe_mk,mid_zero]; rfl)
    (by intro l; have h : g (q l) = r (g' l) := congr_fun k l; simp [h])
@[simp] lemma inducedCone_mid (l : L') (t : I) :
    inducedCone k (mid (pt L') g' (l,t)) = mid (pt L) g (q l,t) := desc_mid _ _ _ _ _ _ _ _
end FreePlug.Van
namespace Chiral.Cap
open LensTower LensTower.Cyclic FreePlug GlueCover Pinch
variable (R : SmoothData) {b : R.surgery.trace.W}
  (χ : FundamentalGroup R.surgery.trace.W b →* Deck) (hs : Surjective χ)
abbrev basePinch (i : Fin 2) : C(Base R,Cone lowRim) :=
  pinch (both (bottom R.surgery.trace)) lowRim i
lemma rim_comm : lowRim.comp lens = FreePlug.π.comp rim :=
  map_ext capSquare.comm
def coneProjection : C(Cone rim,Cone lowRim) := FreePlug.Van.inducedCone rim_comm
end Chiral.Cap
namespace Chiral.Relative
open AlgebraicTopology CapHomology AW
variable {B Y Z : Type} [TopologicalSpace B] [TopologicalSpace Y] [TopologicalSpace Z]
lemma constant_zero (B : Type) [TopologicalSpace B] (p : Y) (n : ℕ) (hn : n ≠ 0) :
    homologyMap (inc (constMap B p)) n = 0 := by
  let a := ofHom (constMap B ())
  let b := ofHom (constMap Unit p)
  have h : homologyMap (singular.map a) n = 0 :=
    (contractibleHomol Q Unit n hn).eq_of_tgt _ _
  change homologyMap (singular.map (a ≫ b)) n = _
  rw [singular.map_comp,homologyMap_comp,h,zero_comp]
lemma push_const_zero (B : Type) [TopologicalSpace B] (p : Y) :
    pushAt 2 (constMap B p) = 0 := by
  rw [pushAt,constant_zero _ _ 2 (by decide)]
  rfl
lemma exists_normalized (φ : Module.Dual ℚ (H2 Y)) (p : Y) :
    ∃ a, Rep a φ ∧ ∀ (B : Type) [TopologicalSpace B],
      (inc (constMap B p)).f 2 ≫ a = 0 := by
  let c := constMap Y p
  obtain ⟨a,ha⟩ := exists_rep φ
  refine ⟨a - (inc c).f 2 ≫ a,?_,?_⟩
  · have hr : Rep ((inc c).f 2 ≫ a) ((pushAt 2 c).dualMap φ) := ha.pull c
    rw [show pushAt 2 c = 0 from push_const_zero _ _] at hr
    intro z
    change a _ - ((inc c).f 2 ≫ a) _ = _
    rw [ha z,hr z]
    simp
  · intro B _
    have h : (inc (constMap B p)).f 2 ≫ (inc c).f 2 =
        (inc (constMap B p)).f 2 := by
      unfold inc
      rw [← comp_f,← singular.map_comp]
      rfl
    rw [comp_sub,← assoc,h,sub_self]
lemma norm_on (f : C(B,Y)) (p : Y) (U : Set B)
    (hf : ∀ x ∈ U, f x = p) {a : (chainOf Y).X 2 ⟶ Q}
    (h : ∀ (X : Type) [TopologicalSpace X], (inc (constMap X p)).f 2 ≫ a = 0) :
    (singular.map (OpenCover.into U)).f 2 ≫ (inc f).f 2 ≫ a = 0 := by
  have he : OpenCover.into U ≫ ofHom f = ofHom (constMap ↥U p) := by
    ext x
    exact hf x x.prop
  unfold inc
  rw [← assoc,← comp_f,← singular.map_comp,he]
  exact h _
lemma cap4_zero (Y : TopCat.{0}) : cap4 (Y := Y) 0 = 0 := by
  simpa using cap4_smul (Y := Y) 0 (0 : (chains Y).X 2 ⟶ Q)
lemma capMap_mixed (t : Q ⟶ (chainOf B).X 4)
    (ht : t ≫ (chainOf B).d 4 3 = 0)
    (f : C(B,Y)) (g : C(B,Z)) (p : Y) (q : Z) (U V : Set B)
    (hf : ∀ x ∈ U, f x = p) (hg : ∀ x ∈ V, g x = q)
    (u : Q ⟶ (chainOf ↥U).X 4) (v : Q ⟶ (chainOf ↥V).X 4)
    (h : t = u ≫ (singular.map (OpenCover.into U)).f 4 +
      v ≫ (singular.map (OpenCover.into V)).f 4)
    (φ : Module.Dual ℚ (H2 Y)) (ψ : Module.Dual ℚ (H2 Z)) :
    (pushAt 2 g).dualMap ψ
      (capMap t ht ((pushAt 2 f).dualMap φ)) = 0 := by
  obtain ⟨a,ha,za⟩ := exists_normalized φ p
  obtain ⟨b,hb,zb⟩ := exists_normalized ψ q
  have hu := norm_on f p U hf za
  have hv := norm_on g q V hg zb
  rw [capMap_eval t ht (ha.pull f) (hb.pull g),h,add_comp,
    assoc u,assoc v,cap4_natural,cap4_natural,hu,cap4_zero,
    zero_comp,comp_zero,zero_add,assoc v,assoc,hv,
    comp_zero,comp_zero]
  rfl
end Chiral.Relative
namespace Chiral.Pinch
open CapHomology
open Chiral.Calibration DoubleCyl
section
section
variable {A B C : Chain} (i : A ⟶ B) (j : A ⟶ C) [Mono i]
lemma joint_zero (hA : IsZero (A.homology 2))
    (b : B.homology 2) (c : C.homology 2)
    (h : homologyMap (pushout.inl i j) 2 b + homologyMap (pushout.inr i j) 2 c = 0) :
    b = 0 ∧ c = 0 := by
  have hm : Mono (homologyMap (biprod.desc (pushout.inl i j) (pushout.inr i j)) 2) :=
    ((glueExact i j).homology_exact₂ 2).mono_g (hA.eq_of_src _ _)
  let a := (biprod.inl : B ⟶ B ⊞ C)
  let d := (biprod.inr : C ⟶ B ⊞ C)
  have he : homologyMap a 2 b + homologyMap d 2 c = 0 := by
    apply (ModuleCat.mono_iff_injective _).mp hm
    rw [map_add,map_zero]
    change (homologyMap a 2 ≫ homologyMap _ 2) b + (homologyMap d 2 ≫ homologyMap _ 2) c = 0
    rw [← homologyMap_comp,← homologyMap_comp]
    simpa only [a,d,biprod.inl_desc,biprod.inr_desc] using h
  constructor
  · have e := congrArg (homologyMap (biprod.fst : B ⊞ C ⟶ B) 2).hom he
    rw [map_add,map_zero] at e
    change (homologyMap a 2 ≫ homologyMap biprod.fst 2) b +
      (homologyMap d 2 ≫ homologyMap biprod.fst 2) c = 0 at e
    rw [← homologyMap_comp,← homologyMap_comp] at e
    unfold a d at e
    rw [biprod.inl_fst,biprod.inr_fst,homologyMap_id,homologyMap_zero] at e
    change b + 0 = 0 at e
    rwa [add_zero] at e
  · have e := congrArg (homologyMap (biprod.snd : B ⊞ C ⟶ C) 2).hom he
    rw [map_add,map_zero] at e
    change (homologyMap a 2 ≫ homologyMap biprod.snd 2) b +
      (homologyMap d 2 ≫ homologyMap biprod.snd 2) c = 0 at e
    rw [← homologyMap_comp,← homologyMap_comp] at e
    unfold a d at e
    rw [biprod.inl_snd,biprod.inr_snd,homologyMap_id,homologyMap_zero] at e
    change 0 + c = 0 at e
    rwa [zero_add] at e
end
variable {X : Type} [TopologicalSpace X] (P T : Set X)
lemma raw_inj (h : Mono (homologyMap (OpenCover.comparison P T) 2))
    (hz : IsZero (H2 ↥(P ∩ T))) : Injective (CapCover.raw P T) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨b,c⟩ e
  have hz' : b = 0 ∧ c = 0 := by
    apply joint_zero (singular.map (OpenCover.left P T)) (singular.map (OpenCover.right P T)) hz
    apply (ModuleCat.mono_iff_injective _).mp h
    rw [map_add,map_zero]
    change (homologyMap (pushout.inl _ _) 2 ≫ homologyMap (OpenCover.comparison P T) 2) b +
      (homologyMap (pushout.inr _ _) 2 ≫ homologyMap (OpenCover.comparison P T) 2) c = 0
    rw [← homologyMap_comp,← homologyMap_comp,OpenCover.comparison,pushout.inl_desc,pushout.inr_desc]
    exact e
  exact Prod.ext hz'.1 hz'.2
end
section
variable {L W A : Type} [TopologicalSpace L] [TopologicalSpace W] [TopologicalSpace A]
  (f : C(L,W)) (g : C(L,A))
def joint : H2 W × H2 A →ₗ[ℚ] H2 (D f g) :=
  (pushAt 2 (leftIn f g)).coprod (pushAt 2 (rightIn f g))
lemma joint_bij (h : EndVanishing (chainOf L)) :
    Bijective (joint f g) := by
  constructor
  · have hm := raw_inj (U f g) (V f g)
      (OpenCover.mono_all _ _ 2 (openU f g) (openV f g) (union f g))
      (h.h₂.of_iso (homologyIso (overlap f g) 2))
    let e := (homologyIso (eU f g) 2).toLinearEquiv.symm.prodCongr
      (homologyIso (eV f g) 2).toLinearEquiv.symm
    have he : joint f g = (CapCover.raw (U f g) (V f g)).comp e.toLinearMap := by
      apply LinearMap.ext
      rintro ⟨x,y⟩
      change _ = pushAt 2 (inclusion (U f g)) (pushAt 2 (sectionU f g) x) +
        pushAt 2 (inclusion (V f g)) (pushAt 2 (sectionV f g) y)
      rw [pushAt_comp,pushAt_comp]
      rfl
    rw [he]
    exact hm.comp e.injective
  · intro x
    obtain ⟨w,a,ha⟩ := split_images f g h.h₁ x
    exact ⟨(w,a),ha⟩
abbrev includeCap := rightIn (pt L) g
lemma includeCap_bij (h : EndVanishing (chainOf L)) :
    Bijective (pushAt 2 (includeCap g)) := by
  have hj := joint_bij (pt L) g h
  have hz : pushAt 2 (leftIn (pt L) g) = 0 := Relative.push_const_zero Unit (vertex g)
  have e (x : H2 Unit) (y : H2 A) :
      joint (pt L) g (x,y) = pushAt 2 (includeCap g) y := by
    rw [joint,LinearMap.coprod_apply,hz,LinearMap.zero_apply,zero_add]
  constructor
  · intro a b hab
    have h' := hj.injective (show joint (pt L) g (0,a) = joint (pt L) g (0,b) by
      rw [e,e,hab])
    exact (Prod.mk.inj h').2
  · intro x
    obtain ⟨⟨s,y⟩,hy⟩ := hj.surjective x
    exact ⟨y,(e s y).symm.trans hy⟩
def includeCapIso (h : EndVanishing (chainOf L)) :
    H2 A ≃ₗ[ℚ] H2 (Cone g) :=
  LinearEquiv.ofBijective _ (includeCap_bij g h)
end
end Chiral.Pinch
namespace Chiral.Cap
open CapHomology FreePlug LensTower DoubleCyl Pinch Relative
def coneIso : H2 (Cone rim) ≃ₗ[ℚ] H2 (Cone lowRim) :=
  (includeCapIso rim Mesh.lens_three).symm.trans
    (upperLower.trans (includeCapIso lowRim Mesh.lens_nine))
lemma coneIso_apply (x : H2 (Cone rim)) :
    coneIso x = pushAt 2 coneProjection x := by
  obtain ⟨y,rfl⟩ := (includeCapIso rim Mesh.lens_three).surjective x
  unfold coneIso
  rw [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,LinearEquiv.trans_apply]
  change pushAt 2 (includeCap lowRim) (pushAt 2 FreePlug.π y) =
    pushAt 2 coneProjection (pushAt 2 (includeCap rim) y)
  rw [pushAt_comp,pushAt_comp]
  rfl
end Chiral.Cap
namespace Chiral.Orient
section
open CapHomology Pinch Relative DoubleCyl GlueCover
section
abbrev Cn (X : Type) [TopologicalSpace X] (n : ℕ) := Q ⟶ (chainOf X).X n
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {n : ℕ}
def send (f : C(X,Y)) (x : Cn X n) : Cn Y n := x ≫ (inc f).f n
def bd (x : Cn X (n+1)) : Cn X n := x ≫ (chainOf X).d (n+1) n
lemma send_comp (f : C(X,Y)) (g : C(Y,Z)) (x : Cn X n) :
    send g (send f x) = send (g.comp f) x := by
  unfold send inc
  rw [assoc,← comp_f,← singular.map_comp]
  rfl
lemma bd_send (f : C(X,Y)) (x : Cn X (n+1)) :
    bd (send f x) = send f (bd x) := by
  unfold bd send
  rw [assoc,(inc f).comm,← assoc]
lemma send_add (f : C(X,Y)) (x y : Cn X n) :
    send f (x + y) = send f x + send f y := by
  unfold send
  rw [add_comp]
lemma send_sub (f : C(X,Y)) (x y : Cn X n) :
    send f (x - y) = send f x - send f y := sub_comp _ _ _
lemma bd_add (x y : Cn X (n+1)) :
    bd (x + y) = bd x + bd y := by
  unfold bd
  rw [add_comp]
lemma bd_sub (x y : Cn X (n+1)) :
    bd (x - y) = bd x - bd y := sub_comp _ _ _
def slice (X : Type) [TopologicalSpace X] (t : I) : C(X,X × I) :=
  ⟨fun x => (x,t),continuous_id.prodMk continuous_const⟩
def sweep (X : Type) [TopologicalSpace X] :
    TopCat.Homotopy (ofHom (slice X 0)) (ofHom (slice X 1)) where
  toFun z := (z.2,z.1)
  map_zero_left _ := rfl
  map_one_left _ := rfl
def collar (z : Cn X 3) : Cn (X × I) 4 :=
  z ≫ ((sweep X).singularChainComplexFunctorObjMap Q).hom 3 4
lemma bd_collar (z : Cn X 3) (hz : bd z = 0) :
    bd (collar z) = send (slice X 0) z - send (slice X 1) z := by
  let H := (sweep X).singularChainComplexFunctorObjMap Q
  have e := H.comm 3
  rw [Homotopy.dNext_succ_chainComplex,Homotopy.prevD_chainComplex] at e
  unfold bd at hz
  unfold send inc collar bd
  rw [e,comp_add,comp_add,← assoc,hz,
    zero_comp,zero_add,add_sub_cancel_right,assoc]
end
section
abbrev H3 (X : Type) [TopologicalSpace X] := homologyOf X 3
variable {L W : Type} [TopologicalSpace L] [TopologicalSpace W]
def seamClass (z : Cn L 3) (hz : bd z = 0) : Q ⟶ H3 L :=
  (chainOf L).liftCycles z 2 (next_nat_succ 2) hz ≫
    (chainOf L).homologyπ 3
lemma seam_eq (z : Cn L 3) (hz : bd z = 0) :
    seamClass z hz = z ≫ classExt L 3 := (classExt_cycle 2 z hz).symm
lemma seam_map (g : C(L,W)) (z : Cn L 3) (hz : bd z = 0) :
    send g z ≫ classExt W 3 = seamClass z hz ≫ homologyMap (inc g) 3 := by
  have h : bd (send g z) = 0 := by rw [bd_send,hz]; simp [send]
  rw [← seam_eq _ h]
  unfold seamClass send
  rw [assoc,homologyπ_naturality,← assoc]
  erw [liftCycles_comp_cyclesMap]
lemma bounds_iff (u : Cn W 3) (hu : bd u = 0) :
    (∃ w : Cn W 4, bd w = u) ↔ seamClass u hu = 0 := by
  let K := chainOf W
  let l := K.liftCycles u 2 (next_nat_succ 2) hu
  constructor
  · rintro ⟨w,hw⟩
    have h : l = w ≫ K.toCycles 4 3 := by
      unfold l
      erw [← cancel_mono (K.iCycles 3),liftCycles_i,assoc,toCycles_i]
      exact hw.symm
    change l ≫ K.homologyπ 3 = 0
    rw [h,assoc,toCycles_comp_homologyπ,comp_zero]
  · intro h
    obtain ⟨A,π,hπ,w,hw⟩ :=
      (K.comp_homologyπ_eq_zero_iff_up_to_refinements 4 3 (ChainComplex.prev ℕ 3) l).mp h
    refine ⟨Projective.factorThru (𝟙 Q) π ≫ w,?_⟩
    change (_ ≫ w) ≫ K.d 4 3 = u
    rw [assoc,← toCycles_i,← assoc w,← hw,← assoc,
      ← assoc,Projective.factorThru_comp,Category.id_comp]
    exact liftCycles_i _ _ _ _ _
variable (f : Fin 2 → C(L,W)) (z : Cn L 3) (hz : bd z = 0)
def endSum := send (f 0) z + send (f 1) z
include hz in
lemma endSum_cycle : bd (endSum f z) = 0 := by
  rw [endSum,bd_add,bd_send,bd_send,hz]
  simp [send]
def Opposite : Prop :=
  seamClass z hz ≫ homologyMap (inc (f 0)) 3 =
    -(seamClass z hz ≫ homologyMap (inc (f 1)) 3)
lemma trace_chain_iff : (∃ w : Cn W 4, bd w = endSum f z) ↔ Opposite f z hz := by
  rw [bounds_iff _ (endSum_cycle f z hz),seam_eq,endSum,add_comp,
    seam_map _ z hz,seam_map _ z hz,Opposite,add_eq_zero_iff_eq_neg]
lemma push4_const (p : W) (u : H4 L) : push4 (constMap L p) u = 0 := by
  rw [push4,constant_zero _ _ 4 (by decide)]
  rfl
end
end
section
open CapHomology
open CapHomology.Cuts CapHomology.SphereCuts
open CapHomology.Mesh (punctureShift)
lemma circle_high (n : ℕ) (hn : n ≠ 0) :
    IsZero (homologyOf S1 (n+1)) := by
  let a := Mesh.circlePole
  have : Fact (finrank ℝ (R 2) = 1 + 1) := ⟨by simp [R]⟩
  have : Finite ZeroSphere := Nat.finite_of_card_ne_zero (by rw [card_two]; decide)
  have : TotallyDisconnectedSpace (TopCat.of ZeroSphere) :=
    inferInstanceAs (TotallyDisconnectedSpace ZeroSphere)
  have z := AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
    V n Q (TopCat.of ZeroSphere) hn
  let e := (overlapChart 1 a).toHomotopyEquiv.trans punctureToZeroSphere
  exact z.of_iso (punctureShift 1 a n hn ≪≫ homologyIso e n)
end
section
open CapHomology LensTower
open CapHomology.SphereCuts
lemma sphere_shift (n : ℕ) (hn : n ≠ 0) :
    Nonempty (homologyOf S3 (n+2) ≅ homologyOf S1 n) := by
  let b := Mesh.twoPole
  let c := Mesh.threePole
  have : Fact (finrank ℝ LensTower.V = 3 + 1) := ⟨dimV⟩
  have : Fact (finrank ℝ (R 3) = 2 + 1) := ⟨by simp [R]⟩
  exact ⟨Mesh.punctureShift 3 c (n+1) (by omega) ≪≫ homologyIso (overlapEquiv 3 c) (n+1) ≪≫
    Mesh.punctureShift 2 b n hn ≪≫ homologyIso (overlapEquiv 2 b) n⟩
lemma sphere_four : IsZero (homologyOf S3 4) :=
  (circle_high 1 one_ne_zero).of_iso (sphere_shift 2 (by decide)).some
lemma sphere_three : AtMost (homologyOf S3 3) 1 := by
  exact Mesh.circleBound.transport (sphere_shift 1 one_ne_zero).some
lemma lens_bound {X G : Type} [TopologicalSpace X] [Group G] [MulAction G S3] [Finite G]
    {p : S3 → X} (hp : IsQuotientCoveringMap p G) : AtMost (H3 X) 1 := by
  have := FreePlug.transfer_epi hp 3
  exact sphere_three.quotient (homologyMap (singular.map (CapHomology.quotientMap hp)) 3)
lemma lens_three : AtMost (homologyOf L3 3) 1 := lens_bound covering3
end
end Chiral.Orient
namespace FreePlug.A2
open CapHomology Chiral.Orient
lemma shell_four : IsZero (homologyOf Shell 4) :=
  (shell_bound (affineEstimate (AtMost.ofZero sphere_four)
    (AtMost.ofZero (circle_high 2 (by decide))))).zero
abbrev sphereDim := finrank ℚ (homologyOf LensTower.S3 3)
lemma affine_three : rankAt X 3 (sphereDim + sphereDim + sphereDim) :=
  affineEstimate ⟨sphere_three.finite,le_rfl⟩ (AtMost.ofZero (circle_high 1 one_ne_zero))
end FreePlug.A2
namespace FreePlug.Detect
open LensTower
abbrev c (p : Shell) := cutoff p.val.2.1
abbrev u (p : Shell) := p.val.1.val 0
abbrev v (p : Shell) := p.val.1.val 1
abbrev z (p : Shell) := p.val.2.2
def first (p : Shell) := u p - (c p : ℂ) * conj (v p)
def weight (p : Shell) := 1 - c p + c p ^ 2 * ‖v p‖ ^ 2
def chosen (r : H) (p : Shell) := root r * A2.cbrt (weight p)
def detector (r : H) (p : Shell) :=
  v p * (z p ^ 2 + chosen r p * z p + chosen r p ^ 2) * root r / 3 + (z p - chosen r p)
lemma weight_eq (p : Shell) (e : first p = 0) : z p ^ 3 = (weight p : ℂ) := by
  have h : z p ^ 3 = 1 - (c p : ℂ) + c p * (u p * v p) := p.prop
  rw [sub_eq_zero.mp e] at h
  rw [h,weight,ofReal_add,ofReal_sub,ofReal_one,
    ofReal_mul,ofReal_pow,← normSq_eq_norm_sq,← mul_conj]
  ring
lemma second_ne (p : Shell) (e : first p = 0) : v p ≠ 0 := by
  intro h
  have k : u p = 0 := by simpa only [first,h,map_zero,mul_zero,sub_zero] using e
  have eq : ‖u p‖ ^ 2 + ‖v p‖ ^ 2 = 1 := (Puncture.sphere_iff _).mp p.val.1.prop
  simp [k,h] at eq
lemma weight_pos (p : Shell) (e : first p = 0) : 0 < weight p := by
  have h : c p ≤ 1 := (cutoff_bounds _).2
  rcases h.eq_or_lt with h|h
  · have := second_ne p e
    rw [weight,h]
    simp [this]
  exact add_pos_of_pos_of_nonneg (sub_pos.mpr h) (by positivity)
lemma detector_ne (r : H) (p : Shell) (e : first p = 0) : detector r p ≠ 0 := by
  have h := weight_pos p e
  have rt := Units.ne_zero r.val.val
  have b : chosen r p ≠ 0 := mul_ne_zero rt (A2.cbrt_ne h)
  unfold detector
  by_cases a : z p = chosen r p
  · rw [a,sub_self,add_zero,show chosen r p ^ 2 + chosen r p * chosen r p +
        chosen r p ^ 2 = 3 * chosen r p ^ 2 by ring]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (second_ne p e)
      (mul_ne_zero (by norm_num) (pow_ne_zero _ b))) rt) (by norm_num)
  have hx : chosen r p ^ 3 = z p ^ 3 := by
    rw [chosen,mul_pow,root_cube,one_mul,A2.cbrt_pow h.le,weight_eq p e]
  have eq : (z p - chosen r p) *
      (z p ^ 2 + chosen r p * z p + chosen r p ^ 2) = 0 := by linear_combination -hx
  rw [(mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr a),mul_zero,zero_mul,zero_div,zero_add]
  exact sub_ne_zero.mpr a
def read (r : H) : C(Shell,A2.P) :=
  ⟨fun p => ⟨!₂[first p,detector r p],by
    intro e
    exact detector_ne r p (congrArg (fun w : V => w 0) e) (congrArg (fun w : V => w 1) e)⟩,by
    apply subtype_mk
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous first
      unfold first c u v
      (have := FreePlug.cutoff_cont; fun_prop)
    · change Continuous (detector r)
      unfold detector chosen weight c z v
      (have := FreePlug.cutoff_cont; have := FreePlug.A2.cbrt_cont; fun_prop)⟩
def unitIn : C(S3,A2.P) :=
  ⟨fun x => ⟨x.val, norm_ne_zero_iff.mp
    ((mem_sphere_zero_iff_norm.mp x.prop).trans_ne one_ne_zero)⟩,by fun_prop⟩
lemma first_inner (i : Fin 3) (x : S3) : first (inner i x) = x.val 0 := by
  simp [first,c,u,inner]
lemma chosen_inner (r : H) (i : Fin 3) (x : S3) : chosen r (inner i x) = root r := by
  simp [chosen,A2.cbrt,weight,c,inner]
lemma own (i : Fin 3) : (read (label i)).comp (inner i) = unitIn := by
  apply map_ext
  intro x
  refine Subtype.ext (A2.veq (first_inner i x) ?_)
  change detector (label i) (inner i x) = x.val 1
  rw [detector,chosen_inner]
  let a := root (label i)
  change x.val 1 * (a ^ 2 + a * a + a ^ 2) * a / 3 + (a - a) = x.val 1
  linear_combination (x.val 1) * root_cube (label i)
def line (a : ℂ) (ha : a ≠ 0) : C(ℂ,A2.P) :=
  ⟨fun t => ⟨!₂[t,a],fun e => ha (congrArg (fun w : V => w 1) e)⟩,by
    apply subtype_mk
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop⟩
def coord : C(S3,ℂ) := ⟨fun x => x.val 0,by fun_prop⟩
lemma other {i j : Fin 3} (h : j ≠ i) :
    (read (label i)).comp (inner j) = (line (root (label j) - root (label i))
      (sub_ne_zero.mpr (root_inj.ne (label.injective.ne h)))).comp coord := by
  have hn := sub_ne_zero.mpr (root_inj.ne (label.injective.ne h))
  have e := A2.Q_factor (label i) (root (label j))
  rw [root_cube,sub_self] at e
  have eq := (mul_eq_zero.mp e).resolve_left hn
  apply map_ext
  intro x
  refine Subtype.ext (A2.veq (first_inner j x) ?_)
  change detector (label i) (inner j x) = root (label j) - root (label i)
  rw [detector,chosen_inner,show z (inner j x) = root (label j) from rfl]
  unfold A2.Q at eq
  rw [eq,mul_zero,zero_mul,zero_div,zero_add]
end FreePlug.Detect
namespace Chiral.Pinch
open DoubleCyl FreePlug LensTower
abbrev shellOuter : C(L3,Cone (seams inner)) := (includeCap (seams inner)).comp outer
abbrev ShellCone := Cone shellOuter
abbrev PlaneCone := Cone (seams face)
def turnLeft : C(Upper,Cone (seams inner)) :=
  desc (seams inner) (seams face) (includeCap (seams inner))
    (constMap _ (vertex (seams inner)))
    ⟨fun z => mid (pt Seams) (seams inner) (z.1,delay (delay (σ z.2))),
      (mid_cont _ _).comp (continuous_fst.prodMk (delay.continuous.comp
        (delay.continuous.comp (unitInterval.continuous_symm.comp continuous_snd))))⟩
    (by intro z; simp [includeCap,rightIn])
    (by intro z; simp [vertex,pt])
def turnRight : C(Upper,PlaneCone) :=
  desc (seams inner) (seams face) (constMap _ (vertex (seams face)))
    (includeCap (seams face))
    ⟨fun z => mid (pt Seams) (seams face) (z.1,delay (delay z.2)),
      (mid_cont _ _).comp (continuous_fst.prodMk
        (delay.continuous.comp (delay.continuous.comp continuous_snd)))⟩
    (by intro z; simp [vertex,pt])
    (by intro z; simp [includeCap,rightIn])
def toShell : C(Cone rim,ShellCone) :=
  desc (pt L3) rim (constMap _ (vertex shellOuter))
    ((includeCap shellOuter).comp turnLeft)
    ⟨mid (pt L3) shellOuter,mid_cont _ _⟩
    (by intro x; rw [coe_mk,mid_zero]; rfl)
    (by intro x; rw [coe_mk,mid_one]; rfl)
def toPlane : C(Cone rim,PlaneCone) :=
  desc (pt L3) rim (constMap _ (vertex (seams face))) turnRight
    (constMap _ (vertex (seams face))) (fun _ => rfl) (fun _ => rfl)
def nestedLevel : C(Cone rim,I) :=
  desc (pt L3) rim (constMap _ 0)
    ⟨level (seams inner) (seams face),level_cont _ _⟩
    (constMap _ 0) (fun _ => rfl) (fun _ => rfl)
lemma delay_twice (t : I) (h : t.val < 3/4) : delay (delay t) = 0 :=
  delay_low (show max 0 (2*t.val-1) < 1/2 from max_lt (by norm_num) (by linarith))
abbrev outerPoint := includeCap shellOuter (vertex (seams inner))
lemma toShell_const (x : Cone rim) (h : 1/4 < (nestedLevel x).val) :
    toShell x = outerPoint := by
  revert h
  apply DoubleCyl.cases (pt L3) rim x
  · intro _ h; change (1:ℝ)/4 < 0 at h; norm_num at h
  · intro y
    change 1/4 < (level (seams inner) (seams face) y).val →
      includeCap shellOuter (turnLeft y) = outerPoint
    apply DoubleCyl.cases (seams inner) (seams face) y
    · intro _ h; change (1:ℝ)/4 < 0 at h; norm_num at h
    · intro _ _; rfl
    · intro z t h
      change 1/4 < t.val.val at h
      have e : (σ t.val).val < 3/4 := by change 1 - t.val.val < 3/4; linarith
      change includeCap shellOuter (mid (pt Seams) (seams inner)
        (z,delay (delay (σ t.val)))) = _
      rw [delay_twice _ e,mid_zero]; rfl
  · intro _ _ h; change (1:ℝ)/4 < 0 at h; norm_num at h
lemma toPlane_const (x : Cone rim) (h : (nestedLevel x).val < 3/4) :
    toPlane x = vertex (seams face) := by
  revert h
  apply DoubleCyl.cases (pt L3) rim x
  · intro _ _; rfl
  · intro y
    change (level (seams inner) (seams face) y).val < 3/4 →
      turnRight y = vertex (seams face)
    apply DoubleCyl.cases (seams inner) (seams face) y
    · intro _ _; rfl
    · intro _ h; change (1:ℝ) < 3/4 at h; norm_num at h
    · intro z t h
      change t.val.val < 3/4 at h
      change mid (pt Seams) (seams face) (z,delay (delay t.val)) = _
      rw [delay_twice _ h,mid_zero]; rfl
  · intro _ _ _; rfl
lemma nested_cover :
    ∃ (U V : Set (Cone rim)) (p : ShellCone) (q : PlaneCone),
      IsOpen U ∧ IsOpen V ∧ U ∪ V = Set.univ ∧
      (∀ x ∈ U, toShell x = p) ∧ (∀ x ∈ V, toPlane x = q) := by
  have hc : Continuous (fun x => (nestedLevel x).val) :=
    continuous_subtypeVal.comp nestedLevel.continuous
  refine ⟨{x | 1/4 < (nestedLevel x).val},{x | (nestedLevel x).val < 3/4},_,_,
    isOpen_lt continuous_const hc,isOpen_lt hc continuous_const,?_,toShell_const,toPlane_const⟩
  rw [Set.eq_univ_iff_forall]
  intro x
  exact (lt_or_ge (1/4) (nestedLevel x).val).imp_right (fun h => by
    change (nestedLevel x).val < 3/4
    linarith)
end Chiral.Pinch
namespace Chiral.Relative
open CapHomology
variable {B Y Z : Type} [TopologicalSpace B] [TopologicalSpace Y] [TopologicalSpace Z]
lemma orthogonal (f : C(B,Y)) (g : C(B,Z)) (p : Y) (q : Z) (U V : Set B)
    (hU : IsOpen U) (hV : IsOpen V) (cov : U ∪ V = Set.univ)
    (hf : ∀ x ∈ U, f x = p) (hg : ∀ x ∈ V, g x = q)
    (a : H4 B) (φ : Module.Dual ℚ (H2 Y)) (ψ : Module.Dual ℚ (H2 Z)) :
    (pushAt 2 g).dualMap ψ
      (capH4 B a ((pushAt 2 f).dualMap φ)) = 0 := by
  obtain ⟨t,ht,rfl⟩ := exists_class4 a
  obtain ⟨u,v,w,hw⟩ := Mesh.Radial.split U V 4 hU hV cov t ht
  let s := u ≫ Mesh.Radial.incl 4 U + v ≫ Mesh.Radial.incl 4 V
  let K := chainOf B
  have eq : w ≫ K.d 5 4 = s - t := hw.symm
  have hs : s ≫ K.d 4 3 = 0 := by
    rw [← sub_add_cancel s t,← eq,add_comp,
      assoc,d_comp_d,comp_zero,ht,zero_add]
  rw [capH4_class4,← capMap_congr s hs t ht w eq]
  exact capMap_mixed s hs f g p q U V hf hg u v rfl φ ψ
end Chiral.Relative
namespace Chiral.Pinch
open CapHomology Relative DoubleCyl GlueCover
variable {L W A : Type} [TopologicalSpace L] [TopologicalSpace W] [TopologicalSpace A]
  (f : C(Fin 2 × L,W)) (g : C(L,A))
lemma separated {i j : Fin 2} (h : i ≠ j) (a : H4 (D f (two g)))
    (φ ψ : Module.Dual ℚ (H2 (Cone g))) :
    (pushAt 2 (pinch f g j)).dualMap ψ
      (capH4 _ a ((pushAt 2 (pinch f g i)).dualMap φ)) = 0 :=
  orthogonal (pinch f g i) (pinch f g j) (vertex g) (vertex g) (off f g i) (off f g j)
    (open_off f g i) (open_off f g j) (off_cover f g i j h)
    (fun _ h => pinch_off f g i h) (fun _ h => pinch_off f g j h) a φ ψ
end Chiral.Pinch
namespace Chiral.Cap.Principal
open LensTower LensTower.Cyclic FreePlug GlueCover DoubleCyl
variable (R : SmoothData) {b : R.surgery.trace.W}
  (χ : FundamentalGroup R.surgery.trace.W b →* Deck) (hs : Surjective χ)
def shift (k : Deck) : C(Total χ,Total χ) where
  toFun x := ⟨x.point,k * x.tag⟩
  continuous_toFun := by
    apply continuous_def.mpr
    intro S hS
    rw [Cyclic.open_iff] at hS ⊢
    intro z hz
    obtain ⟨U,hU,hu,h⟩ := hS ⟨z.point,k*z.tag⟩ hz
    refine ⟨U,hU,hu,?_⟩
    intro y γ hγ
    change (⟨y,k * (z.tag * wt χ (Path.Homotopic.Quotient.mk γ))⟩ : Total χ) ∈ S
    rw [← mul_assoc]
    exact h y γ hγ
lemma shift_one (x : Total χ) : shift R χ 1 x = x := by simp [shift]
lemma shift_mul (k m : Deck) (x : Total χ) :
    shift R χ (k*m) x = shift R χ k (shift R χ m x) := by simp [shift,mul_assoc]
lemma shift_cancel (x : Total χ) {k m : Deck} (e : shift R χ k x = shift R χ m x) :
    k = m := mul_right_cancel (congrArg Total.tag e)
lemma edge (i : Fin 2) :
    Cartesian (ends R χ hs i) (bottom R.surgery.trace i) lens (drop R.surgery.trace χ) :=
  (liftEnd R.surgery.trace χ hs i).choose_spec
lemma lensChoice (i : Fin 2) (k : Deck) :
    ∃ c : LensTower.C, ∀ z : L3, ends R χ hs i (c • z) = shift R χ k (ends R χ hs i z) := by
  let e := ends R χ hs i
  let z := arbitrary L3
  obtain ⟨w,⟨h₁,h₂⟩,_⟩ := (edge R χ hs i).fiber (lens z) (shift R χ k (e z))
    ((edge R χ hs i).comm z)
  obtain ⟨c,hc⟩ := lensCover.apply_eq_iff_mem_orbit.mp h₁
  refine ⟨c,?_⟩
  have h : (fun x : L3 => e (c • x)) = (fun x : L3 => shift R χ k (e x)) := by
    apply (HandleChart.cyclicCover (R.surgery.trace.A false) χ).eq_of_comp_eq
      (e.continuous.comp (continuous_const_smul c)) ((shift R χ k).continuous.comp e.continuous)
      _ z ((congrArg e hc).trans h₂)
    funext x
    change drop R.surgery.trace χ (ends R χ hs i (c • x)) = drop R.surgery.trace χ (ends R χ hs i x)
    rw [← (edge R χ hs i).comm,← (edge R χ hs i).comm]
    exact congrArg (bottom R.surgery.trace i) (lensCover.map_smul c)
  exact congrFun h
lemma plugChoice (c : LensTower.C) :
    ∃ h : H, ∀ z : L3, rim (c • z) = h • rim z := by
  have hp : IsQuotientCoveringMap FreePlug.π H := quotCover inner_map face_map
  have same (z : L3) : FreePlug.π (rim (c • z)) = FreePlug.π (rim z) := by
    rw [← capComm,← capComm]
    exact congrArg lowRim (lensCover.map_smul c)
  let z := arbitrary L3
  obtain ⟨h,hh⟩ := hp.apply_eq_iff_mem_orbit.mp (same z)
  refine ⟨h,?_⟩
  have he : (fun x : L3 => rim (c • x)) = (fun x : L3 => h • rim x) := by
    apply hp.isCoveringMap.eq_of_comp_eq
      (rim.continuous.comp (continuous_const_smul c)) (rim.continuous.const_smul h) _ z hh.symm
    funext x
    exact (same x).trans (hp.map_smul h).symm
  exact congrFun he
lemma lensUnique (i : Fin 2) (c d : LensTower.C)
    (h : ∀ z : L3, ends R χ hs i (c • z) = ends R χ hs i (d • z)) : c = d := by
  let z := arbitrary L3
  have hc : lens (c • z) = lens z := lensCover.map_smul c
  have hd : lens (d • z) = lens z := lensCover.map_smul d
  exact right_cancel c d z
    (((edge R χ hs i).fiber (lens z) (ends R χ hs i (d • z))
      ((congrArg (bottom R.surgery.trace i) hd.symm).trans ((edge R χ hs i).comm _))).unique
       ⟨hc,h z⟩ ⟨hd,rfl⟩)
def seamHom (i : Fin 2) : Deck →* LensTower.C where
  toFun k := (lensChoice R χ hs i k).choose
  map_one' := by
    apply lensUnique R χ hs i
    intro z
    rw [(lensChoice R χ hs i 1).choose_spec,one_smul,shift_one]
  map_mul' k m := by
    apply lensUnique R χ hs i
    intro z
    rw [mul_smul,(lensChoice R χ hs i (k*m)).choose_spec,
      (lensChoice R χ hs i k).choose_spec,(lensChoice R χ hs i m).choose_spec,shift_mul]
lemma end_shift (i : Fin 2) (k : Deck) (z : L3) :
    ends R χ hs i (seamHom R χ hs i k • z) = shift R χ k (ends R χ hs i z) :=
  (lensChoice R χ hs i k).choose_spec z
lemma seam_inj (i : Fin 2) : Injective (seamHom R χ hs i) := by
  intro k m h
  let z := arbitrary L3
  apply shift_cancel R χ (ends R χ hs i z)
  rw [← end_shift,← end_shift,h]
def plugHom (i : Fin 2) : Deck →* H where
  toFun k := (plugChoice (seamHom R χ hs i k)).choose
  map_one' := by
    let z := arbitrary L3
    apply right_cancel _ _ (rim z)
    rw [← (plugChoice _).choose_spec,map_one,one_smul,one_smul]
  map_mul' k m := by
    let z := arbitrary L3
    apply right_cancel _ _ (rim z)
    rw [mul_smul,← (plugChoice _).choose_spec,← (plugChoice _).choose_spec,
      ← (plugChoice _).choose_spec,map_mul,mul_smul]
lemma rim_shift (i : Fin 2) (k : Deck) (z : L3) :
    rim (seamHom R χ hs i k • z) = plugHom R χ hs i k • rim z :=
  (plugChoice _).choose_spec z
lemma plug_inj (i : Fin 2) : Injective (plugHom R χ hs i) := by
  intro k m h
  let z := arbitrary L3
  apply seam_inj R χ hs i
  apply right_cancel _ _ z
  apply rim_inj
  rw [rim_shift,rim_shift,h]
section
variable {K X : Type} [Group K] [TopologicalSpace X] [MulAction K X] [ContinuousConstSMul K X]
  (a : Fin 2 → Deck →* K)
def patch (k : Deck) : C(Fin 2 × X,Fin 2 × X) :=
  ⟨fun z => (z.1,a z.1 k • z.2),continuous_prod_of_discrete_left.mpr
    fun i => continuous_const.prodMk (continuous_const_smul (a i k))⟩
lemma patch_one (x : Fin 2 × X) : patch a 1 x = x := by simp [patch]
lemma patch_mul (k m : Deck) (x : Fin 2 × X) :
    patch a (k*m) x = patch a k (patch a m x) := by simp [patch,mul_smul]
lemma patch_free [IsCancelSMul K X] (hi : ∀ i, Injective (a i)) (x : Fin 2 × X)
    {k m : Deck} (h : patch a k x = patch a m x) : k = m :=
  hi x.1 (right_cancel _ _ x.2 (congrArg Prod.snd h))
end
abbrev traceSide := both (ends R χ hs)
abbrev capSide := two rim
def step (k : Deck) : C(Top R χ hs, Top R χ hs) :=
  desc (traceSide R χ hs) capSide
    ⟨left _ _ ∘ shift R χ k,(left_cont _ _).comp (shift R χ k).continuous⟩
    ⟨right _ _ ∘ patch (plugHom R χ hs) k,
      (right_cont _ _).comp (patch (plugHom R χ hs) k).continuous⟩
    ⟨fun z => mid _ _ (patch (seamHom R χ hs) k z.1,z.2),
      (mid_cont _ _).comp (((patch (seamHom R χ hs) k).continuous.comp continuous_fst).prodMk
        continuous_snd)⟩
    (by rintro ⟨i,z⟩; simp only [coe_mk,mid_zero]; exact congrArg (left _ _) (end_shift R χ hs i k z))
    (by rintro ⟨i,z⟩; simp only [coe_mk,mid_one]
        exact congrArg (right _ _) (congrArg (Prod.mk i) (rim_shift R χ hs i k z)))
lemma step_left (k : Deck) (w : Total χ) :
    step R χ hs k (left _ _ w) = left _ _ (shift R χ k w) := rfl
lemma step_right (k : Deck) (y : Fin 2 × Upper) :
    step R χ hs k (right _ _ y) = right _ _ (patch (plugHom R χ hs) k y) := rfl
lemma step_center (k : Deck) (z : Fin 2 × L3) (t : J) :
    step R χ hs k (center _ _ z t) = center _ _ (patch (seamHom R χ hs) k z) t := by
  rw [← mid_center]
  unfold step
  rw [desc_mid]
  exact mid_center _ _ _ _
lemma step_one (x : Top R χ hs) : step R χ hs 1 x = x := by
  apply DoubleCyl.cases _ _ x
  · intro w; rw [step_left,shift_one]
  · intro y; rw [step_right,patch_one]
  · intro z t; rw [step_center,patch_one]
lemma step_mul (k m : Deck) (x : Top R χ hs) :
    step R χ hs (k*m) x = step R χ hs k (step R χ hs m x) := by
  apply DoubleCyl.cases _ _ x
  · intro w; rw [step_left,step_left,step_left,shift_mul]
  · intro y; rw [step_right,step_right,step_right,patch_mul]
  · intro z t; rw [step_center,step_center,step_center,patch_mul]
lemma step_free (x : Top R χ hs) {k m : Deck}
    (e : step R χ hs k x = step R χ hs m x) : k = m := by
  revert e
  apply DoubleCyl.cases _ _ x
  · intro w h
    exact shift_cancel R χ w (Sum.inl.inj h)
  · intro y h
    exact patch_free _ (plug_inj R χ hs) y (Sum.inl.inj (Sum.inr.inj h))
  · intro z t h
    rw [step_center,step_center] at h
    exact patch_free _ (seam_inj R χ hs) z
      (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h))).1
lemma step_preserves (k : Deck) (x : Top R χ hs) :
    projection R χ hs (step R χ hs k x) = projection R χ hs x := by
  unfold projection
  apply DoubleCyl.cases _ _ x
  · intro w; rfl
  · rintro ⟨i,a⟩
    rw [step_right,project_right,project_right]
    exact congrArg (right _ _) (congrArg (Prod.mk i)
      (quot_smul H (seams inner) (seams face) (plugHom R χ hs i k) a))
  · rintro ⟨i,z⟩ t
    rw [step_center,project_center,project_center]
    exact congrArg (fun l => center _ _ (i,l) t)
      (show lens (seamHom R χ hs i k • z) = lens z from lensCover.map_smul _)
lemma cardDeck : card Deck = 3 := Nat.card_zmod 3
def generator : Deck := Multiplicative.ofAdd (1 : ZMod 3)
lemma generator_ne : generator ≠ 1 := by
  change (1 : ZMod 3) ≠ 0
  exact one_ne_zero
lemma onto : Surjective (projection R χ hs) := by
  intro x
  have h : card (projection R χ hs ⁻¹' {x}) ≠ 0 := by rw [Cap.degree]; decide
  obtain ⟨z,hz⟩ := Nat.card_pos_iff.mp (Nat.pos_of_ne_zero h) |>.1
  exact ⟨z,hz⟩
lemma fiber (x y : Top R χ hs) :
    projection R χ hs x = projection R χ hs y ↔ ∃ k, step R χ hs k y = x := by
  refine ⟨fun eq => ?_,by rintro ⟨k,rfl⟩; exact step_preserves R χ hs k y⟩
  let F := ↥(projection R χ hs ⁻¹' {projection R χ hs y})
  let f : Deck → F := fun k => ⟨step R χ hs k y,step_preserves R χ hs k y⟩
  have h : card F = 3 := Cap.degree R χ hs _
  have : Finite F := Nat.finite_of_card_ne_zero (by rw [h]; decide)
  have hf := (Nat.bijective_iff_injective_and_card f).mpr
    ⟨fun _ _ e => step_free R χ hs y (congrArg Subtype.val e),cardDeck.trans h.symm⟩
  obtain ⟨k,he⟩ := hf.surjective ⟨x,eq⟩
  exact ⟨k,congrArg Subtype.val he⟩
abbrev action : MulAction Deck (Top R χ hs) where
  smul k := step R χ hs k
  one_smul := step_one R χ hs
  mul_smul := step_mul R χ hs
lemma principal :
    letI := action R χ hs
    IsQuotientCoveringMap (projection R χ hs) Deck := by
  let _ := action R χ hs
  have := totalCompact R χ hs
  have := totalHaus R χ hs
  have : IsCancelSMul Deck (Top R χ hs) := ⟨fun _ _ x h => step_free R χ hs x h⟩
  have : ContinuousConstSMul Deck (Top R χ hs) := ⟨fun k => (step R χ hs k).continuous⟩
  exact ((Cap.covering R χ hs).isQuotientMap
    (onto R χ hs)).isQuotientCoveringMap_of_properlyDiscontinuousSMul (fiber R χ hs _ _)
end Chiral.Cap.Principal
namespace Chiral
namespace Relative
open CapHomology
lemma push4_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (p : C(X,Y)) (q : C(Y,Z)) (x : H4 X) :
    push4 q (push4 p x) = push4 (q.comp p) x := by
  exact pushAt_comp p q x
lemma capH4_degree {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p : C(X,Y)) (x : H4 X) (y : H4 Y) (d : ℚ) (h : push4 p x = d • y)
    (φ ψ : Module.Dual ℚ (H2 Y)) :
    (pushAt 2 p).dualMap ψ
        (capH4 X x ((pushAt 2 p).dualMap φ)) =
      d * ψ (capH4 Y y φ) := by
  rw [← capH4_push_eval,h,map_smul,LinearMap.smul_apply,map_smul,smul_eq_mul]
end Relative
namespace Cap
open LensTower LensTower.Cyclic FreePlug Pinch Relative
open CapHomology hiding Deck
variable (R : SmoothData) {b : R.surgery.trace.W}
  (χ : FundamentalGroup R.surgery.trace.W b →* Deck) (hs : Surjective χ)
def transferChains : chainOf (Base R) ⟶ chainOf (Top R χ hs) :=
  letI := Principal.action R χ hs
  (3 : ℚ) • (quotDeck (Principal.principal R χ hs)).transfer
lemma transferChains_projection :
    transferChains R χ hs ≫ inc (projection R χ hs) =
      (3 : ℚ) • 𝟙 (chainOf (Base R)) := by
  let _ := Principal.action R χ hs
  let d := quotDeck (Principal.principal R χ hs)
  have he := d.transfer_projection
  unfold transferChains
  erw [smul_comp,he]
  rfl
def transfer4 : H4 (Base R) →ₗ[ℚ] H4 (Top R χ hs) :=
  (homologyMap (transferChains R χ hs) 4).hom
lemma push4_transfer4 (u : H4 (Base R)) :
    push4 (projection R χ hs) (transfer4 R χ hs u) = (3 : ℚ) • u := by
  change (homologyMap (transferChains R χ hs) 4 ≫
    homologyMap (inc (projection R χ hs)) 4).hom u = _
  rw [← homologyMap_comp,transferChains_projection]
  change ((homologyFunctor CapHomology.V (.down ℕ) 4).map _).hom u = _
  erw [Functor.map_smul,(homologyFunctor CapHomology.V (.down ℕ) 4).map_id]
  rfl
end Cap
end Chiral
namespace Chiral.Cap
section
open LensTower LensTower.Cyclic FreePlug GlueCover DoubleCyl
variable (R : SmoothData) {b : R.surgery.trace.W}
  (χ : FundamentalGroup R.surgery.trace.W b →* Deck) (hs : Surjective χ)
abbrev Model := EuclideanSpace ℝ (Fin 4)
abbrev liftCharts {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace Model Y] {f : X → Y} (hf : IsLocalHomeomorph f) : ChartedSpace Model X :=
  letI : ChartedSpace Y X := {
    atlas := Set.univ
    chartAt := fun x => (hf.localInverseAt x).symm
    mem_chart_source := fun _ => hf.self_mem_localInverseAt_target
    chart_mem_atlas := fun _ => Set.mem_univ _ }
  ChartedSpace.comp Model Y X
end
section
open CapHomology LensTower LensTower.Cyclic FreePlug GlueCover DoubleCyl Module
open Calibration
lemma twice {A : Type} [TopologicalSpace A] (h : AtMost (H2 A) 3) :
    AtMost (H2 (Fin 2 × A)) 6 := by
  have := h.finite
  refine ⟨Module.Finite.equiv (splitTwo A).symm,?_⟩
  rw [(splitTwo A).finrank_eq,finrank_prod]
  exact Nat.add_le_add h.rank h.rank
variable (R : SmoothData) {b : R.surgery.trace.W}
  (χ : FundamentalGroup R.surgery.trace.W b →* Deck) (hs : Surjective χ)
lemma spaces (h : AtMost (H2 Upper) 3) :
    AtMost (H2 (Base R)) 7 ∧ AtMost (H2 (Top R χ hs)) 9 := by
  have := Cyclic.pathConnected χ hs
  obtain ⟨d,u⟩ := (R.surgery.trace.A false).rankBounds
    (HandleChart.cyclicCover (R.surgery.trace.A false) χ) (Cyclic.degree χ)
  exact ⟨DoubleCyl.bound _ _ (CapCover.copies 2 1 Mesh.lens_nine.h₁) d
    (twice (lowerBound h)), DoubleCyl.bound _ _ (CapCover.copies 2 1 Mesh.lens_three.h₁)
      u (twice h)⟩
end
end Chiral.Cap
namespace Chiral
open Module
open CapHomology LensTower LensTower.Cyclic FreePlug Calibration Relative
namespace Cap
variable (R : SmoothData) {b : R.surgery.trace.W}
  (χ : FundamentalGroup R.surgery.trace.W b →* Deck) (hs : Surjective χ)
lemma capped_ranks :
    AtMost (H2 (Base R)) 7 ∧ AtMost (H2 (Top R χ hs)) 9 :=
  spaces R χ hs FreePlug.plug_bounds.1
end Cap
end Chiral
namespace Chiral.Cap
open LensTower LensTower.Cyclic FreePlug Pinch Relative
open CapHomology hiding Deck
def coneDescend : Module.Dual ℚ (H2 (Cone rim)) →ₗ[ℚ] Module.Dual ℚ (H2 (Cone lowRim)) :=
  coneIso.symm.toLinearMap.dualMap
lemma pull_coneDescend (φ : Module.Dual ℚ (H2 (Cone rim))) :
    (pushAt 2 coneProjection).dualMap (coneDescend φ) = φ := by
  apply LinearMap.ext
  intro x
  change φ (coneIso.symm (pushAt 2 coneProjection x)) = φ x
  rw [← coneIso_apply,coneIso.symm_apply_apply]
end Chiral.Cap
namespace Chiral.Pinch
open DoubleCyl FreePlug LensTower
variable {L A : Type} [TopologicalSpace L] [TopologicalSpace A]
  (g : C(L,A)) (r : C(A,A)) (s : C(L,L)) (comm : ∀ x, r (g x) = g (s x))
def rotateCone (comm : ∀ x, r (g x) = g (s x)) : C(Cone g,Cone g) :=
  desc (pt L) g (constMap _ (vertex g)) ((includeCap g).comp r)
    ⟨fun z => mid (pt L) g (s z.1,z.2),
      (mid_cont _ _).comp ((s.continuous.comp continuous_fst).prodMk continuous_snd)⟩
    (by intro l; rw [coe_mk,mid_zero]; rfl)
    (by intro l; rw [coe_mk,mid_one,ContinuousMap.comp_apply,comm]; rfl)
lemma rotate_center (l : L) (t : J) :
    rotateCone g r s comm (center (pt L) g l t) = center (pt L) g (s l) t := by
  rw [← mid_center,rotateCone,desc_mid,coe_mk,mid_center]
lemma rotate_cube (hin : Injective g) (hr : ∀ x, r (r (r x)) = x)
    (x : Cone g) :
    rotateCone g r s comm (rotateCone g r s comm (rotateCone g r s comm x)) = x := by
  apply DoubleCyl.cases (pt L) g x
  · rintro ⟨⟩; rfl
  · intro a
    exact congrArg (includeCap g) (hr a)
  · intro l t
    have h : s (s (s l)) = l := by
      apply hin
      rw [← comm,← comm,← comm,hr]
    rw [rotate_center,rotate_center,rotate_center,h]
lemma restr_rotation (hg : IsEmbedding g) (h : ∀ x, r (g x) ∈ Set.range g) :
    ∃ v : C(L,L), ∀ x, r (g x) = g (v x) := by
  choose v hv using h
  have c : Continuous v := by
    rw [hg.continuous_iff]
    convert r.continuous.comp g.continuous using 1
    exact funext hv
  exact ⟨⟨v,c⟩,fun x => (hv x).symm⟩
def sheet (h : H) : C(Shell,Shell) :=
  ⟨fun p => ⟨(p.val.1,p.val.2.1,root h * p.val.2.2),by
    change (root h * p.val.2.2)^3 = rhs p.val.1 p.val.2.1
    rw [mul_pow,root_cube,one_mul,p.prop]⟩,by fun_prop⟩
lemma sheet_cube (h : H) (x : Shell) : sheet h (sheet h (sheet h x)) = x := by
  refine Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_))
  change root h * (root h * (root h * x.val.2.2)) = x.val.2.2
  rw [← mul_assoc,← mul_assoc,← sq,← pow_succ,root_cube,one_mul]
lemma innerEmbeddingAll : IsEmbedding (seams inner) := by
  refine ((seams inner).continuous.isClosedEmbedding ?_).isEmbedding
  rintro ⟨i,x⟩ ⟨j,y⟩ he
  exact Prod.ext ((inner_eq_iff i j x y).mp he).1 ((inner_eq_iff i j x y).mp he).2
lemma inner_res (h : H) :
    ∃ v : C(Seams,Seams), ∀ x, sheet h (seams inner x) = seams inner (v x) := by
  apply restr_rotation _ _ innerEmbeddingAll
  intro x
  obtain ⟨i,y,e⟩ := (mem_inner_iff (sheet h (seams inner x))).mpr rfl
  exact ⟨(i,y),e⟩
lemma outer_res (h : H) : ∃ v : C(L3,L3), ∀ x, sheet h (outer x) = outer (v x) := by
  apply restr_rotation _ _ outerEmbedding.isEmbedding
  intro x
  apply (mem_outer_iff _).mpr
  exact (mem_outer_iff (outer x)).mp ⟨x,rfl⟩
def innerRot (h : H) : C(Cone (seams inner),Cone (seams inner)) :=
  rotateCone (seams inner) (sheet h) _ (inner_res h).choose_spec
lemma outer_comm (h : H) (x : L3) :
    innerRot h (shellOuter x) = shellOuter ((outer_res h).choose x) :=
  congrArg (includeCap (seams inner)) ((outer_res h).choose_spec x)
def spinCone (h : H) : C(ShellCone,ShellCone) :=
  rotateCone shellOuter (innerRot h) _ (outer_comm h)
lemma spinCone_cube (h : H) (x : ShellCone) :
    spinCone h (spinCone h (spinCone h x)) = x := by
  apply rotate_cube
  · intro x y e
    apply outer_inj
    change Sum.inr (Sum.inl (outer x) : Shell ⊕ Seams × J) =
      (Sum.inr (Sum.inl (outer y)) : Unit ⊕ Shell ⊕ Seams × J) at e
    exact Sum.inl.inj (Sum.inr.inj e)
  · exact rotate_cube _ _ _ _ innerEmbeddingAll.injective (sheet_cube h)
def sheetIn : C(Shell,ShellCone) := (includeCap shellOuter).comp (includeCap (seams inner))
lemma spin_sheet (h : H) (x : Shell) : spinCone h (sheetIn x) = sheetIn (sheet h x) := rfl
open CapHomology Relative
abbrev spinDual (h : H) := (pushAt 2 (spinCone h)).dualMap
end Chiral.Pinch
namespace FreePlug.Surfaces
open LensTower
lemma three {u v w : ℂ} (h : u + v + w = 0)
    (s : ‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2 = 5) : ‖u‖ ^ 2 ≤ 10 / (3 : ℝ) := by
  have en : u = -(v+w) := eq_neg_of_add_eq_zero_left (by rw [← add_assoc,h])
  have e : ‖u‖ ≤ ‖v‖ + ‖w‖ := by rw [en,norm_neg]; exact norm_add_le _ _
  have a := pow_le_pow_left₀ (norm_nonneg _) e 2
  nlinarith [sq_nonneg (‖v‖ - ‖w‖)]
lemma line_bound (x : F) (h : ∑ i, x i = 0)
    (s : ∑ i, ‖x i‖ ^ 2 = 5) (i : Fin 3) : ‖x i‖ ^ 2 ≤ 10 / (3 : ℝ) := by
  rw [Fin.sum_univ_three] at h s
  fin_cases i
  · exact three h s
  · exact three (u := x 1) (v := x 0) (w := x 2) (by rw [add_comm _ (x 0)]; exact h) (by linarith)
  · exact three (u := x 2) (v := x 0) (w := x 1) (by rw [add_assoc,add_comm]; exact h) (by linarith)
def lineRep (x : F) (h : ∑ i, x i = 0) (s : ∑ i, ‖x i‖ ^ 2 = 5) : Frame :=
  ⟨x,(frame_iff x).mpr ⟨fun i => by nlinarith [line_bound x h s i],s⟩⟩
end FreePlug.Surfaces
namespace Chiral.Pinch
section
open DoubleCyl FreePlug LensTower
def CP2 := Projectivization ℂ F
abbrev Punctured := {v : F // v ≠ 0}
def project : Punctured → CP2 := Projectivization.mk' ℂ
instance : TopologicalSpace CP2 := TopologicalSpace.coinduced project inferInstance
lemma project_quot : IsQuotientMap project := by
  refine ⟨⟨rfl⟩,?_⟩
  intro x
  change Projectivization ℂ F at x
  exact ⟨⟨x.rep,x.rep_ne_zero⟩,Projectivization.mk_rep x⟩
lemma frame_ne_zero (v : Frame) : v.val ≠ 0 := by
  intro h
  have e := ((frame_iff _).mp v.prop).2
  simp [h] at e
def coordinates (v : Frame) : Punctured := ⟨v.val,frame_ne_zero v⟩
def planeIn : C(Plane,CP2) := by
  let f : Plane → CP2 := Quotient.lift (fun v => project (coordinates v)) (by
    intro v w h
    obtain ⟨z,hz⟩ := (qeq v w).mp (Quotient.sound h)
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨z.val,congrArg Subtype.val hz⟩)
  refine ⟨f,FreePlug.quotient.continuous_iff.mpr ?_⟩
  exact project_quot.continuous.comp (continuous_subtypeVal.subtype_mk _ :
    Continuous coordinates)
end
section
open DoubleCyl FreePlug FreePlug.Surfaces LensTower Metric
lemma planeIn_inj : Injective planeIn := by
  intro x y h
  obtain ⟨v,rfl⟩ := FreePlug.quotient.surjective x
  obtain ⟨w,rfl⟩ := FreePlug.quotient.surjective y
  obtain ⟨z,hz⟩ := (Projectivization.mk_eq_mk_iff' ℂ v.val w.val
    (frame_ne_zero v) (frame_ne_zero w)).mp h
  have hv := ((frame_iff _).mp v.prop).2
  have hw := ((frame_iff _).mp w.prop).2
  rw [← hz] at hv
  simp only [Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,← Finset.mul_sum,hw] at hv
  have hu : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
  exact (qeq v w).mpr ⟨⟨z,mem_sphere_zero_iff_norm.mpr hu⟩,Subtype.ext hz⟩
end
end Chiral.Pinch
namespace Chiral.LocalForm
open Pinch Relative FreePlug LensTower
open CapHomology hiding Deck
open Calibration
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
abbrev Dual (X : Type) [TopologicalSpace X] := Module.Dual ℚ (H2 X)
abbrev pull (f : C(X,Y)) := (pushAt 2 f).dualMap
def sqr (c : H4 X) (a : Dual X) := a (capH4 X c a)
lemma pull_sqr (f : C(X,Y)) (c : H4 X) (a : Dual Y) :
    sqr c (pull f a) = sqr (push4 f c) a :=
  (capH4_push_eval f c a a).symm
lemma add_sqr (c : H4 X) (a b : Dual X)
    (h : a (capH4 X c b) = 0) (k : b (capH4 X c a) = 0) :
    sqr c (a+b) = sqr c a + sqr c b := by
  simp [sqr,map_add,h,k]
lemma smul_sqr (c : H4 X) (x : ℚ) (a : Dual X) :
    sqr c (x • a) = x^2 * sqr c a := by
  simp only [sqr,map_smul,LinearMap.smul_apply,smul_eq_mul]
  ring
variable (h : H) (a : Dual ShellCone)
variable (b : Dual CP2)
lemma separate (c : H4 (Cone rim)) (f : Dual ShellCone) (g : Dual PlaneCone) :
    sqr c (pull toShell f + pull toPlane g) =
      sqr (push4 toShell c) f + sqr (push4 toPlane c) g := by
  obtain ⟨U,V,p,q,hU,hV,cov,hp,hq⟩ := nested_cover
  rw [← pull_sqr,← pull_sqr]
  exact add_sqr _ _ _
    (orthogonal toPlane toShell q p V U hV hU (by rw [Set.union_comm,cov]) hq hp c g f)
    (orthogonal toShell toPlane p q U V hU hV cov hp hq c f g)
end Chiral.LocalForm
namespace Chiral.Pinch
open CapHomology Relative
open DoubleCyl
variable {L A : Type} [TopologicalSpace L] [TopologicalSpace A] (g : C(L,A))
lemma overlap_inc :
    OpenCover.right (U (pt L) g) (DoubleCyl.V (pt L) g) ≫ ofHom (rV (pt L) g) =
      ofHom (rO (pt L) g) ≫ ofHom g := by
  apply TopCat.hom_ext
  apply map_ext
  intro x
  obtain ⟨⟨l,t⟩,rfl⟩ := (band (pt L) g).symm.surjective x
  rfl
lemma boundary_mono (hz : IsZero (H4 A)) :
    ∃ d : H4 (Cone g) ⟶ homologyOf L 3,
      Mono d ∧ d ≫ homologyMap (singular.map (ofHom g)) 3 = 0 := by
  let s := U (pt L) g
  let t := DoubleCyl.V (pt L) g
  let i := singular.map (OpenCover.left s t)
  let j := singular.map (OpenCover.right s t)
  let e := glueExact i j
  have z := sumZero 4 ((contractibleHomol Q Unit 4 (by decide)).of_iso (homologyIso (eU (pt L) g) 4))
    (hz.of_iso (homologyIso (eV (pt L) g) 4))
  let δ : (OpenCover.small s t).homology 4 ⟶ homologyOf ↥(s ∩ t) 3 :=
    e.δ 4 3 rfl
  have hδ : Mono δ := e.mono_δ 4 3 rfl z
  have := OpenCover.quasi_cmp s t (openU _ _) (openV _ _) (union _ _)
  let a := isoOfQuasiIsoAt (OpenCover.comparison s t) 4
  let b := homologyIso (overlap (pt L) g) 3
  have ej : δ ≫ homologyMap j 3 = 0 := by
    have k := congrArg (fun y => y ≫ homologyMap (-biprod.snd :
      (chainOf ↥s ⊞ chainOf ↥t) ⟶ _) 3) (e.δ_comp 4 3 rfl)
    change (δ ≫ homologyMap (biprod.lift i (-j)) 3) ≫ _ = _ at k
    erw [assoc,← homologyMap_comp,comp_neg,biprod.lift_snd,
      neg_neg,zero_comp] at k
    exact k
  refine ⟨a.inv ≫ δ ≫ b.hom,by infer_instance,?_⟩
  have eq : b.hom ≫ homologyMap (singular.map (ofHom g)) 3 =
      homologyMap j 3 ≫ homologyMap (singular.map (ofHom (rV (pt L) g))) 3 := by
    change homologyMap (singular.map (ofHom (rO (pt L) g))) 3 ≫ _ = _
    unfold j s t
    rw [← homologyMap_comp,← homologyMap_comp,← singular.map_comp,← singular.map_comp,
      overlap_inc]
  erw [assoc,assoc,eq,← assoc (δ),ej,
    zero_comp,comp_zero]
end Chiral.Pinch
namespace FreePlug.Detect
open LensTower
section
open CapHomology
open Chiral.Relative
def back : C(A2.P,S3) :=
  ⟨fun y => ⟨‖y.val‖⁻¹ • y.val,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,norm_inv,norm_eq_abs,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr y.prop)])⟩,
   subtype_mk ((continuous_subtypeVal.norm.inv₀
    (fun y : A2.P => norm_ne_zero_iff.mpr y.prop)).smul continuous_subtypeVal) _⟩
lemma back_own (i : Fin 3) :
    (back.comp (read (label i))).comp (inner i) = idMap S3 := by
  rw [ContinuousMap.comp_assoc,own]
  apply map_ext
  intro x
  exact Subtype.ext (show ‖x.val‖⁻¹ • x.val = x.val by
    rw [mem_sphere_zero_iff_norm.mp x.prop,inv_one,one_smul])
abbrev run (i : Fin 3) := homologyMap
  (singular.map (ofHom (back.comp (read (label i))))) 3
lemma pick (i j : Fin 3) :
    homologyMap (singular.map (ofHom (inner j))) 3 ≫ run i =
      if j = i then 𝟙 _ else 0 := by
  unfold run
  rw [← homologyMap_comp,← singular.map_comp]
  change homologyMap (singular.map (ofHom
    ((back.comp (read (label i))).comp (inner j)))) 3 = _
  split_ifs with h
  · subst j
    rw [back_own,show ofHom (idMap S3) = 𝟙 _ from rfl,
      singular.map_id,homologyMap_id]
  rw [ContinuousMap.comp_assoc,other h]
  let b := line (root (label j) - root (label i)) (sub_ne_zero.mpr (root_inj.ne (label.injective.ne h)))
  change homologyMap (singular.map (ofHom coord ≫ ofHom (back.comp b))) 3 = _
  rw [singular.map_comp,homologyMap_comp,(contractibleHomol Q ℂ 3 (by decide)).eq_of_tgt
    (homologyMap (singular.map (ofHom coord)) 3) 0,zero_comp]
abbrev joint : Components.space 3 S3 ⟶ TopCat.of Shell := ofHom (seams inner)
abbrev jointMap := homologyMap (singular.map joint) 3
lemma read_component (i : Fin 3) :
    jointMap ≫ run i = homologyMap (Components.take S3 i) 3 := by
  have e := Components.homol_reassemble 3 S3 3
  have k (j : Fin 3) :
      homologyMap (singular.map (Components.incl S3 j)) 3 ≫ jointMap =
        homologyMap (singular.map (ofHom (inner j))) 3 := by
    rw [jointMap,← homologyMap_comp,← singular.map_comp]
    rfl
  rw [← Category.id_comp (jointMap ≫ run i)]
  change ∑ i : Fin 3, homologyMap (Components.take S3 i) 3 ≫
    homologyMap (singular.map (Components.incl S3 i)) 3 =
    𝟙 ((singular.obj (Components.space 3 S3)).homology 3) at e
  rw [← e,sum_comp]
  have f (j : Fin 3) : homologyMap (singular.map (Components.incl S3 j)) 3 ≫ jointMap ≫ run i =
      if j = i then 𝟙 _ else 0 := by rw [← assoc,k,pick]
  rw [Finset.sum_eq_single i]
  · rw [assoc,f,ite_eq_left rfl,Category.comp_id]
  · intro j _ h
    rw [assoc,f,ite_eq_right h,comp_zero]
  · simp
lemma inner_mono : Mono jointMap := by
  apply (ModuleCat.mono_iff_injective _).mpr
  intro x y e
  have he (i : Fin 3) : homologyMap (Components.take S3 i) 3 x =
      homologyMap (Components.take S3 i) 3 y := by
    rw [← read_component]
    exact congrArg (run i).hom e
  have eq := Components.homol_reassemble 3 S3 3
  have h := congr_hom eq x
  have h' := congr_hom eq y
  let q := fun i : Fin 3 => homologyMap (Components.take S3 i) 3 ≫
    homologyMap (singular.map (Components.incl S3 i)) 3
  change (∑ i, q i).hom x = x at h
  change (∑ i, q i).hom y = y at h'
  rw [ModuleCat.hom_sum,LinearMap.sum_apply] at h h'
  refine h.symm.trans (Eq.trans ?_ h')
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (homologyMap (singular.map (Components.incl S3 i)) 3).hom (he i)
end
section
open CapHomology Chiral.Orient Chiral.Relative
export Chiral.Relative (pushAt pushAt_comp)
def combine : (Fin 3 → H3 S3) →ₗ[ℚ] H3 Shell :=
  ∑ i, (pushAt 3 (inner i)).comp (LinearMap.proj i)
lemma combine_apply (x : Fin 3 → H3 S3) : combine x = ∑ i, pushAt 3 (inner i) (x i) := by
  rw [combine,LinearMap.sum_apply]
  rfl
lemma recover (x : Fin 3 → H3 S3) (i : Fin 3) : (run i).hom (combine x) = x i := by
  rw [combine_apply,map_sum,Finset.sum_eq_single i]
  · exact (congr_hom ((pick i i).trans (ite_eq_left rfl)) (x i))
  · intro j _ h
    exact congr_hom ((pick i j).trans (ite_eq_right h)) (x j)
  · simp
lemma combine_onto : Surjective combine := by
  have hi : Injective combine := fun x y h => funext fun i =>
    (recover x i).symm.trans ((congrArg (run i).hom h).trans (recover y i))
  have s := A2.shell_bound A2.affine_three
  have := s.finite
  have := sphere_three.finite
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mp hi
  refine le_antisymm (LinearMap.finrank_le_finrank_of_injective hi) ?_
  rw [Module.finrank_pi_fintype]
  simp only [Fin.sum_univ_three]
  exact s.rank
lemma resolution (x : H3 Shell) : x = ∑ i, pushAt 3 (inner i) ((run i).hom x) := by
  obtain ⟨y,rfl⟩ := combine_onto x
  simp only [recover]
  exact combine_apply y
end
end FreePlug.Detect
namespace Chiral.Orient
section
open CapHomology LensTower Relative
open CapHomology.RealHandle
lemma first_iso (B C : Chain) (z : IsZero (C.homology 3)) :
    IsIso (homologyMap (biprod.inl : B ⟶ B ⊞ C) 3) := by
  refine ⟨homologyMap biprod.fst 3,?_,?_⟩
  · rw [← homologyMap_comp,biprod.inl_fst,homologyMap_id]
  · have h := congrArg (fun f : B ⊞ C ⟶ B ⊞ C => homologyMap f 3) biprod.total
    have e : homologyMap (biprod.inr : C ⟶ B ⊞ C) 3 = 0 := z.eq_of_src _ _
    rw [homologyMap_add,homologyMap_comp,homologyMap_comp,e,comp_zero,add_zero,
      homologyMap_id] at h
    exact h
lemma pushout_first {A B C : Chain} (i : A ⟶ B) (j : A ⟶ C) [Mono i]
    (z₂ : IsZero (A.homology 2)) (z₃ : IsZero (A.homology 3)) (z : IsZero (C.homology 3)) :
    IsIso (homologyMap (pushout.inl i j) 3) := by
  let G := biprod.desc (pushout.inl i j) (pushout.inr i j)
  have s := glueExact i j
  have : Mono (homologyMap G 3) := (s.homology_exact₂ 3).mono_g (z₃.eq_of_src _ _)
  have : Epi (homologyMap G 3) := (s.homology_exact₃ 3 2 rfl).epi_f (z₂.eq_of_tgt _ _)
  have := isIso_of_mono_of_epi (homologyMap G 3)
  have := first_iso B C z
  have h : (biprod.inl : B ⟶ B ⊞ C) ≫ G = pushout.inl i j := biprod.inl_desc _ _
  rw [← h,homologyMap_comp]
  infer_instance
variable {W : Type} [TopologicalSpace W] (A : Adjunction W L9 1)
lemma open_side_iso : IsIso (homologyMap (singular.map (OpenCover.into A.U)) 3) := by
  let i := singular.map (OpenCover.left A.U A.V)
  let j := singular.map (OpenCover.right A.U A.V)
  have := A.contractV
  have := pushout_first i j ((circle_high 1 one_ne_zero).of_iso (homologyIso A.oneOverlap 2))
    ((circle_high 2 (by decide)).of_iso (homologyIso A.oneOverlap 3))
    (contractibleHomol Q A.V 3 (by decide))
  have := OpenCover.quasi_cmp A.U A.V A.openU A.openV A.union
  have : IsIso (homologyMap (OpenCover.comparison A.U A.V) 3) :=
    (isoOfQuasiIsoAt _ 3).isIso_hom
  have h : pushout.inl i j ≫ OpenCover.comparison A.U A.V = singular.map (OpenCover.into A.U) :=
    pushout.inl_desc _ _ _
  rw [← h,homologyMap_comp]
  infer_instance
lemma incoming_iso : IsIso (homologyMap (inc A.incoming) 3) := by
  have : IsIso (homologyMap (inc A.spine) 3) := (homologyIso A.ontoEnd 3).isIso_inv
  have := open_side_iso A
  change IsIso (homologyMap (singular.map (ofHom A.spine ≫ OpenCover.into A.U)) 3)
  rw [singular.map_comp,homologyMap_comp]
  infer_instance
end
section
open CapHomology Pinch Relative DoubleCyl GlueCover
variable {L W A : Type} [TopologicalSpace L] [TopologicalSpace W] [TopologicalSpace A]
  (f : Fin 2 → C(L,W)) (g : C(L,A))
abbrev Joined := D (both f) (two g)
abbrev body := traceI (both f) (two g)
abbrev patch (i : Fin 2) := capI (both f) (two g) i
def bridge (i : Fin 2) : C(L × I, Joined f g) :=
  ⟨fun p => mid (both f) (two g) ((i,p.1),p.2),
    (mid_cont _ _).comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)⟩
lemma bridge_start (i : Fin 2) :
    (bridge f g i).comp (slice L 0) = (body f g).comp (f i) :=
  map_ext fun x => mid_zero (both f) (two g) (i,x)
lemma bridge_end (i : Fin 2) :
    (bridge f g i).comp (slice L 1) = (patch f g i).comp g :=
  map_ext fun x => mid_one (both f) (two g) (i,x)
def attached (i : Fin 2) (z : Cn L 3) (a : Cn A 4) : Cn (Joined f g) 4 :=
  send (patch f g i) a + send (bridge f g i) (collar z)
lemma bd_attached (i : Fin 2) (z : Cn L 3) (hz : bd z = 0)
    (a : Cn A 4) (ha : bd a = send g z) :
    bd (attached f g i z a) = send (body f g) (send (f i) z) := by
  rw [attached,bd_add,bd_send,ha,bd_send,bd_collar z hz,send_sub,
    send_comp,send_comp,send_comp,bridge_start,bridge_end,send_comp]
  abel
def radial : C(L × I, Cone g) :=
  ⟨fun p => mid (pt L) g (p.1,delay p.2),
    (mid_cont _ _).comp (continuous_fst.prodMk (delay.continuous.comp continuous_snd))⟩
lemma radial_start : (radial g).comp (slice L 0) = constMap L (vertex g) := by
  apply map_ext
  intro x
  change mid (pt L) g (x,delay 0) = vertex g
  rw [delay_zero,mid_zero]; rfl
lemma radial_end : (radial g).comp (slice L 1) = (includeCap g).comp g := by
  apply map_ext
  intro x
  change mid (pt L) g (x,delay 1) = _
  rw [delay_one,mid_one]; rfl
def sector (z : Cn L 3) (a : Cn A 4) : Cn (Cone g) 4 :=
  send (includeCap g) a + send (radial g) (collar z) -
    (send (constMap A (vertex g)) a +
      send (constMap (L × I) (vertex g)) (collar z))
lemma bd_sector (z : Cn L 3) (hz : bd z = 0) (a : Cn A 4) (ha : bd a = send g z) :
    bd (sector g z a) = 0 := by
  simp only [sector,bd_sub,bd_add,bd_send,ha,bd_collar z hz,send_sub,send_comp,radial_start,radial_end]
  change _ + (send (constMap L (vertex g)) z - _) -
    (send (constMap L (vertex g)) z +
      (send (constMap L (vertex g)) z - send (constMap L (vertex g)) z)) = 0
  abel
def closedSector (z : Cn L 3) (hz : bd z = 0) (a : Cn A 4) (ha : bd a = send g z) :
    H4 (Cone g) := class4 (sector g z a) (bd_sector g z hz a ha)
lemma projected (i j : Fin 2) (z : Cn L 3) (a : Cn A 4) :
    send (pinch (both f) g i) (attached f g j z a) =
      (if j = i then sector g z a else 0) +
      send (constMap (Joined f g) (vertex g)) (attached f g j z a) := by
  have h₁ : (pinch (both f) g i).comp (patch f g j) =
      if j = i then includeCap g else constMap A (vertex g) := by
    apply map_ext
    intro x
    rw [ContinuousMap.comp_apply]
    erw [pinch_right]
  have h₂ : (pinch (both f) g i).comp (bridge f g j) =
      if j = i then radial g else constMap (L × I) (vertex g) := by
    apply map_ext
    intro x
    rw [ContinuousMap.comp_apply]
    erw [pinch_mid]
    split <;> rfl
  simp only [attached,send_add,send_comp,h₁,h₂,sector,ContinuousMap.const_comp]
  split <;> abel
def assembled (z : Cn L 3) (a : Cn A 4) (w : Cn W 4) : Cn (Joined f g) 4 :=
  attached f g 0 z a + attached f g 1 z a - send (body f g) w
lemma assembled_pinch (z : Cn L 3) (a : Cn A 4) (w : Cn W 4) (i : Fin 2) :
    send (pinch (both f) g i) (assembled f g z a w) =
      sector g z a + send (constMap (Joined f g) (vertex g)) (assembled f g z a w) := by
  have hb : send (pinch (both f) g i) (send (body f g) w) =
      send (constMap (Joined f g) (vertex g)) (send (body f g) w) := by
    rw [send_comp,send_comp]
    rfl
  simp only [assembled,send_sub,send_add,hb,projected]
  fin_cases i <;> simp <;> abel
lemma assembled_cycle (z : Cn L 3) (hz : bd z = 0) (a : Cn A 4) (ha : bd a = send g z)
    (w : Cn W 4) (hw : bd w = endSum f z) :
    bd (assembled f g z a w) = 0 := by
  rw [assembled,bd_sub,bd_add,bd_attached f g 0 z hz a ha,bd_attached f g 1 z hz a ha,
    bd_send,hw,endSum,send_add,sub_self]
lemma glued (z : Cn L 3) (hz : bd z = 0) (a : Cn A 4) (ha : bd a = send g z)
    (h : Opposite f z hz) :
    ∃ u : H4 (Joined f g), ∀ i, push4 (pinch (both f) g i) u = closedSector g z hz a ha := by
  obtain ⟨w,hw⟩ := (trace_chain_iff f z hz).mpr h
  let t := assembled f g z a w
  have ht : t ≫ (chainOf (Joined f g)).d 4 3 = 0 :=
    assembled_cycle f g z hz a ha w hw
  refine ⟨class4 t ht,fun i => ?_⟩
  let k := constMap (Joined f g) (vertex g)
  have e : t ≫ (inc (pinch (both f) g i)).f 4 = sector g z a + t ≫ (inc k).f 4 :=
    assembled_pinch f g z a w i
  have h₁ := bd_sector g z hz a ha
  have h₂ := push_cycle t ht k
  have zero : class4 (t ≫ (inc k).f 4) h₂ = 0 :=
    (push4_class4 t ht k).symm.trans (push4_const _ _)
  have he : class4 (t ≫ (inc (pinch (both f) g i)).f 4) (push_cycle t ht _) =
      class4 (sector g z a + t ≫ (inc k).f 4) (add_cycle _ h₁ _ h₂) := by
    congr 1
  rw [push4_class4,he,class4_add _ h₁ _ h₂,zero,add_zero]
  rfl
end
end Chiral.Orient
namespace Chiral.LocalForm
open Pinch Relative FreePlug LensTower Cap
open CapHomology hiding Deck
open LensTower.Cyclic Calibration
lemma expand_two {X : Type} [TopologicalSpace X] (u : H4 X) (f g : Dual X) (x y : ℚ) :
    sqr u (x • f + y • g) =
    sqr u f * x^2 + (sqr u (f+g) - sqr u f - sqr u g) * x * y + sqr u g * y^2 := by
  simp only [sqr,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,smul_eq_mul]
  ring
end Chiral.LocalForm
namespace Chiral.Pinch
open DoubleCyl FreePlug LensTower
open CapHomology Calibration Relative
lemma seams_vanish : EndVanishing (chainOf Seams) := by
  exact ⟨seamH1,CapCover.copies 3 2 Mesh.sphere.h₂⟩
def shellIso : H2 Shell ≃ₗ[ℚ] H2 ShellCone :=
  (includeCapIso (seams inner) seams_vanish).trans (includeCapIso shellOuter Mesh.lens_three)
end Chiral.Pinch
namespace Chiral.Orient
section
open CapHomology LensTower
open CapHomology.RealHandle
variable (M : Dual.Pair) {Y : Type} [TopologicalSpace Y]
lemma collapse_block (p : C(M.X,Y)) (v : Y) (hv : ∀ z, p (M.j z) = v) :
    ∃ k : C(M.W,Y), (∀ x t, k (M.common.p (x,t)) = p x) ∧ (∀ z, k (M.common.h z) = v) := by
  let g : C((M.X × I) ⊕ Dual.Forward.Params,M.W) :=
    ⟨_,M.common.p.continuous.sumElim M.common.h.continuous⟩
  have hg : IsQuotientMap g := by
    apply g.continuous.isClosedMap.isQuotientMap g.continuous
    intro w
    rcases M.common.cover w with ⟨x,rfl⟩|⟨z,rfl⟩
    · exact ⟨.inl x,rfl⟩
    · exact ⟨.inr z,rfl⟩
  let l : C((M.X × I) ⊕ Dual.Forward.Params,Y) :=
    ⟨_,(p.continuous.comp continuous_fst).sumElim (continuous_const (y := v))⟩
  have hl : FactorsThrough l g := by
    rintro (⟨x,t⟩|⟨s,u,a,b⟩) (⟨y,r⟩|⟨w,z,c,d⟩) e
    · exact congrArg (fun q : M.X × I => p q.1) (M.common.inj e)
    · exact (congrArg p ((M.common.seam x t w z c d).mp e).1).trans (hv _)
    · exact ((congrArg p ((M.common.seam y r s u a b).mp e.symm).1).trans (hv _)).symm
    · rfl
  exact ⟨hg.lift l hl,fun x t => lift_apply hg l hl (.inl (x,t)),
    fun z => lift_apply hg l hl (.inr z)⟩
lemma extend_trace (f g : C(L9,Y)) (v : Y)
    (hf : ∀ z, f (M.F.a z) = v) (hg : ∀ z, g (M.G.a z) = v)
    (he : ∀ x, f (M.F.i x) = g (M.G.i x)) :
    ∃ k : C(M.W,Y), k.comp M.first.incoming = f ∧ k.comp M.second.incoming = g := by
  have hv : ∀ z, (f.comp M.F.i) (M.j z) = v := by
    rintro ⟨s,t⟩
    change f (M.F.i _) = _
    rw [(M.F.seam _ s t 1).mpr ⟨rfl,rfl⟩,hf]
  obtain ⟨k,hp,hc⟩ := collapse_block M _ v hv
  refine ⟨k,map_ext fun x => ?_,map_ext fun x => ?_⟩
  · change k (M.first.collar (x,0)) = f x
    rcases M.F.cover x with ⟨y,rfl⟩|⟨z,rfl⟩
    · exact hp y 0
    · obtain ⟨s,t,a,rfl⟩ := Dual.Forward.faceOnto Dual.standard z
      rw [hf,← Dual.Forward.block_hi M.F M.first rfl]
      exact hc _
  · change k (M.second.collar (x,0)) = g x
    rcases M.G.cover x with ⟨y,rfl⟩|⟨z,rfl⟩
    · rw [M.exterior_paths]
      exact (hp y _).trans (he y)
    · obtain ⟨s,t,a,rfl⟩ := Dual.Forward.faceOnto Dual.standard z
      rw [hg,Dual.Pair.second,Dual.Backward.collar_torus]
      exact hc _
end
section
open Filter Set SphereBand LensTower ChiralBand
def compress (r : ℝ) (p : I × Space) : Space :=
  OnePoint.map (fun x : E3 => (1 - (p.1 : ℝ) * max 0 (min 1 (r + 1 - ‖x‖))) • x) p.2
lemma cont_compress (r : ℝ) : Continuous (compress r) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t,x⟩
  induction x using OnePoint.rec with
  | coe x =>
    rw [ContinuousAt,nhds_prod_eq,OnePoint.nhds_coe_eq,prod_map_right,tendsto_map'_iff,
      ← nhds_prod_eq]
    have h : Continuous (fun q : I × E3 =>
        (1 - (q.1 : ℝ) * max 0 (min 1 (r + 1 - ‖q.2‖))) • q.2) := by fun_prop
    exact (OnePoint.continuous_coe.comp h).continuousAt
  | infty =>
    let K := Metric.closedBall (0 : E3) (r+1)
    have hK : IsCompact K := isCompact_closedBall _ _
    have hU := OnePoint.hasBasis_nhds_infty.mem_of_mem (i := K) ⟨hK.isClosed,hK⟩
    apply continuousAt_snd.congr
    filter_upwards [continuousAt_snd.preimage_mem_nhds hU]
    rintro ⟨u,y⟩ hy
    change y ∈ (↑) '' Kᶜ ∪ {(OnePoint.infty : Space)} at hy
    rcases hy with ⟨z,hz,rfl⟩ | (rfl : y = _)
    · have hb : r + 1 - ‖z‖ ≤ 0 := by
        have hh : r + 1 < ‖z‖ := by simpa [K,Metric.mem_closedBall] using hz
        exact sub_nonpos.mpr hh.le
      simp [compress,max_eq_left ((min_le_right _ _).trans hb)]
    · rfl
lemma shrink {K : Set E3} (hc : IsCompact K) :
    ∃ c : C(Space,Space), c.Homotopic (idMap Space) ∧
      ∀ x ∈ ((↑) : E3 → Space) '' K, c x = (↑(0 : E3) : Space) := by
  obtain ⟨r,hr⟩ := hc.isBounded.exists_norm_le
  let c : C(Space,Space) :=
    ⟨fun y => compress r (1,y),(cont_compress r).comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨c,Homotopic.symm ⟨⟨⟨compress r,cont_compress r⟩,?_,fun _ => rfl⟩⟩,?_⟩
  · intro x
    change compress r (0,x) = x
    induction x using OnePoint.rec with
    | coe x => simp [compress]
    | infty => rfl
  · rintro _ ⟨x,hx,rfl⟩
    have h : (1 : ℝ) ≤ r + 1 - ‖x‖ := by linarith [hr x hx]
    simp [c,compress,min_eq_left h]
lemma trace_extension (R : SmoothData) :
    ∃ k : C(R.surgery.W,Space),
      (k.comp R.surgery.first.incoming).Homotopic R.left ∧
      (k.comp R.surgery.second.incoming).Homotopic R.right := by
  obtain ⟨c,hc,hv⟩ := shrink R.cptRegion
  have hl (z) : c (R.left (R.surgery.F.a z)) = (↑(0 : E3) : Space) :=
    hv _ (R.tangles.F.a z).property
  have hr (z) : c (R.right (R.surgery.G.a z)) = (↑(0 : E3) : Space) :=
    hv _ (R.tangles.G.a z).property
  obtain ⟨k,h₁,h₂⟩ := extend_trace R.surgery (c.comp R.left) (c.comp R.right) _ hl hr
    (fun x => congrArg c (R.tangles.dual_agrees x))
  refine ⟨k,?_,?_⟩
  · rw [h₁]
    exact hc.comp (Homotopic.refl R.left)
  · rw [h₂]
    exact hc.comp (Homotopic.refl R.right)
end
section
open SphereBand LensTower LensBranch TorusChart Relative Cap LocalForm
open CapHomology hiding Deck
def projection : C(L9,Space) := ⟨baseProjection,cont_transport _⟩
def reflection : C(Space,Space) := ⟨reflectSpace,reflectSpace.continuous⟩
lemma end_maps (R : SmoothData) :
    R.left.Homotopic projection ∧ R.right.Homotopic (reflection.comp projection) := by
  refine ⟨(R.f_id.comp (Homotopic.refl projection)).symm,?_⟩
  let g : C(Space,Space) := ⟨R.g,R.g.continuous⟩
  have e : g.comp R.right = reflection.comp projection :=
    map_ext fun x => R.g.apply_symm_apply (reflectSpace (baseProjection x))
  rw [← e]
  exact R.g_id.comp (Homotopic.refl R.right)
lemma maps_homotopic {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X,Y)}
    (h : f.Homotopic g) :
    homologyMap (inc f) 3 = homologyMap (inc g) 3 := by
  obtain ⟨H⟩ := h
  have K : TopCat.Homotopy (ofHom f) (ofHom g) := H
  exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor K Q 3
lemma trace_evaluation (R : SmoothData) :
    ∃ k : C(R.surgery.W,Space),
      homologyMap (inc R.surgery.first.incoming) 3 ≫ homologyMap (inc k) 3 =
        homologyMap (inc projection) 3 ∧
      homologyMap (inc R.surgery.second.incoming) 3 ≫ homologyMap (inc k) 3 =
        homologyMap (inc projection) 3 ≫ homologyMap (inc reflection) 3 := by
  obtain ⟨k,hf,hg⟩ := trace_extension R
  obtain ⟨a,b⟩ := end_maps R
  refine ⟨k,?_,?_⟩
  · rw [inc_comp]
    exact maps_homotopic (hf.trans a)
  · rw [inc_comp,inc_comp]
    exact maps_homotopic (hg.trans b)
lemma trace_opposition (R : SmoothData)
    (hπ : Mono (homologyMap (inc projection) 3))
    (hρ : homologyMap (inc reflection) 3 = -𝟙 (H3 Space)) :
    homologyMap (inc R.surgery.first.incoming) 3 =
      -homologyMap (inc R.surgery.second.incoming) 3 := by
  obtain ⟨k,hf,hg⟩ := trace_evaluation R
  let u := homologyMap (inc R.surgery.first.incoming) 3
  let v := homologyMap (inc k) 3
  have : IsIso u := incoming_iso _
  have hv : Mono v := by
    have h : v = inv u ≫ homologyMap (inc projection) 3 := by
      rw [← hf]
      exact (IsIso.inv_hom_id_assoc u v).symm
    rw [h]
    infer_instance
  rw [← cancel_mono v,neg_comp]
  unfold v
  rw [hf,hg,hρ,comp_neg,Category.comp_id,neg_neg]
lemma opposite_of_degrees (R : SmoothData)
    (hπ : Mono (homologyMap (inc projection) 3))
    (hρ : homologyMap (inc reflection) 3 = -𝟙 (H3 Space))
    (z : Cn L9 3) (hz : bd z = 0) : Opposite (bottom R.surgery.trace) z hz := by
  change seamClass z hz ≫ homologyMap (inc R.surgery.first.incoming) 3 =
    -(seamClass z hz ≫ homologyMap (inc R.surgery.second.incoming) 3)
  rw [trace_opposition R hπ hρ,comp_neg]
end
section
open CapHomology Relative
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
lemma sum_push (U T : Set X) (hU : IsOpen U) (hT : IsOpen T) (cov : U ∪ T = Set.univ)
    (f g h k : C(X,Y))
    (a : ∀ x ∈ U, f x = h x ∧ g x = k x)
    (b : ∀ x ∈ T, f x = k x ∧ g x = h x) :
    homologyMap (inc f) 3 + homologyMap (inc g) 3 =
      homologyMap (inc h) 3 + homologyMap (inc k) 3 := by
  have e (S : Set X) (p q : C(X,Y)) (he : ∀ x ∈ S, p x = q x) :
      singular.map (OpenCover.into S) ≫ inc p = singular.map (OpenCover.into S) ≫ inc q := by
    unfold inc
    rw [← singular.map_comp,← singular.map_comp]
    apply congrArg singular.map
    ext x
    exact he x.val x.property
  have r : OpenCover.comparison U T ≫ (inc f + inc g) =
      OpenCover.comparison U T ≫ (inc h + inc k) := by
    unfold OpenCover.comparison
    apply pushout.hom_ext
    · rw [← assoc,← assoc,pushout.inl_desc,comp_add,
        comp_add,e U f h (fun x hx => (a x hx).1),e U g k (fun x hx => (a x hx).2)]
    · rw [← assoc,← assoc,pushout.inr_desc,comp_add,
        comp_add,e T f k (fun x hx => (b x hx).1),e T g h (fun x hx => (b x hx).2),
        add_comm]
  have := OpenCover.epi_all U T hU hT cov 3
  rw [← homologyMap_add,← homologyMap_add,← cancel_epi (homologyMap (OpenCover.comparison U T) 3),
    ← homologyMap_comp,← homologyMap_comp,r]
end
end Chiral.Orient
