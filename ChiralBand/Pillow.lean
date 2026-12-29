module

public import ChiralBand.Geometry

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
def interval : J ≃ₜ ↥(Ioo (0 : ℝ) 1) where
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
def turn (a b : ℝ) : ℝ × ℝ :=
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
lemma twice (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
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
def switch (z : I × I) : I × I :=
  (⟨(turn z.1.val z.2.val).1,
      le_max_of_le_left z.2.property.1, max_le z.2.property.2
        ((min_le_left _ _).trans z.1.property.2)⟩,
   ⟨(turn z.1.val z.2.val).2,
      le_min z.1.property.1 (le_max_of_le_left (div_nonneg z.1.property.1 (by norm_num))),
      (min_le_left _ _).trans z.1.property.2⟩)
lemma cont_switch : Continuous switch := by
  unfold switch turn
  fun_prop
lemma switch_twice (z : I × I) : switch (switch z) = z := by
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
