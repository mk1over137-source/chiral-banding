-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.SlitSections
public import ChiralBand.Joint.PillowCartesian

@[expose] public section

/-!
# Two slit charts for the regular tangle ball

Remove both downward rays or both upward rays from the marked transverse
square. Each open chart contracts vertically onto a whole face. Their
intersection consists of three product regions, and each punctured half
ball sees only the middle region and its own outer region.
-/
noncomputable section
namespace Pillow
open CapHomology (S1)
open CapHomology.RealHandle Topology
open scoped unitInterval ComplexConjugate

open Set
open scoped ContinuousMap

def half (i : Bool) : Set Ball :=
  if i then {p | 0 < (cart p.2).1.val} else {p | (cart p.2).1.val < 0}

theorem half_open (i : Bool) : IsOpen (half i) := by
  cases i
  · exact isOpen_lt (by fun_prop : Continuous (fun p : Ball => (cart p.2).1.val)) continuous_const
  · exact isOpen_lt continuous_const (by fun_prop : Continuous (fun p : Ball => (cart p.2).1.val))

theorem half_mem (i : Bool) : (middle,foot i) ∈ half i := by
  have h : (cart (foot i)).1.val = c * (sign i).val := congrArg Prod.fst (cart_foot i)
  cases i <;> simp [half,h,sign,c_pos]

theorem regularLocal : LocallyPathConnectedSpace ↥(branchᶜ : Set Ball) := by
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

theorem coord (p : Ball) :
    p ∈ branch ↔ ((cart p.2).1.val = -c ∨ (cart p.2).1.val = c) ∧
      (cart p.2).2.val = 0 := by
  rw [straight,← cart.injective.eq_iff,← cart.injective.eq_iff (a := p.2) (b := foot true)]
  rw [← plain_inj.eq_iff,← plain_inj.eq_iff (a := cart p.2) (b := cart (foot true)),
    cart_foot,cart_foot]
  simp [plain,sign,or_and_right]

theorem openU (i : Bool) : IsOpen (U i) := by
  have hh : Continuous h := by unfold h; fun_prop
  have hv : Continuous v := by unfold v; fun_prop
  have ha : IsOpen {p : R | away (h p)} :=
    (isOpen_ne_fun hh continuous_const).inter (isOpen_ne_fun hh continuous_const)
  cases i
  · exact ha.union (isOpen_lt hv continuous_const)
  · exact ha.union (isOpen_lt continuous_const hv)

theorem both (p : R) : p ∈ U false ∨ p ∈ U true := by
  have hp : ¬ ((h p = -c ∨ h p = c) ∧ v p = 0) := fun e => p.property ((coord _).mpr e)
  rcases lt_trichotomy (v p) 0 with he|he|he
  · exact Or.inl (Or.inr he)
  · exact Or.inl (Or.inl ⟨fun h' => hp ⟨Or.inl h',he⟩,fun h' => hp ⟨Or.inr h',he⟩⟩)
  · exact Or.inr (Or.inr he)

theorem overlap (p : R) : p ∈ U false ∩ U true ↔ away (h p) := by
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

theorem level_side (i : Bool) (t : I) (y : J) (hy : side i y.val) :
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
      apply Continuous.subtype_mk
      apply Continuous.subtype_mk
      change Continuous (fun p : J × J => (p.1,cart.symm (p.2,sign i)))
      fun_prop⟩

def move (i : Bool) : C(I × ↥(U i),↥(U i)) :=
  ⟨fun p => lift i p.2.val.val.1 (cart p.2.val.val.2).1
      (level i p.1 (cart p.2.val.val.2).2)
      (Or.imp_right (level_side i p.1 (cart p.2.val.val.2).2) p.2.property),
    by
      apply Continuous.subtype_mk
      apply Continuous.subtype_mk
      change Continuous (fun p : I × ↥(U i) => (p.2.val.val.1,cart.symm
        ((cart p.2.val.val.2).1,level i p.1 (cart p.2.val.val.2).2)))
      unfold level
      fun_prop⟩

theorem contracts (i : Bool) : ContractibleSpace ↥(U i) := by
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
  · have e : (dropY i).comp (face i) = ContinuousMap.id _ := by
      ext1 p
      change (p.1,(cart (cart.symm (p.2,sign i))).1) = p
      rw [cart.apply_symm_apply]
    rw [e]

def strip (S : Set ℝ) : Set R := {p | h p ∈ S}

theorem connectedStrip {S : Set ℝ} (hc : Convex ℝ S) (hs : S ⊆ J)
    (hn : ∀ x ∈ S, away x) : IsPreconnected (strip S) := by
  let f (z : J × S × J) : R := pt z.1 ⟨z.2.1.val,hs z.2.1.property⟩ z.2.2
    (.inl (hn _ z.2.1.property))
  have hf : Continuous f := by
    apply Continuous.subtype_mk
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

theorem hh (z : R) : h z ∈ J := (cart z.val.2).1.property

theorem centre_conn : IsPreconnected centre := by
  apply connectedStrip (convex_Ioo _ _)
  · intro x hx
    exact ⟨by linarith [hx.1,c_lt],by linarith [hx.2,c_lt]⟩
  · intro x hx
    exact ⟨hx.1.ne',hx.2.ne⟩

theorem wing_conn (i : Bool) : IsPreconnected (wing i) := by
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

theorem inside : centre ⊆ U false ∩ U true :=
  fun p hp => (overlap p).mpr ⟨hp.1.ne',hp.2.ne⟩

theorem sides (i : Bool) : wing i ⊆ U false ∩ U true := by
  intro z hz
  apply (overlap z).mpr
  cases i
  · change h z ∈ Ico (-1) (-c) at hz
    exact ⟨hz.2.ne,by linarith [hz.2,c_pos]⟩
  · change h z ∈ Ioc c 1 at hz
    exact ⟨by linarith [hz.1,c_pos],hz.1.ne'⟩

theorem parts (z : R) (hz : z ∈ U false ∩ U true) :
    z ∈ centre ∨ ∃ i, z ∈ wing i := by
  have hn := (overlap z).mp hz
  rcases lt_or_gt_of_ne hn.1 with h₁|h₁
  · exact Or.inr ⟨false,(hh z).1,h₁⟩
  rcases lt_or_gt_of_ne hn.2 with h₂|h₂
  · exact Or.inl ⟨h₁,h₂⟩
  · exact Or.inr ⟨true,h₂,(hh z).2⟩

theorem near (i : Bool) : Subtype.val ⁻¹' half i ∩ (U false ∩ U true) ⊆ centre ∪ wing i := by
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

theorem origin_mem : origin ∈ centre := by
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

theorem half_eq (i : Bool) : regularAtlas.test i = Subtype.val ⁻¹' half i := rfl

end Pillow
