-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PillowSquare

@[expose] public section

/-!
# A double branched cover of the cylinder with two straight arcs

In the coordinates of Pillow.square, the projection is the product of
the identity on the first interval with the folded annulus. The branch
arcs are the two product intervals over the real points ±sqrt(1/2).
-/
noncomputable section
namespace Pillow
open CapHomology (S1)
open CapHomology.RealHandle Topology
open scoped unitInterval ComplexConjugate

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
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def proj : C(Solid,Ball) :=
  ⟨fun p => ((axes p).1,fold (axes p).2),by fun_prop⟩

def flip : C(Solid,Solid) :=
  ⟨fun p => axes.symm ((axes p).1,neg (axes p).2.1,(axes p).2.2⁻¹),
    axes.symm.continuous.comp (axes.continuous.fst.prodMk
      ((continuous_neg.comp axes.continuous.snd.fst).prodMk axes.continuous.snd.snd.inv))⟩

theorem proj_axes (u r : J) (z : Circle) :
    proj (axes.symm (u,r,z)) = (u,fold (r,z)) := by simp [proj]

theorem flip_axes (u r : J) (z : Circle) :
    flip (axes.symm (u,r,z)) = axes.symm (u,neg r,z⁻¹) := by simp [flip]

@[simp] theorem flip_flip (p : Solid) : flip (flip p) = p := by
  obtain ⟨⟨u,r,z⟩,rfl⟩ := axes.symm.surjective p
  rw [flip_axes,flip_axes,neg_neg,inv_inv]

theorem onto : Function.Surjective proj := by
  rintro ⟨u,w⟩
  obtain ⟨⟨r,z⟩,rfl⟩ := fold_onto w
  exact ⟨_,proj_axes u r z⟩

theorem quotient : IsQuotientMap proj := .of_surjective_continuous onto proj.continuous

theorem proj_eq (p q : Solid) : proj p = proj q ↔ p = q ∨ p = flip q := by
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

@[simp] theorem proj_flip (p : Solid) : proj (flip p) = proj p := (proj_eq _ _).mpr (.inr rfl)

theorem fiber (p : Solid) : proj ⁻¹' {proj p} = {p,flip p} := by
  ext q
  exact proj_eq q p

def branch : Set Ball := {w | w.2.val.im = 0 ∧ 2*w.2.val.re^2 = 1}

theorem branch_closed : IsClosed branch :=
  (isClosed_eq (by fun_prop : Continuous (fun w : Ball => w.2.val.im)) continuous_const).inter
    (isClosed_eq (by fun_prop : Continuous (fun w : Ball => 2*w.2.val.re^2)) continuous_const)

theorem raw_branch (r : ℝ) (z : Circle) :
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

theorem branch_iff (p : Solid) : proj p ∈ branch ↔ p = flip p := by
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

theorem distinct : foot false ≠ foot true := by
  intro eq
  have e : -scale 0 = scale 0 := congrArg (fun p : PlaneDisk => p.val.re) eq
  linarith [scale_pos 0]

theorem straight (p : Ball) : p ∈ branch ↔ p.2 = foot false ∨ p.2 = foot true := by
  constructor
  · rintro ⟨hi,hr⟩
    have h : p.2.val.re^2 = scale 0 ^ 2 := by linarith [scale_sq 0]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
    · exact Or.inr (Subtype.ext (Complex.ext h hi))
    · exact Or.inl (Subtype.ext (Complex.ext h hi))
  · rintro (h|h) <;> change p.2.val.im = 0 ∧ 2*p.2.val.re^2 = 1 <;> rw [h]
    · exact ⟨rfl,show 2*(-scale 0)^2 = 1 by nlinarith [scale_sq 0]⟩
    · exact ⟨rfl,show 2*(scale 0)^2 = 1 by nlinarith [scale_sq 0]⟩

theorem branch_degree (w : Ball) (hw : w ∈ branch) : Nat.card (proj ⁻¹' {w}) = 1 := by
  obtain ⟨p,rfl⟩ := onto w
  rw [fiber,← (branch_iff p).mp hw,Nat.card_coe_set_eq,Set.insert_eq_of_mem (Set.mem_singleton p),Set.ncard_singleton]

theorem regular_degree (w : Ball) (hw : w ∉ branch) : Nat.card (proj ⁻¹' {w}) = 2 := by
  obtain ⟨p,rfl⟩ := onto w
  rw [fiber,Nat.card_coe_set_eq]
  exact ncard_pair (fun he => hw ((branch_iff p).mpr he))

theorem open_proj : IsOpenMap proj := by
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

/-- Separate the two sheets near each regular point before taking the
quotient, as in the lens projection's local-homeomorphism proof. -/
theorem local_proj : IsLocalHomeomorphOn proj (proj ⁻¹' branchᶜ) := by
  intro p hp
  have : Nonempty Solid := ⟨p⟩
  have hn : p ≠ flip p := fun he => hp ((branch_iff p).mpr he)
  obtain ⟨U,V,hu,hv,hp',hf,hd⟩ := t2_separation hn
  let D := U ∩ flip ⁻¹' V
  have ho : IsOpen D := hu.inter (hv.preimage flip.continuous)
  have hi : InjOn proj D := by
    intro a ha b hb he
    exact ((proj_eq a b).mp he).resolve_right fun eq =>
      disjoint_left.mp hd ha.1 (eq.symm ▸ (show flip b ∈ V from hb.2))
  exact ⟨OpenPartialHomeomorph.ofContinuousOpen (hi.toPartialEquiv proj D)
    proj.continuous.continuousOn open_proj ho,⟨hp',hf⟩,rfl⟩

theorem regular_cover : IsCoveringMapOn proj branchᶜ := by
  apply proj.continuous.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn _ local_proj
  intro w _
  obtain ⟨p,rfl⟩ := onto w
  rw [fiber]
  exact (finite_singleton _).insert _

end Pillow
