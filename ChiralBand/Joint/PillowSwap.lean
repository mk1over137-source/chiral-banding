-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PillowBoundary

@[expose] public section

/-!
# Exchanging the two torus factors on the ball

The cylinder J × PlaneDisk is literally the unit ball for the sup norm
on ℝ × ℂ. Coning the boundary exchange `rotate` with this norm gives an
involution `turn` of the ball. On the boundary it swaps the two circle
coordinates (`turn_boundary`). The set `other` is the image of the two
straight branch arcs under `turn`.
-/
noncomputable section
namespace Pillow
open CapHomology (S1)
open CapHomology.RealHandle Topology
open scoped unitInterval ComplexConjugate

open Set
abbrev Space := ℝ × ℂ

def val (p : Ball) : Space := (p.1.val,p.2.val)

theorem val_inj : Function.Injective val := fun _ _ h =>
  Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

theorem val_bound (p : Ball) : ‖val p‖ ≤ 1 := by
  rw [Prod.norm_def,Real.norm_eq_abs]
  exact max_le (abs_le.mpr p.1.property) (mem_closedBall_zero_iff.mp p.2.property)

def pack (w : Space) (h : ‖w‖ ≤ 1) : Ball :=
  (⟨w.1,abs_le.mp (by rw [← Real.norm_eq_abs]; exact (norm_fst_le w).trans h)⟩,
   ⟨w.2,mem_closedBall_zero_iff.mpr ((norm_snd_le w).trans h)⟩)

theorem onWall (p : Ball) : ‖val p‖ = 1 ↔ p ∈ wall := by
  rw [Prod.norm_def,Real.norm_eq_abs]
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

theorem wall_norm (w : wall) : ‖val w.val‖ = 1 := (onWall w.val).mpr w.property

theorem cone_norm (w : wall) (r : I) : ‖r.val • val w.val‖ = r.val := by
  rw [norm_smul,Real.norm_of_nonneg r.property.1,wall_norm,mul_one]

def cone : C(↥wall × I,Ball) :=
  ⟨fun p => pack (p.2.val • val p.1.val) ((cone_norm _ _).le.trans p.2.property.2),
    by unfold pack val; fun_prop⟩

theorem end_cone (w : wall) : cone (w,1) = w.val :=
  val_inj (one_smul ℝ _)

theorem cone_eq (w z : wall) (r t : I) :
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

theorem cone_onto : Function.Surjective cone := by
  intro p
  by_cases hp : val p = 0
  · refine ⟨(mark (point,point),0), val_inj ?_⟩
    exact (zero_smul ℝ _).trans hp.symm
  have hn := norm_ne_zero_iff.mpr hp
  have hu : ‖‖val p‖⁻¹ • val p‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ hn]
  let q := pack _ hu.le
  let z : wall := ⟨q,(onWall q).mp hu⟩
  exact ⟨(z,⟨‖val p‖,norm_nonneg _,val_bound p⟩),val_inj (smul_inv_smul₀ hn _)⟩

instance wallCompact : CompactSpace ↥wall := isCompact_iff_compactSpace.mp wall_closed.isCompact

theorem cone_quotient : IsQuotientMap cone := .of_surjective_continuous cone_onto cone.continuous

def coneSwitch : C(↥wall × I,Ball) :=
  ⟨fun z => cone (rotate z.1,z.2),by fun_prop⟩

theorem cone_factors : Function.FactorsThrough coneSwitch cone := by
  rintro ⟨w,r⟩ ⟨z,t⟩ h
  obtain ⟨he,h'⟩ := (cone_eq w z r t).mp h
  exact (cone_eq (rotate w) (rotate z) r t).mpr ⟨he,h'.imp_right (congrArg rotate)⟩

def extend := cone_quotient.lift coneSwitch cone_factors

theorem extend_cone (w : wall) (r : I) : extend (cone (w,r)) = cone (rotate w,r) :=
  lift_apply cone_quotient coneSwitch cone_factors (w,r)

theorem extend_twice (p : Ball) : extend (extend p) = p := by
  obtain ⟨⟨w,r⟩,rfl⟩ := cone_onto p
  rw [extend_cone,extend_cone,rotate_twice]

def turn : Ball ≃ₜ Ball where
  toFun := extend
  invFun := extend
  left_inv := extend_twice
  right_inv := extend_twice
  continuous_toFun := extend.continuous
  continuous_invFun := extend.continuous

@[simp] theorem turn_twice (p : Ball) : turn (turn p) = p := extend_twice p

theorem turn_wall (w : wall) : turn w.val = (rotate w).val := by
  change extend w.val = _
  rw [← end_cone w,extend_cone,end_cone]

theorem turn_boundary (z : Torus) : turn (boundary z) = boundary z.swap :=
  (turn_wall (mark z)).trans (congrArg Subtype.val (rotate_mark z))

theorem turn_wall_iff (p : Ball) : turn p ∈ wall ↔ p ∈ wall := by
  have ht (q : Ball) (hq : q ∈ wall) : turn q ∈ wall :=
    (turn_wall ⟨q,hq⟩).symm ▸ (rotate ⟨q,hq⟩).property
  exact ⟨fun h => by simpa using ht _ h,ht p⟩

def other : Set Ball := turn '' branch

end Pillow
