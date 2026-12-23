-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PillowProjection

@[expose] public section

/-!
# Marked pillowcase boundary

The preimage of the full boundary of the solid cylinder is precisely the
radius-one torus in the chosen filling coordinates. Its only identifications
are simultaneous conjugation. Thus exchange of the angular parameters
induces an involution of the boundary, exchanging the two filling slopes.
-/
noncomputable section
namespace Pillow
open CapHomology (S1)
open CapHomology.RealHandle Topology
open scoped unitInterval ComplexConjugate

open Set
abbrev Torus := S1 × S1

def rim : C(Torus,Solid) := ⟨fun z => ((0,Dual.standard.q (z.1,1)),z.2),by fun_prop⟩
def boundary : C(Torus,Ball) := proj.comp rim
def reflect (z : Torus) := (bar z.1,bar z.2)

theorem rim_inj : Function.Injective rim := by
  rintro ⟨s,t⟩ ⟨s',t'⟩ h
  exact Prod.ext (((Dual.standard.eq s 1 s' 1).mp
    (congrArg (fun z : Solid => z.1.2) h)).2.resolve_left one_ne_zero)
    (congrArg (fun z : Solid => z.2) h)

theorem rim_flip (z : Torus) : rim (reflect z) = flip (rim z) := by
  apply axes.injective
  rw [show axes (flip (rim z)) =
    ((axes (rim z)).1,neg (axes (rim z)).2.1,(axes (rim z)).2.2⁻¹) from
    axes.apply_symm_apply _]
  change ((square (Dual.standard.q (bar z.1,1))).1,(square (Dual.standard.q (bar z.1,1))).2,
    PiHandle.roundCircle (bar z.2)) = _
  rw [square_bar,round_bar]
  rfl

theorem boundary_eq (z w : Torus) :
    boundary z = boundary w ↔ z = w ∨ z = reflect w := by
  change proj (rim z) = proj (rim w) ↔ _
  rw [proj_eq,← rim_flip,rim_inj.eq_iff,rim_inj.eq_iff]

theorem branched_rim (z : Torus) :
    boundary z ∈ branch ↔ z = reflect z := by
  change proj (rim z) ∈ branch ↔ _
  rw [branch_iff,← rim_flip,rim_inj.eq_iff]

theorem abs_one (r : J) : |r.val| = 1 ↔ r.val^2 = 1 := by
  rw [← sq_abs]
  exact ⟨fun h => by rw [h,one_pow],fun h =>
    (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [h,one_pow])⟩

theorem edge (r : J) (z : Circle) : ‖(fold (r,z)).val‖ = 1 ↔ |r.val| = 1 := by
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

theorem wall_closed : IsClosed wall :=
  (isClosed_eq (by fun_prop : Continuous (fun w : Ball => |w.1.val|)) continuous_const).union
    (isClosed_eq (by fun_prop : Continuous (fun w : Ball => ‖w.2.val‖)) continuous_const)

theorem square_edge (d : Disk) : ‖plain (square d)‖ = 1 ↔
    |(square d).1.val| = 1 ∨ |(square d).2.val| = 1 := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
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

theorem polar_wall (s t : S1) (r : I) :
    proj ((0,Dual.standard.q (s,r)),t) ∈ wall ↔ r = 1 := by
  let d := Dual.standard.q (s,r)
  change |(square d).1.val| = 1 ∨
    ‖(fold ((square d).2,PiHandle.roundCircle t)).val‖ = 1 ↔ _
  rw [edge,← square_edge]
  unfold d
  rw [square_apply,pre_norm]
  exact Subtype.val_injective.eq_iff (a := r) (b := (1:I))

theorem wall_preimage : proj ⁻¹' wall = range rim := by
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

theorem mark_onto : Function.Surjective mark := by
  rintro ⟨w,hw⟩
  obtain ⟨p,rfl⟩ := onto w
  have hp : p ∈ proj ⁻¹' wall := hw
  rw [wall_preimage] at hp
  obtain ⟨z,rfl⟩ := hp
  exact ⟨z,rfl⟩

theorem mark_quotient : IsQuotientMap mark :=
  .of_surjective_continuous mark_onto mark.continuous

theorem mark_eq (z w : Torus) : mark z = mark w ↔ z = w ∨ z = reflect w :=
  Subtype.val_injective.eq_iff.symm.trans (boundary_eq z w)

def switched : C(Torus,wall) := ⟨fun z => mark z.swap,mark.continuous.comp continuous_swap⟩

theorem switch_factors : Function.FactorsThrough switched mark := by
  intro z w h
  apply (mark_eq z.swap w.swap).mpr
  rcases (mark_eq z w).mp h with h|h
  · exact Or.inl (congrArg Prod.swap h)
  · exact Or.inr (congrArg Prod.swap h)

def descend := mark_quotient.lift switched switch_factors

theorem descend_mark (z : Torus) : descend (mark z) = mark z.swap :=
  lift_apply mark_quotient switched switch_factors z

theorem descend_twice (w : wall) : descend (descend w) = w := by
  obtain ⟨z,rfl⟩ := mark_onto w
  rw [descend_mark,descend_mark,Prod.swap_swap]

def rotate : wall ≃ₜ wall where
  toFun := descend
  invFun := descend
  left_inv := descend_twice
  right_inv := descend_twice
  continuous_toFun := descend.continuous
  continuous_invFun := descend.continuous

theorem rotate_mark (z : Torus) : rotate (mark z) = mark z.swap := descend_mark z

theorem rotate_twice (w : wall) : rotate (rotate w) = w := descend_twice w

end Pillow
