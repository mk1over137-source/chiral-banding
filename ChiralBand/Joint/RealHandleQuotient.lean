-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.RealHandleCover

@[expose] public section

/-!
# The actual adjunction of ordinary two-handles

For any embedding of k solid tori in L, take the disjoint union of L × I and
k copies of the product of a square with the round closed disk. Identify
each point on the attaching face of a handle with its image at time one.
The normal form below is only a description of the equivalence relation.
The topology is the quotient topology of the disjoint union.
-/
noncomputable section
open Topology unitInterval
namespace CapHomology.RealHandle

namespace Ordinary

abbrev Core := Metric.closedBall (0 : SphereCuts.R 2) 1
abbrev Handles (k : ℕ) := (Fin k × Disk) × Core
abbrev Pieces (L : Type) (k : ℕ) := (L × I) ⊕ Handles k

variable {L : Type} [TopologicalSpace L] {k : ℕ}

theorem normAngle (z : S1) : ‖z.val‖ = 1 := mem_sphere_zero_iff_norm.mp z.property

def polar (z : S1) (r : I) : Core :=
  ⟨r.val • z.val, mem_closedBall_zero_iff.mpr (by
    rw [norm_smul,Real.norm_of_nonneg r.property.1,normAngle,mul_one]
    exact r.property.2)⟩

@[simp] theorem norm_polar (z : S1) (r : I) : ‖(polar z r).val‖ = r.val := by
  change ‖r.val • z.val‖ = _
  rw [norm_smul,Real.norm_of_nonneg r.property.1,normAngle,mul_one]

@[simp] theorem polar_boundary (z : S1) : (polar z 1).val = z.val := one_smul ℝ _

theorem polar_eq (z w : S1) (r s : I) :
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

theorem polar_onto (x : Core) : ∃ (z : S1) (r : I), polar z r = x := by
  by_cases h : x.val = 0
  · exact ⟨point,0,Subtype.ext ((zero_smul ℝ point.val).trans h.symm)⟩
  have hn := norm_ne_zero_iff.mpr h
  have hs : ‖x.val‖⁻¹ • x.val ∈ Metric.sphere (0 : SphereCuts.R 2) 1 := by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ hn]
  exact ⟨⟨_,hs⟩,⟨‖x.val‖,norm_nonneg _,mem_closedBall_zero_iff.mp x.property⟩,
    Subtype.ext (smul_inv_smul₀ hn x.val)⟩

def wrap (k : ℕ) : C(Face k × I,Handles k) :=
  ⟨fun x => (x.1.1,polar x.1.2 x.2), by unfold polar; fun_prop⟩

theorem wrapOnto (k : ℕ) : Function.Surjective (wrap k) := by
  rintro ⟨u,x⟩
  obtain ⟨z,r,rfl⟩ := polar_onto x
  exact ⟨((u,z),r),rfl⟩

theorem wrapQuotient (L : Type) [TopologicalSpace L] (k : ℕ) :
    IsQuotientMap (Sum.map (id : L × I → _) (wrap k)) :=
  (IsClosedMap.id.sumMap (wrap k).continuous.isClosedMap).isQuotientMap
    (continuous_id.sumMap (wrap k).continuous) (Function.surjective_id.sumMap (wrapOnto k))

variable (a : C(Face k,L))

/-- Boundary points have their collar representative. Interior points retain
their original representative. -/
def normal (x : Handles k) : Pieces L k :=
  if h : ‖x.2.val‖ = 1 then
    .inl (a (x.1,⟨x.2.val,mem_sphere_zero_iff_norm.mpr h⟩),1)
  else .inr x

theorem normal_injective (ha : Function.Injective a) : Function.Injective (normal a) := by
  intro x y h
  unfold normal at h
  split at h <;> split at h
  · have eq := ha (congrArg Prod.fst (Sum.inl.inj h))
    exact Prod.ext (congrArg (fun z : Face k => z.1) eq) (Subtype.ext (congrArg (fun z : Face k => z.2.val) eq))
  · contradiction
  · contradiction
  · exact Sum.inr.inj h

theorem normal_wall (z : Face k) : normal a (wrap k (z,1)) = .inl (a z,1) := by
  change normal a (z.1,polar z.2 1) = _
  unfold normal
  simp only [polar_boundary,normAngle,dite_eq_left]

theorem normal_seam (x : L × I) (z : Face k) (r : I) :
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

theorem project_eq (x y : Pieces L k) :
    project a x = project a y ↔ representative a x = representative a y := Quotient.eq

theorem projectQuotient : IsQuotientMap (project a) := isQuotientMap_quotient_mk'

/-- The ordinary quotient has the polar adjunction data used in the cover proof. -/
def adjunction (ha : IsEmbedding a) : Adjunction (Trace a) L k where
  collar := ⟨fun x => project a (.inl x), (project a).continuous.comp continuous_inl⟩
  handle := ⟨fun p => project a (.inr (wrap k p)),
    (project a).continuous.comp (continuous_inr.comp (wrap k).continuous)⟩
  attach := a
  solidTori := ha
  quotient := by
    convert (projectQuotient a).comp (wrapQuotient L k) using 1
    funext p
    cases p <;> rfl
  embedded := by
    intro x y h
    exact Sum.inl.inj ((project_eq a (.inl x) (.inl y)).mp h)
  seam := fun x z r => (project_eq a (.inl x) (.inr (wrap k (z,r)))).trans (normal_seam a x z r)
  polar := by
    intro z r w s
    refine (project_eq a (.inr (wrap k (z,r))) (.inr (wrap k (w,s)))).trans ?_
    refine (normal_injective a ha.injective).eq_iff.trans ?_
    change (z.1,polar z.2 r) = (w.1,polar w.2 s) ↔ _
    rw [Prod.mk.injEq,polar_eq,and_left_comm]

end Ordinary
end CapHomology.RealHandle
