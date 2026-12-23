-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.GlueCover

@[expose] public section

/-! A group acting freely on the three pieces acts freely on the double
mapping cylinder. Equivariance of the two attaching maps gives continuity. -/
noncomputable section
namespace GlueCover
open Topology DoubleCyl
open scoped unitInterval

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

@[simp] theorem smul_left (i : G) (w : W) :
    i • left f g w = left f g (i • w) := rfl
@[simp] theorem smul_right (i : G) (a : A) :
    i • right f g a = right f g (i • a) := rfl
@[simp] theorem smul_center (i : G) (l : L) (t : J) :
    i • center f g l t = center f g (i • l) t := rfl

@[simp] theorem level_smul (i : G) (z : D f g) :
    level f g (i • z) = level f g z := by
  apply DoubleCyl.cases f g z <;> simp

scoped instance free [IsCancelSMul G W] [IsCancelSMul G A] [IsCancelSMul G L] :
    IsCancelSMul G (D f g) where
  right_cancel' i j x := by
    apply DoubleCyl.cases f g x
    · intro w e
      exact IsCancelSMul.right_cancel i j w (Sum.inl.inj e)
    · intro a e
      exact IsCancelSMul.right_cancel i j a (Sum.inl.inj (Sum.inr.inj e))
    · intro l t e
      exact IsCancelSMul.right_cancel i j l (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj e))).1

variable {f g} (hf : ∀ i : G, ∀ x, f (i • x) = i • f x)
    (hg : ∀ i : G, ∀ x, g (i • x) = i • g x)

include hf hg in
theorem smul_mid (i : G) (z : L × I) :
    i • mid f g z = mid f g (i • z.1,z.2) := by
  rcases z with ⟨l,t⟩
  by_cases h : t = 0
  · subst t; simp [hf]
  by_cases k : t = 1
  · subst t; simp [hg]
  simp [mid,h,k]

variable [ContinuousConstSMul G W] [ContinuousConstSMul G A] [ContinuousConstSMul G L]

include hf hg in
theorem continuousAction : ContinuousConstSMul G (D f g) where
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
theorem quot_eq (x y : D f g) :
    quotProj G f g x = quotProj G f g y ↔ ∃ i : G, i • x = y :=
  eq_comm.trans Quotient.eq

omit [ContinuousConstSMul G W] [ContinuousConstSMul G A] [ContinuousConstSMul G L] in
theorem quot_smul (i : G) (x : D f g) : quotProj G f g (i • x) = quotProj G f g x :=
  (quot_eq G f g x (i • x)).mpr ⟨i,rfl⟩ |>.symm

variable {G f g} [Finite G] [CompactSpace L] [CompactSpace W] [CompactSpace A]
    [T2Space L] [T2Space W] [T2Space A]
    [IsCancelSMul G L] [IsCancelSMul G W] [IsCancelSMul G A]

include hf hg in
theorem quotCover : IsQuotientCoveringMap (quotProj G f g) G := by
  let _ := continuousAction hf hg
  exact isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

include hf hg in
theorem quotDegree (hc : Nat.card G = 3) (x : Quotient (MulAction.orbitRel G (D f g))) :
    Nat.card (quotProj G f g ⁻¹' {x}) = 3 := by
  have H := quotCover hf hg
  obtain ⟨z,hz⟩ := H.toIsQuotientMap.surjective x
  exact (Nat.card_congr (H.fiberEquivGroup (x := x) ⟨z,hz⟩)).trans hc

end GlueCover
