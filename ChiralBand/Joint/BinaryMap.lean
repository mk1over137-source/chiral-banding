-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.BinaryProduct

@[expose] public section

/-! A symmetric map from the product of two projective lines to the Hopf cone.
Each coordinate line through ([1:0],[1:0]) maps by the inclusion of the cap. -/
noncomputable section
namespace Chiral.Pinch.Hopf.Binary
open FreePlug LensTower Topology

theorem same_ray {x y : S3} (e : hopf x = hopf y) :
    ∃ c : ℂ, c • y.val = x.val := by
  change point (x.val 0) (x.val 1) _ = point (y.val 0) (y.val 1) _ at e
  rw [Subtype.ext_iff,← planeIn_injective.eq_iff,stripped,stripped] at e
  obtain ⟨c,h⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _
    (vec_ne (unit_ne x)) (vec_ne (unit_ne y))).mp e
  exact ⟨c,A2.veq (congrFun h 0) (congrFun h 1)⟩

theorem factors : Function.FactorsThrough mul (hopf.prodMap hopf) := by
  rintro ⟨x,y⟩ ⟨z,w⟩ e
  change (hopf x,hopf y) = (hopf z,hopf w) at e
  obtain ⟨c,hc⟩ := same_ray (congrArg Prod.fst e)
  obtain ⟨d,hd⟩ := same_ray (congrArg Prod.snd e)
  have hx : c • z.val ≠ 0 := hc ▸ (Detect.unitIn x).prop
  have hy : d • w.val ≠ 0 := hd ▸ (Detect.unitIn y).prop
  have h := form_smul (u := z.val) (v := w.val) c d (Detect.unitIn z).prop (Detect.unitIn w).prop hx hy
  simp only [hc,hd] at h
  exact h

theorem pair_quotient : IsQuotientMap (hopf.prodMap hopf) := by
  refine IsQuotientMap.of_surjective_continuous ?_ (hopf.prodMap hopf).continuous
  rintro ⟨a,b⟩
  obtain ⟨x,rfl⟩ := hopf_onto a
  obtain ⟨y,rfl⟩ := hopf_onto b
  exact ⟨(x,y),rfl⟩

def F : C(↥Proj.line × ↥Proj.line,Cone hopf) := pair_quotient.lift mul factors

theorem F_apply (x y : S3) : F (hopf x,hopf y) = lin x y :=
  DFunLike.congr_fun (pair_quotient.lift_comp mul factors) (x,y)

theorem F_comm (x y : ↥Proj.line) : F (x,y) = F (y,x) := by
  obtain ⟨a,rfl⟩ := hopf_onto x
  obtain ⟨b,rfl⟩ := hopf_onto y
  rw [F_apply,F_apply]
  exact form_comm _ _

def p : ↥Proj.line := point 1 0 (by simp)

def left : C(↥Proj.line,↥Proj.line × ↥Proj.line) :=
  ⟨fun x => (x,p),continuous_id.prodMk continuous_const⟩

def right : C(↥Proj.line,↥Proj.line × ↥Proj.line) :=
  ⟨fun x => (p,x),continuous_const.prodMk continuous_id⟩

theorem at_p (x y : S3) (e : hopf y = p) : lin x y = includeCap hopf (hopf x) := by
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

theorem F_left : F.comp left = includeCap hopf := by
  apply ContinuousMap.ext
  intro a
  obtain ⟨x,rfl⟩ := hopf_onto a
  obtain ⟨y,hy⟩ := hopf_onto p
  change F (hopf x,p) = includeCap hopf (hopf x)
  rw [← hy,F_apply,at_p x y hy]

theorem F_right : F.comp right = includeCap hopf :=
  ContinuousMap.ext fun x => (F_comm p x).trans (DFunLike.congr_fun F_left x)

end Chiral.Pinch.Hopf.Binary
