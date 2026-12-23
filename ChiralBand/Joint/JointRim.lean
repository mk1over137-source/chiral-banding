-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.JointAtlas
public import ChiralBand.Joint.FreePlugShellCollar

@[expose] public section

/-! Descend the outer collar through the free action, retaining every time slice. -/
noncomputable section
namespace Chiral.Joint
open Topology Set DoubleCyl LensTower FreePlug GlueCover Cap
open scoped unitInterval

def lensTime : C(L3 × I,L9 × I) := lens.prodMap (ContinuousMap.id I)

theorem lensTime_quot : IsQuotientMap lensTime := by
  refine IsQuotientMap.of_surjective_continuous ?_ lensTime.continuous
  rintro ⟨x,t⟩
  obtain ⟨y,rfl⟩ := quotientProject.surjective x
  exact ⟨(y,t),rfl⟩

def projected : C(L3 × I,Lower) :=
  FreePlug.π.comp ⟨fun x => left _ _ (outerCollar x),(left_cont _ _).comp outerCollar.continuous⟩

theorem projected_factors : Function.FactorsThrough projected lensTime := by
  rintro ⟨x,s⟩ ⟨y,t⟩ e
  obtain ⟨a,rfl⟩ := Prod.mk.inj (show (project x,s) = (project y,t) from e)
  obtain ⟨k,rfl⟩ := lensCover.apply_eq_iff_mem_orbit.mp a
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective k
  obtain ⟨h,he⟩ := cube_lift ((g.val : ℂ)^3) (by
    rw [← pow_mul]
    exact (mem_rootsOfUnity' _ _).mp g.prop)
  change FreePlug.π (left _ _ (outerCollar (rotate g y,s))) =
    FreePlug.π (left _ _ (outerCollar (y,s)))
  rw [← outerCollar_equiv g h he,← smul_left]
  exact quot_smul H _ _ _ _

def lowerBand : C(L9 × I,Lower) := lensTime_quot.lift projected projected_factors

theorem lower_apply (x : L3) (s : I) : lowerBand (project x,s) = projected (x,s) :=
  DFunLike.congr_fun (lensTime_quot.lift_comp projected projected_factors) (x,s)

theorem lower_inj : Function.Injective lowerBand := by
  rintro ⟨a,s⟩ ⟨b,t⟩ e
  obtain ⟨x,rfl⟩ := quotientProject.surjective a
  obtain ⟨y,rfl⟩ := quotientProject.surjective b
  rw [lower_apply,lower_apply] at e
  obtain ⟨h,he⟩ := (quot_eq H (seams inner) (seams face)
    (left _ _ (outerCollar (x,s))) (left _ _ (outerCollar (y,t)))).mp e
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (root h) (by decide : 0 < 3)
  let g : G := rootsOfUnity.mkOfPowEq z (by
    rw [show 9 = 3 * 3 from rfl,pow_mul,hz,root_cube])
  rw [smul_left,outerCollar_equiv g h hz.symm] at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (outerCollar_closed.injective (Sum.inl.inj he))
  exact Prod.ext (lensCover.map_smul (g : LensTower.C)).symm rfl

theorem lower_open : IsOpen {a | ∃ x t, t ≠ 1 ∧ lowerBand (x,t) = a} := by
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
    obtain ⟨x,rfl⟩ := quotientProject.surjective u
    exact ⟨_,⟨_,⟨x,t,ht,rfl⟩,rfl⟩,(lower_apply x t).symm⟩
  · rintro ⟨_,⟨_,⟨x,t,ht,rfl⟩,rfl⟩,rfl⟩
    exact ⟨project x,t,ht,lower_apply x t⟩

def lowerSleeve : Sleeve lowRim where
  map := lowerBand
  injective := lower_inj
  zero := by
    intro a
    obtain ⟨x,rfl⟩ := quotientProject.surjective a
    rw [lower_apply]
    change FreePlug.π (left _ _ (outerCollar (x,0))) = lowRim (lens x)
    rw [outerCollar_zero,capComm]
    rfl
  opened := lower_open

end Chiral.Joint
