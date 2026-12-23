-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.HopfPDegree

@[expose] public section

/-! The characteristic disk of the Hopf cone in the same complex coordinates.
The cone relation collapses exactly the ambiguity in the polar coordinates at zero. -/
noncomputable section
namespace Chiral.Pinch.Hopf
open FreePlug FreePlug.Surfaces LensTower Proj
open Topology DoubleCyl Metric
open scoped unitInterval

abbrev Ball4 := ↥(closedBall (0 : V) 1)

theorem polar_norm (x : S3) (t : I) : ‖t.val • x.val‖ = t.val := by
  rw [norm_smul,Real.norm_of_nonneg t.prop.1,mem_sphere_zero_iff_norm.mp x.prop,mul_one]

def polar : C(S3 × I,Ball4) :=
  ⟨fun z => ⟨z.2.val • z.1.val, mem_closedBall_zero_iff.mpr
    ((polar_norm z.1 z.2).trans_le z.2.prop.2)⟩,by fun_prop⟩

theorem polar_onto : Function.Surjective polar := by
  intro x
  by_cases e : x.val = 0
  · refine ⟨(Detect.back (axis 0),0),Subtype.ext ?_⟩
    exact (zero_smul ℝ _).trans e.symm
  refine ⟨(Detect.back ⟨x.val,e⟩,⟨‖x.val‖,norm_nonneg _,mem_closedBall_zero_iff.mp x.prop⟩),
    Subtype.ext ?_⟩
  exact smul_inv_smul₀ (norm_ne_zero_iff.mpr e) x.val

theorem polar_quotient : IsQuotientMap polar :=
  IsQuotientMap.of_surjective_continuous polar_onto polar.continuous

def ray : C(S3 × I,Cone hopf) := ⟨mid (pt S3) hopf,mid_cont _ _⟩

theorem ray_factors : Function.FactorsThrough ray polar := by
  rintro ⟨x,t⟩ ⟨y,s⟩ e
  have h : t.val • x.val = s.val • y.val := congrArg Subtype.val e
  have ht : t = s := Subtype.ext ((polar_norm x t).symm.trans
    ((congrArg norm h).trans (polar_norm y s)))
  subst s
  by_cases hz : t.val = 0
  · have ht : t = 0 := Subtype.ext hz
    subst t
    change mid (pt S3) hopf (x,0) = mid (pt S3) hopf (y,0)
    rw [mid_zero,mid_zero]
  have hx : x = y := Subtype.ext ((inv_smul_smul₀ hz x.val).symm.trans
    ((congrArg (fun v : V => t.val⁻¹ • v) h).trans (inv_smul_smul₀ hz y.val)))
  rw [hx]

def disk : C(Ball4,Cone hopf) := polar_quotient.lift ray ray_factors

theorem disk_polar (x : S3) (t : I) : disk (polar (x,t)) = mid (pt S3) hopf (x,t) :=
  DFunLike.congr_fun (polar_quotient.lift_comp ray ray_factors) (x,t)

theorem disk_edge (x : S3) :
    disk ⟨x.val,mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp x.prop).le⟩ =
      includeCap hopf (hopf x) := by
  have e : (⟨x.val,mem_closedBall_zero_iff.mpr
      (mem_sphere_zero_iff_norm.mp x.prop).le⟩ : Ball4) = polar (x,1) :=
    Subtype.ext (one_smul ℝ x.val).symm
  rw [e,disk_polar,mid_one]
  rfl

theorem hopf_onto : Function.Surjective hopf := by
  intro x
  obtain ⟨v,hv⟩ := FreePlug.quotient.surjective x.val
  have h : (!₂[v.val 0,v.val 1] : V) ≠ 0 := by
    intro e
    have a : v.val 0 = 0 := congrArg (fun u : V => u 0) e
    have b : v.val 1 = 0 := congrArg (fun u : V => u 1) e
    have k := Proj.mass_pos v
    simp [Proj.mass,Proj.flat,Fin.sum_univ_three,a,b] at k
  refine ⟨Detect.back ⟨_,h⟩,?_⟩
  rw [hopf_back]
  have he : retract (q v) = x := by rw [hv]; exact retract_first x
  exact he

end Chiral.Pinch.Hopf
