-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.FreePlugShellCone
public import ChiralBand.Joint.FreePlugShellCollar

@[expose] public section

/-! Remove the cutoff from the cylinder by shrinking the two constant collars.
The image is the bare cylinder, with z³ = 1−t + tuv. -/
noncomputable section
namespace FreePlug
open Topology Metric LensTower
open scoped ComplexConjugate
open scoped unitInterval
namespace A2
open Filter

def F (x : S3) (a : ℝ) := 1 - (a : ℂ) + (a : ℂ) * (x.val 0*x.val 1)
abbrev Bare := {p : S3 × I × ℂ // p.2.2 ^ 3 = F p.1 p.2.1.val}
abbrev Lower := {p : Bare // 0 < p.val.2.1.val}

def bareMap : C(Shell,Bare) :=
  ⟨fun p => ⟨(p.val.1,⟨cutoff (height p),cutoff_bounds _⟩,p.val.2.2),p.prop⟩,by fun_prop⟩

def sectionTime (t : I) : I := ⟨(t.val + 1)/3,by
  constructor <;> linarith [t.prop.1,t.prop.2]⟩

theorem section_cutoff (t : I) : cutoff (sectionTime t) = t.val := by
  change min 1 (max 0 (3*((t.val+1)/3)-1)) = t.val
  rw [show 3*((t.val+1)/3)-1 = t.val by ring,max_eq_right t.prop.1,min_eq_right t.prop.2]

def bareSection : C(Bare,Shell) :=
  ⟨fun p => ⟨(p.val.1,sectionTime p.val.2.1,p.val.2.2),by
    change p.val.2.2 ^ 3 = F p.val.1 (cutoff (sectionTime p.val.2.1))
    rw [section_cutoff]; exact p.prop⟩,by unfold sectionTime; fun_prop⟩

def shrinkTime (s t : I) : I := ⟨(1-s.val)*t.val + s.val*((cutoff t+1)/3),by
  obtain ⟨a,b⟩ := cutoff_bounds t
  constructor
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr s.prop.2) t.prop.1)
      (mul_nonneg s.prop.1 (by positivity))
  · nlinarith [mul_nonneg (sub_nonneg.mpr s.prop.2) (sub_nonneg.mpr t.prop.2),
      mul_le_mul_of_nonneg_left b s.prop.1,s.prop.1]⟩

theorem cutoff_shrink (s t : I) : cutoff (shrinkTime s t) = cutoff t := by
  change min 1 (max 0 (3*((1-s.val)*t.val + s.val*((cutoff t+1)/3))-1)) = cutoff t
  by_cases h : 3*t.val-1 ≤ 0
  · have e : cutoff t = 0 := by unfold cutoff; rw [max_eq_left h,min_eq_right zero_le_one]
    rw [e,max_eq_left (by nlinarith [mul_nonneg (sub_nonneg.mpr s.prop.2) (neg_nonneg.mpr h)]),
      min_eq_right zero_le_one]
  by_cases k : 1 ≤ 3*t.val-1
  · have e : cutoff t = 1 := min_eq_left (le_max_of_le_right k)
    rw [e]
    exact min_eq_left (le_max_of_le_right (by
      nlinarith [mul_nonneg (sub_nonneg.mpr s.prop.2) (sub_nonneg.mpr k)]))
  have e : cutoff t = 3*t.val-1 := by
    unfold cutoff
    rw [max_eq_right (by linarith),min_eq_right (by linarith)]
  rw [e,show 3*((1-s.val)*t.val + s.val*((3*t.val-1+1)/3))-1 = 3*t.val-1 by ring]
  exact e

theorem shellBoundOfBare (a : rankAt Bare 2 2) : rankAt Shell 2 2 := by
  refine dominated bareMap bareSection (ContinuousMap.Homotopic.symm ⟨?_⟩) a
  exact { toFun := fun x => slide x.2 (shrinkTime x.1 (height x.2)) (cutoff_shrink _ _)
          continuous_toFun := by unfold slide shrinkTime; fun_prop
          map_zero_left := fun x => by
            refine Subtype.ext (Prod.ext rfl (Prod.ext (Subtype.ext ?_) rfl))
            change (1-(0:ℝ))*(height x).val + 0*_ = (height x).val
            ring
          map_one_left := fun x => by
            refine Subtype.ext (Prod.ext rfl (Prod.ext (Subtype.ext ?_) rfl))
            change (1-(1:ℝ))*(height x).val + 1*((cutoff (height x)+1)/3) = (cutoff (height x)+1)/3
            ring }

end A2
end FreePlug
