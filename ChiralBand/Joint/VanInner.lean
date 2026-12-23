-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.VanRuling

@[expose] public section

/-! All three inner restrictions contract to one common projective point.
The central sheet is constant there. Each other sheet is in the affine
chart where the second homogeneous coordinate is nonzero. -/
noncomputable section
namespace FreePlug.Van
open LensTower
open scoped ComplexConjugate unitInterval
open Detect Chiral.Pinch Chiral.Pinch.Hopf

def pole : ↥Proj.line := point 1 0 (by simp)

theorem scale_inner (i : Fin 3) (x : S3) : scale (inner i x) = 1 := by
  simp [scale,c,inner,A2.cbrt]

theorem central {i : Fin 3} (h : root (label i) = 1) (x : S3) : ruling (inner i x) = pole := by
  have hq : quad (inner i x) = 3 := by
    rw [quad,scale_inner,show z (inner i x) = root (label i) from rfl,h]
    norm_num
  have hv : second (inner i x) = 0 := by simp [second,c,inner]
  have k : (quad (inner i x),second (inner i x)) ≠ (0 : ℂ × ℂ) := by
    rw [hq,hv]
    norm_num
  exact (image_last _ k).trans (point_eq_iff.mpr (by rw [hv]; ring))

def leftCoord (t : I) (x : S3) := 1 - (t.val : ℂ) + (t.val : ℂ) * x.val 0
def rightCoord (i : Fin 3) (t : I) := (t.val : ℂ) * (root (label i) - 1)

theorem valid {i : Fin 3} (h : root (label i) ≠ 1) (t : I) (x : S3) :
    (leftCoord t x,rightCoord i t) ≠ (0 : ℂ × ℂ) := by
  intro e
  have b : (t.val : ℂ) * (root (label i)-1) = 0 := congrArg Prod.snd e
  have k : (t.val : ℂ) = 0 := (mul_eq_zero.mp b).resolve_right (sub_ne_zero.mpr h)
  have a : leftCoord t x = 0 := congrArg Prod.fst e
  simp [leftCoord,k] at a

def contraction (i : Fin 3) :
    (ContinuousMap.const S3 pole).Homotopy (ruling.comp (inner i)) := by
  by_cases h : root (label i) = 1
  · exact { toFun := fun _ => pole
            continuous_toFun := continuous_const
            map_zero_left := fun _ => rfl
            map_one_left := fun x => (central h x).symm }
  refine { toFun := fun y => point _ _ (valid h y.1 y.2)
           continuous_toFun := ?_
           map_zero_left := ?_
           map_one_left := ?_ }
  · exact point_cont (x := fun y : I × S3 => leftCoord y.1 y.2)
      (y := fun y => rightCoord i y.1) (by unfold leftCoord; fun_prop)
      (by unfold rightCoord; fun_prop) (fun y => valid h y.1 y.2)
  · intro x
    exact point_eq_iff.mpr (by simp [leftCoord,rightCoord])
  · intro x
    have d : diff (inner i x) = root (label i) - 1 := by rw [diff,scale_inner]; rfl
    have k : (u (inner i x),diff (inner i x)) ≠ (0 : ℂ × ℂ) :=
      fun e => sub_ne_zero.mpr h (d.symm.trans (congrArg Prod.snd e))
    refine Eq.trans ?_ (image_first _ k).symm
    apply point_eq_iff.mpr
    rw [d,show u (inner i x) = x.val 0 from rfl]
    simp [leftCoord,rightCoord]

end FreePlug.Van
