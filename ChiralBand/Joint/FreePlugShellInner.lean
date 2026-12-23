-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.FreePlugShell

@[expose] public section

noncomputable section
namespace FreePlug
open Topology Metric LensTower
open scoped ComplexConjugate
open scoped unitInterval

theorem cube_lift (z : ℂ) (e : z ^ 3 = 1) : ∃ h : H, root h = z := by
  let u : ℂˣ := Units.mk0 z (by intro h; simp [h] at e)
  let w : ↥(rootsOfUnity 3 ℂ) := ⟨u,(mem_rootsOfUnity' _ _).mpr e⟩
  refine ⟨cubeSubgroup.symm w,?_⟩
  exact congrArg (fun v : ↥(rootsOfUnity 3 ℂ) => (v.val : ℂ))
    (cubeSubgroup.apply_symm_apply w)

def label : Fin 3 ≃ ↥H := (Finite.equivFinOfCardEq cardH).symm

def inner (i : Fin 3) : C(S3,Shell) :=
  ⟨fun x => ⟨(x,0,root (label i)),by simp [rhs,root_cube]⟩,by fun_prop⟩

theorem inner_equiv (i : Fin 3) (h : H) (x : S3) : h • inner i x = inner i (twist h x) :=
  rfl

theorem inner_eq_iff (i j : Fin 3) (x y : S3) :
    inner i x = inner j y ↔ i = j ∧ x = y := by
  constructor
  · intro e
    exact ⟨label.injective (root_inj (congrArg (fun p : Shell => p.val.2.2) e)),
      congrArg (fun p : Shell => p.val.1) e⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem mem_inner_iff (p : Shell) : (∃ i x, inner i x = p) ↔ p.val.2.1 = 0 := by
  constructor
  · rintro ⟨i,x,rfl⟩; rfl
  · intro e
    obtain ⟨h,hh⟩ := cube_lift p.val.2.2 (by simpa [rhs,e] using p.prop)
    refine ⟨label.symm h,p.val.1,Subtype.ext (Prod.ext rfl (Prod.ext e.symm ?_))⟩
    change root (label (label.symm h)) = _
    rw [label.apply_symm_apply,hh]

end FreePlug
