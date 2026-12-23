-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PowerPair

@[expose] public section

/-! Use two half-planes to turn multiplication of the compressed
coordinates into addition on third homology. -/
noncomputable section
namespace FreePlug.Power
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology
open LensTower Chiral.Relative Chiral.Orient Detect
open scoped ComplexConjugate unitInterval

variable (s : Bool) (x y : C(S3,ℂ))

theorem trivial : pushThree (wrap s 1 y (fun _ _ => one_ne_zero)) = 0 := by
  let k : C(ℂ,S3) := ⟨fun w => radial s 1 w (fun _ => one_ne_zero),
    radial_cont s _ _ _ continuous_const continuous_id⟩
  have z : pushThree y = 0 := congrArg ModuleCat.Hom.hom
    ((contractibleHomology ℂ 3 (by decide)).eq_of_tgt (homologyMap (inc y) 3) 0)
  apply LinearMap.ext
  intro v
  change pushThree (k.comp y) v = 0
  rw [← push_comp,z,LinearMap.zero_apply,map_zero]

theorem wrap_eq {u v : C(S3,ℂ)} {hu : ∀ w, y w = 0 → u w ≠ 0}
    {hv : ∀ w, y w = 0 → v w ≠ 0} {w : S3} (e : u w = v w) :
    wrap s u y hu w = wrap s v y hv w :=
  radial_congr (h := hu w) (h' := hv w) e rfl

theorem separate (u v : C(S3,ℂ))
    (hu : ∀ w, y w = 0 → u w ≠ 0) (hv : ∀ w, y w = 0 → v w ≠ 0)
    (a : ∀ w, 0 < 2 + 4*(x w).re - 1 → u w = 1)
    (b : ∀ w, 0 < 2 + 4*(-x w).re - 1 → v w = 1) :
    pushThree (wrap s (u*v) y (fun w e => mul_ne_zero (hu w e) (hv w e))) =
      pushThree (wrap s u y hu) + pushThree (wrap s v y hv) := by
  let U := {w | 0 < 2 + 4*(-x w).re - 1}
  let T := {w | 0 < 2 + 4*(x w).re - 1}
  have cover : U ∪ T = Set.univ := by
    apply Set.eq_univ_of_forall
    intro w
    change 0 < 2 + 4*(-x w).re - 1 ∨ 0 < 2 + 4*(x w).re - 1
    rw [Complex.neg_re]
    by_contra! z
    linarith
  have e := sum_push U T (isOpen_lt continuous_const (by fun_prop))
    (isOpen_lt continuous_const (by fun_prop)) cover
    (wrap s (u*v) y (fun w e => mul_ne_zero (hu w e) (hv w e)))
    (wrap s 1 y (fun _ _ => one_ne_zero)) (wrap s u y hu) (wrap s v y hv)
    (by intro w h; constructor <;> apply wrap_eq
        · simp [b w h]
        · exact (b w h).symm)
    (by intro w h; constructor <;> apply wrap_eq
        · simp [a w h]
        · exact (a w h).symm)
  have t := congrArg ModuleCat.Hom.hom e
  rw [ModuleCat.hom_add,ModuleCat.hom_add] at t
  exact (add_zero _).symm.trans (by rw [← trivial s y]; exact t)

end FreePlug.Power
