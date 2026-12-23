-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.GlobalEval
public import ChiralBand.Joint.OrientCap
public import ChiralBand.Joint.LowerChain

@[expose] public section

/-! The collar correction in the cone formula contributes nothing on a closed chain.
We never require the chosen singular chain homotopy to be natural in its space. -/
noncomputable section
namespace Chiral.LocalLift
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CapHomology Pinch Relative Orient DoubleCyl
open scoped unitInterval

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def ev (X : Type) [TopologicalSpace X] : Cn X 4 →+ H4 X where
  toFun v := (v ≫ Attach.extend4 X).hom (1 : ℚ)
  map_zero' := by rw [Limits.zero_comp]; rfl
  map_add' x y := by rw [Preadditive.add_comp]; rfl

theorem ev_cycle (x : Cn X 4) (h : bd x = 0) : ev X x = class4 x h := by
  change (x ≫ Attach.extend4 X).hom (1 : ℚ) = _
  rw [Attach.extend4_cycle x h]
  rfl

theorem ev_push (g : C(X,Y)) (x : Cn X 4) (h : bd x = 0) :
    ev Y (send g x) = push4 g (ev X x) := by
  rw [ev_cycle x h]
  exact Attach.eval_push g x h

def along (q : C(X,Y)) : C(X × I,Y × I) :=
  ⟨fun w => (q w.1,w.2),(q.continuous.comp continuous_fst).prodMk continuous_snd⟩

theorem bd_along (q : C(X,Y)) (z : Cn X 3) (hz : bd z = 0) :
    bd (send (along q) (collar z) - collar (send q z)) = 0 := by
  have he : bd (send q z) = 0 := by rw [bd_send,hz]; simp [send]
  have h (t : I) : (along q).comp (slice X t) = (slice Y t).comp q := rfl
  rw [bd_sub,bd_send,bd_collar _ hz,bd_collar _ he,send_sub]
  simp only [send_comp,h,sub_self]

theorem radial_zero (g : C(X,Y)) (v : H4 (X × I)) : push4 (radial g) v = 0 := by
  let a : C(X × I, Cone g) := ContinuousMap.const _ (vertex g)
  let h : TopCat.Homotopy (TopCat.ofHom a) (TopCat.ofHom (radial g)) :=
    { toFun := fun x => radial g (x.2.1,x.1 * x.2.2)
      continuous_toFun := (radial g).continuous.comp (by fun_prop)
      map_zero_left := by
        rintro ⟨l,t⟩
        change radial g (l,0*t) = vertex g
        rw [zero_mul,radial,ContinuousMap.coe_mk,delay_zero,mid_zero]; rfl
      map_one_left := by
        rintro ⟨l,t⟩
        change radial g (l,1*t) = _
        rw [one_mul]; rfl }
  exact (ConcreteCategory.congr_hom
    (TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor h Q 4) v).symm.trans
      (push4_const _ _)
end Chiral.LocalLift
