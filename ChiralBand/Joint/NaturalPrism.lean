-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.CapMeshNatural
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

@[expose] public section

/-! A prism on a small simplex stays in the corresponding homotopy tube.
The claim holds for arbitrary singular chains and in every degree. -/
noncomputable section
namespace CapHomology.Mesh
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Simplicial
open MonoidalCategory CartesianMonoidalCategory Universal Cuts

namespace Prism
variable {X : TopCat.{0}} {n : ℕ}

/-- The i-th prism simplex before evaluation by a homotopy. -/
def base (z : simplices X _⦋n⦌) (i : Fin (n+1)) : simplices (X ⊗ TopCat.I) _⦋n+1⦌ :=
  (Functor.LaxMonoidal.μ TopCat.toSSet X TopCat.I).app _
    ((simplices X).σ i z, SSet.stdSimplex.toSSetObjI.app _ (SSet.stdSimplex.objMk₁ i.succ.castSucc))

theorem fst_base (z : simplices X _⦋n⦌) (i : Fin (n+1)) :
    post (fst X TopCat.I) (base z i) = (simplices X).σ i z := by
  have h := NatTrans.congr_app (Functor.Monoidal.μ_fst TopCat.toSSet X TopCat.I)
    (Opposite.op ⦋n+1⦌)
  let a : (TopCat.toSSet.obj X ⊗ TopCat.toSSet.obj TopCat.I) _⦋n+1⦌ :=
    ((simplices X).σ i z, SSet.stdSimplex.toSSetObjI.app _ (SSet.stdSimplex.objMk₁ i.succ.castSucc))
  exact congrArg (fun m => m a) h

variable {f g : X ⟶ X} (H : TopCat.Homotopy f g)

theorem slice (z : simplices X _⦋n⦌) (i : Fin (n+1)) :
    H.toSSet.toSimplicialObjectHomotopy.h i z = post H.h (base z i) := by
  rfl

theorem support (z : simplices X _⦋n⦌) (i : Fin (n+1)) (u : Delta (n+1)) :
    ∃ (s : unitInterval) (w : Delta n), X.toSSetObjEquiv _ (post H.h (base z i)) u =
      H (s,X.toSSetObjEquiv _ z w) := by
  let p := (X ⊗ TopCat.I).toSSetObjEquiv _ (base z i) u
  refine ⟨TopCat.I.homeomorph p.2, Convexity.StdSimplex.map i.predAbove u, ?_⟩
  have e : p.1 = X.toSSetObjEquiv _ z (Convexity.StdSimplex.map i.predAbove u) := by
    change X.toSSetObjEquiv _ (post (fst X TopCat.I) (base z i)) u = _
    rw [fst_base]
    rfl
  change H (TopCat.I.homeomorph p.2,p.1) = _
  rw [e]

theorem component (z : simplices X _⦋n⦌) (i : Fin (n+1)) :
    gen z ≫ (H.toSSet.toSimplicialObjectHomotopy.whiskerRight (sigmaConst.obj Q)).h i =
      gen (post H.h (base z i)) := by
  rw [← slice]
  change Sigma.ι (fun _ : simplices X _⦋n⦌ => Q) z ≫
    (sigmaConst.obj Q).map (H.toSSet.toSimplicialObjectHomotopy.h i) =
    Sigma.ι (fun _ : simplices X _⦋n+1⦌ => Q) _
  simp [Sigma.map']

theorem expand (z : simplices X _⦋n⦌) :
    gen z ≫ (H.singularChainComplexFunctorObjMap Q).hom n (n+1) =
      -∑ i : Fin (n+1), ((-1 : ℤ)^i.val) • gen (post H.h (base z i)) := by
  change gen z ≫ SimplicialObject.Homotopy.ToChainHomotopy.hom
    (H.toSSet.toSimplicialObjectHomotopy.whiskerRight (sigmaConst.obj Q)) n (n+1) = _
  erw [SimplicialObject.Homotopy.ToChainHomotopy.hom_eq,Preadditive.comp_neg,
    Preadditive.comp_sum]
  refine congrArg Neg.neg (Finset.sum_congr rfl ?_)
  intro i _
  erw [Preadditive.comp_zsmul,component]
  rfl

end Prism

theorem prism_fine {X : Type} [MetricSpace X] {f g : TopCat.of X ⟶ TopCat.of X}
    (H : TopCat.Homotopy f g) (n : ℕ) (δ ε : ℝ)
    (h : ∀ x y : X, dist x y < δ → ∀ s t : unitInterval, dist (H (s,x)) (H (t,y)) < ε)
    (v : Q ⟶ (chains (TopCat.of X)).X n) (hv : v ∈ fine X n δ) :
    v ≫ (H.singularChainComplexFunctorObjMap Q).hom n (n+1) ∈ fine X (n+1) ε := by
  unfold fine at hv
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨z,rfl,hz⟩ := hw
    change gen z ≫ _ ∈ _
    rw [Prism.expand]
    apply Submodule.neg_mem
    apply Submodule.sum_mem
    intro i _
    apply (fine X (n+1) ε).toAddSubgroup.zsmul_mem
    apply Submodule.subset_span
    refine ⟨post H.h (Prism.base z i),rfl,?_⟩
    intro u w
    obtain ⟨s,a,ha⟩ := Prism.support H z i u
    obtain ⟨t,b,hb⟩ := Prism.support H z i w
    unfold value
    rw [ha,hb]
    exact h _ _ (hz a b) s t
  | zero => rw [Limits.zero_comp]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [Preadditive.add_comp]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [Linear.smul_comp]; exact Submodule.smul_mem _ c hx

end CapHomology.Mesh
