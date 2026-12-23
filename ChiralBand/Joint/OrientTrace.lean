-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.OrientActual

@[expose] public section

/-! Maps from a marked trace are determined by an exterior map constant
on the attaching torus, if the whole handle block is collapsed. -/
noncomputable section
namespace Chiral.Orient
open CategoryTheory CategoryTheory.Limits HomologicalComplex Topology
open CapHomology LensTower
open CapHomology.RealHandle
open scoped unitInterval

variable (M : Dual.Pair) {Y : Type} [TopologicalSpace Y]

theorem collapse_block (p : C(M.X,Y)) (v : Y) (hv : ∀ z, p (M.j z) = v) :
    ∃ k : C(M.W,Y), (∀ x t, k (M.common.p (x,t)) = p x) ∧ (∀ z, k (M.common.h z) = v) := by
  let g : C((M.X × I) ⊕ Dual.Forward.Params,M.W) :=
    ⟨_,M.common.p.continuous.sumElim M.common.h.continuous⟩
  have hg : IsQuotientMap g := by
    apply g.continuous.isClosedMap.isQuotientMap g.continuous
    intro w
    rcases M.common.cover w with ⟨x,rfl⟩|⟨z,rfl⟩
    · exact ⟨.inl x,rfl⟩
    · exact ⟨.inr z,rfl⟩
  let l : C((M.X × I) ⊕ Dual.Forward.Params,Y) :=
    ⟨_,(p.continuous.comp continuous_fst).sumElim (continuous_const (y := v))⟩
  have hl : Function.FactorsThrough l g := by
    rintro (⟨x,t⟩|⟨s,u,a,b⟩) (⟨y,r⟩|⟨w,z,c,d⟩) e
    · exact congrArg (fun q : M.X × I => p q.1) (M.common.inj e)
    · exact (congrArg p ((M.common.seam x t w z c d).mp e).1).trans (hv _)
    · exact ((congrArg p ((M.common.seam y r s u a b).mp e.symm).1).trans (hv _)).symm
    · rfl
  exact ⟨hg.lift l hl,fun x t => lift_apply hg l hl (.inl (x,t)),
    fun z => lift_apply hg l hl (.inr z)⟩

theorem extend_trace (f g : C(L9,Y)) (v : Y)
    (hf : ∀ z, f (M.F.a z) = v) (hg : ∀ z, g (M.G.a z) = v)
    (he : ∀ x, f (M.F.i x) = g (M.G.i x)) :
    ∃ k : C(M.W,Y), k.comp M.first.incoming = f ∧ k.comp M.second.incoming = g := by
  have hv : ∀ z, (f.comp M.F.i) (M.j z) = v := by
    rintro ⟨s,t⟩
    change f (M.F.i _) = _
    rw [(M.F.seam _ s t 1).mpr ⟨rfl,rfl⟩,hf]
  obtain ⟨k,hp,hc⟩ := collapse_block M _ v hv
  refine ⟨k,ContinuousMap.ext fun x => ?_,ContinuousMap.ext fun x => ?_⟩
  · change k (M.first.collar (x,0)) = f x
    rcases M.F.cover x with ⟨y,rfl⟩|⟨z,rfl⟩
    · exact hp y 0
    · obtain ⟨s,t,a,rfl⟩ := Dual.Forward.faceOnto Dual.standard z
      rw [hf,← Dual.Forward.block_hi M.F M.first rfl]
      exact hc _
  · change k (M.second.collar (x,0)) = g x
    rcases M.G.cover x with ⟨y,rfl⟩|⟨z,rfl⟩
    · rw [M.exterior_paths]
      exact (hp y _).trans (he y)
    · obtain ⟨s,t,a,rfl⟩ := Dual.Forward.faceOnto Dual.standard z
      rw [hg,Dual.Pair.second,Dual.Backward.collar_torus]
      exact hc _

end Chiral.Orient
