-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.DualBlock
public import ChiralBand.Joint.FillingMark

@[expose] public section

/-!
# The two descriptions use the same trace

On the exterior reverse the interval. On the double disk exchange the
angles and apply the radial involution. The degeneracies at both axes
and the entire gluing annulus are preserved.
-/
noncomputable section
namespace Dual.Block
open CapHomology (S1)
open unitInterval
variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W] {j : C(S1 × S1,X)}

theorem side (a b u : I) :
    (rev (a,b)).1 = 1 ∧ (rev (a,b)).2 = hi (σ u) ↔ a = 1 ∧ b = hi u := by
  rw [← Prod.mk.injEq, ← Prod.mk.injEq, Prod.mk.eta, ← rev_side]
  exact rev.injective.eq_iff

def reverse (B : Block j W) : Block (swap j) W where
  p := ⟨fun z ↦ B.p (z.1,σ z.2),by fun_prop⟩
  h := ⟨fun z ↦ B.h (z.2.1,z.1,rev z.2.2),by fun_prop⟩
  inj := by
    intro x y h
    have e : (x.1,σ x.2) = (y.1,σ y.2) := B.inj h
    rw [Prod.mk.injEq] at e
    exact Prod.ext e.1 (symm_bijective.1 e.2)
  cover := by
    intro w
    rcases B.cover w with ⟨⟨x,u⟩,h⟩ | ⟨⟨s,t,z⟩,h⟩
    · left
      refine ⟨(x,σ u),?_⟩
      change B.p (x,σ (σ u)) = w
      rw [symm_symm,h]
    · right
      refine ⟨(t,s,rev z),?_⟩
      change B.h (s,t,rev (rev z)) = w
      rw [rev_rev,h]
  seam := by
    intro x u s t a b
    change B.p (x,σ u) = B.h (t,s,(rev (a,b)).1,(rev (a,b)).2) ↔
      x = j (t,s) ∧ a = 1 ∧ b = hi u
    rw [B.seam,side]
  eq := by
    intro s t a b s' t' a' b'
    change B.h (t,s,(rev (a,b)).1,(rev (a,b)).2) =
      B.h (t',s',(rev (a',b')).1,(rev (a',b')).2) ↔ _
    rw [B.eq,rev_fst,rev_snd]
    have h : ((rev (a,b)).1 = (rev (a',b')).1 ∧ (rev (a,b)).2 = (rev (a',b')).2) ↔
        a = a' ∧ b = b' := by
      rw [← Prod.mk.injEq, Prod.mk.eta, Prod.mk.eta, rev.injective.eq_iff, Prod.mk.injEq]
    rw [← and_assoc, h, and_assoc]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_comm

end Dual.Block
