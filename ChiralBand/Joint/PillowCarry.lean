-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PillowFree

@[expose] public section

/-!
# Transporting the two markings

A homeomorphism of the cylinder that fixes the wall and the transverse
coordinate and aligns the two graph widths sends the exchanged pair to
the exact free edges. The two boundary maps then agree pointwise after
the interchange of angular parameters.
-/
noncomputable section
namespace Pillow
open CapHomology (S1)
open CapHomology.RealHandle Topology
open scoped unitInterval ComplexConjugate

open Set Chiral SphereBand

structure Alignment (R : SmoothData) where
  e : Ball ≃ₜ Ball
  fix : ∀ p ∈ wall, e p = p
  transverse : ∀ p, (e p).2 = p.2
  matchWidth : ∀ (p : Ball) (b : Bool), |p.2.val.re| ≤ c → p.2.val.im = 0 →
    (p.1.val = (sign b).val * Graph.width p.2.val.re ↔
      (e p).1.val = (sign b).val *
        (1/(1+2*R.a*BandCharts.bulge (Stretch.trans R.a c p.2.val.re))))

namespace Alignment
variable {R : SmoothData} (A : Alignment R)

theorem aligned (p : Ball) :
    (chart R (A.e p)).val ∈ includeSet R.J ↔ p ∈ other := by
  rw [Free.free,A.transverse,crossing_union,mem_union,Graph.graph,Graph.graph]
  constructor
  · rintro ⟨hv,hi,b,h⟩
    have he := (A.matchWidth p b hv hi).mpr h
    cases b
    · exact Or.inl ⟨hv,hi,he⟩
    · exact Or.inr ⟨hv,hi,he⟩
  · rintro (⟨hv,hi,he⟩|⟨hv,hi,he⟩)
    · exact ⟨hv,hi,false,(A.matchWidth p false hv hi).mp he⟩
    · exact ⟨hv,hi,true,(A.matchWidth p true hv hi).mp he⟩

theorem wall_iff (p : Ball) : A.e p ∈ wall ↔ p ∈ wall := by
  constructor
  · intro h
    exact A.e.injective (A.fix _ h) ▸ h
  · intro h
    rwa [A.fix _ h]

def chart : Ball ≃ₜ ↥R.ball := turn.trans (A.e.trans (Pillow.chart R))

theorem chart_wall (p : Ball) : (A.chart p).val ∈ R.exterior ↔ p ∈ wall :=
  (Pillow.chart_wall R (A.e (turn p))).trans ((A.wall_iff _).trans (turn_wall_iff p))

theorem chart_branch (p : Ball) : (A.chart p).val ∈ includeSet R.J ↔ p ∈ branch :=
  (A.aligned (turn p)).trans turn.injective.mem_set_image

theorem chart_rim (p : Ball) (h : p ∈ wall) :
    A.chart p = Pillow.chart R (turn p) :=
  congrArg (Pillow.chart R) (A.fix _ ((turn_wall_iff p).mpr h))

theorem chart_boundary (z : Torus) : A.chart (boundary z.swap) = Pillow.chart R (boundary z) := by
  rw [A.chart_rim (boundary z.swap) (mark z.swap).property,turn_boundary,Prod.swap_swap]

end Alignment
end Pillow
