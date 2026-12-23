-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.ExteriorCore

@[expose] public section

/-! Inside the filled lens space the marked torus map is homotopic to
the longitude projection followed by the core circle. -/

noncomputable section
namespace Dual.Filling
open CapHomology (S1)
open CapHomology.RealHandle LensTower Topology
open CapHomology.Cuts
open scoped unitInterval

variable {X : Type} [TopologicalSpace X] {D : Polar} {j : C(S1 × S1,X)} (F : Filling D j)

def longitudeProj : C(S1 × S1,S1) := ⟨Prod.snd,continuous_snd⟩

def seamHomotopy : ContinuousMap.Homotopy (F.core.comp longitudeProj) (F.i.comp j) := by
  refine ⟨⟨fun z => F.solid (z.2,z.1),F.solid.continuous.comp continuous_swap⟩,?_,?_⟩
  · rintro ⟨s,t⟩
    exact (F.solid_eq s t point t 0 0).mpr ⟨⟨rfl,Or.inl rfl⟩,rfl⟩
  · rintro ⟨s,t⟩
    exact ((F.seam (j (s,t)) s t 1).mpr ⟨rfl,rfl⟩).symm

end Dual.Filling
