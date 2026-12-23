-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.TorusTest
public import ChiralBand.Joint.SingularTriangle
public import ChiralBand.Joint.SingularCup
public import ChiralBand.Joint.SingularEvaluation

@[expose] public section

/-! A singular square is `Filled` when the difference of its two triangles is a boundary in the
singular chain complex with coefficients modulo three. By `stokes` the product of two weights
vanishes on such a square. `getCharacter` deduces the character of the trace from `ChainInput`,
which is proved in Joint/TorusSolved.lean. -/
noncomputable section
namespace Chiral
open Exterior Exterior.Singular SingularTest CapHomology.RealHandle
open CategoryTheory AlgebraicTopology Simplicial LensTower.Cyclic

def Filled {X : Type} [TopologicalSpace X] (s : Sq X) : Prop :=
  tri (S X) (lower s) - tri (S X) (upper s) ∈ LinearMap.range (((S X).chainComplex F).d 3 2).hom

theorem stokes {X : Type} [TopologicalSpace X] (s : Sq X) (h : Filled s)
    (a b : Weight X) : a.cup b s = 0 := by
  have he := evaluate (S X) _
    (tetrahedron (S X) (a.w ∘ edge) (b.w ∘ edge) (triangle a) (triangle b))
    (lower s) (upper s) h
  simp only [product,Function.comp_apply,lower0,lower2,upper0,upper2] at he
  exact sub_eq_zero.mpr he

/-- For every band the marked torus square of the exterior is `Filled`. This is proved in
Joint/TorusSolved.lean. -/
def ChainInput : Prop := ∀ R : SmoothData, ∃ r : Path point point,
  Path.Homotopic.Quotient.mk r = Dual.angularTurn.toPath ∧ Filled (Dual.torus R.surgery.j r)

theorem getCharacter (h : ChainInput) (R : SmoothData) : R.surgery.trace.HasCharacter := by
  obtain ⟨r,hr,hf⟩ := h R
  exact from_product R.surgery ⟨r,hr,stokes _ hf⟩

end Chiral
