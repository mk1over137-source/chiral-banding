-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.TetraCompare
public import ChiralBand.Joint.HeegaardLens
public import ChiralBand.Joint.ExteriorCoreVanishing
public import ChiralBand.Joint.BordismTest

@[expose] public section

/-! The marked two-triangle class is zero over the field of three elements
for every loop in the chosen circle, and every compact marked exterior
admitting even one of the two specified fillings. -/
noncomputable section
namespace ModHom
open CategoryTheory HomologicalComplex LensTower Heegaard

theorem punctured_mono (p : L9) :
    Mono (homologyMap (singular.map (Cuts.into p)) 2) :=
  Heegaard.mono (OpenCover.mono _ _ (solid_open 0) (solid_open 1) union_solid) p

end ModHom

namespace Dual.Filling
open CategoryTheory HomologicalComplex ModHom Exterior.Singular
open CapHomology (S1)
open CapHomology.RealHandle (point)

variable {X : Type} [TopologicalSpace X] [CompactSpace X] {D : Polar}
    {j : C(S1 × S1,X)} (F : Filling D j)

theorem inclusion_mono :
    Mono (homologyMap (singular.map (TopCat.ofHom F.i)) 2) :=
  F.exterior_mono (punctured_mono F.p) (OpenCover.mono _ _ F.openU F.openV F.union)

include F in
theorem marked_zero (r : Path CapHomology.RealHandle.point CapHomology.RealHandle.point) : markedClass j r = 0 :=
  F.marked_of_mono F.inclusion_mono r

end Dual.Filling

namespace Chiral
open CapHomology.RealHandle LensTower.Cyclic

theorem torus : TorusInput := by
  intro R
  obtain ⟨r,hr⟩ := Path.Homotopic.Quotient.mk_surjective Dual.angularTurn.toPath
  exact ⟨r,hr,R.surgery.F.marked_zero r⟩

theorem chain : ChainInput := chain_iff.mpr torus

theorem character (R : SmoothData) : R.surgery.trace.HasCharacter :=
  getCharacter chain R

end Chiral
