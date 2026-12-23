-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.MirrorExterior
public import ChiralBand.Joint.DoubleRestrict
public import ChiralBand.Joint.FillingPull

@[expose] public section

/-! The two maps from L(9,1) to the sphere given by the two knots of a band. -/
noncomputable section
namespace Chiral
open SphereBand LensTower LensBranch TorusChart Topology MatchBoundary
open CapHomology (S1)
open scoped unitInterval

namespace SmoothData
variable (R : SmoothData)

def left : C(L9,Space) := ⟨transport (R.f.symm.trans (chart exactAdjust)),continuous_transport _⟩
def right : C(L9,Space) :=
  ⟨transport ((R.g.trans reflectSpace.symm).trans (chart exactAdjust)),continuous_transport _⟩

end SmoothData

end Chiral
