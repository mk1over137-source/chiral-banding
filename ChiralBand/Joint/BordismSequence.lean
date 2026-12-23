-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.BordismCap
public import ChiralBand.Joint.BordismDual
public import ChiralBand.Joint.BordismRelative
public import ChiralBand.Joint.BordismCapMap
public import Mathlib

@[expose] public section

/-! `push` is the linear map on rational second homology induced by a continuous map. -/
noncomputable section
namespace Chiral.Relative
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology
variable {B Y : Type} [TopologicalSpace B] [TopologicalSpace Y] {i : C(B,Y)}

namespace FundamentalPair

abbrev push (i : C(B,Y)) := (homologyMap (inc i) 2).hom

end FundamentalPair
end Chiral.Relative
