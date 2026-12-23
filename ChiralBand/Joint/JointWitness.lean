-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.JointShell
public import ChiralBand.Joint.JointFaces

@[expose] public section

/-! The closed manifold of a band has four-dimensional charts (`manifoldStep`). -/
namespace Chiral.Joint
open Relative Cap Links LensTower.Cyclic
open CapHomology hiding Deck

theorem manifoldStep : Links.ManifoldStep :=
  assemble (lowerChart faceSleeve shellCharts)

end Chiral.Joint
