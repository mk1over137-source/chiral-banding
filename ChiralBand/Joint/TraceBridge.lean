module

public import ChiralBand.Joint.DoubleNine
public import ChiralBand.Joint.LensTowerCyclic
public import ChiralBand.Joint.CapCore
public import ChiralBand.Joint.CapHomologyBounds
public import ChiralBand.Statement

@[expose] public section

-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045

noncomputable section
open ChiralBand
open Topology Filter Set

open LensTower DiskCaps LensTower.Cyclic CapHomology
open scoped Classical

namespace Chiral

abbrev H2 (X : Type) [TopologicalSpace X] := (chains (TopCat.of X)).homology 2

end Chiral
