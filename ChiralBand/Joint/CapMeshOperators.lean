module

public import ChiralBand.Joint.CapMeshBoundary
public import ChiralBand.Joint.CapMeshAffine

@[expose] public section

-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045

/-! Midpoint subdivision of rational singular edges and triangles.
The maps on triangular faces match as ordered simplices. In particular,
the central triangle occurs with coefficient −1.
-/
noncomputable section
namespace CapHomology.Mesh

def midpoint : Boundary.Shapes where
  e := edge
  t := tri
  ce := edge_contract
  ct := tri_contract
  e01 := edge_face_01
  e10 := edge_face_10
  join := edge_join
  t00 := tri_face_00
  t01 := tri_face_01
  t02 := tri_face_02
  t10 := tri_face_10
  t11 := tri_face_11
  t12 := tri_face_12
  t20 := tri_face_20
  t21 := tri_face_21
  t22 := tri_face_22

def subdiv : Operators := midpoint.operators

end CapHomology.Mesh
