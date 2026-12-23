-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.CapMeshHomotopy
public import ChiralBand.Joint.CapMeshOperators

@[expose] public section

/-!
# The low-degree sphere estimates without an excision hypothesis

Midpoint subdivision of edges and triangles suffices. The argument proves
surjectivity on precisely the homology groups used in the rank bounds.
-/
namespace CapHomology.Mesh

theorem smallSpheres_proved : SmallSpheres := subdiv.smallSpheres

theorem lens_three : EndVanishing (chains (TopCat.of LensTower.L3)) :=
  (ends_and_caps smallSpheres_proved).1

theorem lens_nine : EndVanishing (chains (TopCat.of LensTower.L9)) :=
  (ends_and_caps smallSpheres_proved).2.1

theorem cap_rank (n : ℕ) :
    AtMost ((chains (TopCat.of (DiskCaps.Cap n))).homology 2) 1 :=
  (ends_and_caps smallSpheres_proved).2.2 n

open LensTower DiskCaps

end CapHomology.Mesh
