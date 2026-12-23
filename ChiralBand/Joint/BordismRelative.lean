-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.TraceBridge

@[expose] public section

/-!
# Rational singular chains of a continuous map

`inc` is the map on rational singular chains induced by a continuous map. It is a
monomorphism when the map is injective on points (`mono_inc`).
-/
noncomputable section
namespace Chiral.Relative
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology

variable {B Y : Type} [TopologicalSpace B] [TopologicalSpace Y] (i : C(B,Y))

abbrev inc := singular.map (TopCat.ofHom i)

theorem mono_inc (hi : Function.Injective i) : Mono (inc i) := by
  have : Mono (TopCat.ofHom i) := (TopCat.mono_iff_injective _).mpr hi
  exact inferInstanceAs (Mono (singular.map (TopCat.ofHom i)))

end Chiral.Relative
