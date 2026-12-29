-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045

module

public import ChiralBand.Reflection
public import ChiralBand.Law.End

@[expose] public section

/-!
# Proofs of the statements in `Challenge.lean`

The definitions come from `ChiralBand.Statement`. The four checks of the definitions are proved in
`ChiralBand.Consistency`, the main theorem in `ChiralBand.Law.End`. The last theorem follows from it
by a reflection.
-/


namespace ChiralBand

theorem ambientIsotopic_equivalence : Equivalence AmbientIsotopic :=
  ⟨AmbientIsotopic.refl, AmbientIsotopic.symm, AmbientIsotopic.trans⟩

theorem not_convertible_nine :
    ¬ ConvertibleBySingleSmoothing (torusKnot 9) (torusKnot (-9)) :=
  Chiral.Fit.disproof

theorem not_convertible_neg_nine :
    ¬ ConvertibleBySingleSmoothing (torusKnot (-9)) (torusKnot 9) := fun h => by
  have k := ConvertibleBySingleSmoothing.mirror (m := -9) (by simpa using h)
  exact not_convertible_nine (by simpa using k)

end ChiralBand
