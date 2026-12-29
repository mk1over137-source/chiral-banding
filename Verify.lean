module

public import Solution

@[expose] public section
open ChiralBand
example {m : ℤ} (hm : Odd m) : IsSmoothKnot (torusKnot m) := ChiralBand.isSmoothKnot_torusKnot hm
#print axioms ChiralBand.isSmoothKnot_torusKnot
example (m : ℤ) :
    torusKnot (-m) = (fun p : E3 => !₂[p 0, p 1, -p 2]) '' torusKnot m := ChiralBand.torusKnot_neg m
#print axioms ChiralBand.torusKnot_neg
example : Equivalence AmbientIsotopic := ChiralBand.ambientIsotopic_equivalence
#print axioms ChiralBand.ambientIsotopic_equivalence
example : ∃ K b, IsSmoothKnot K ∧ IsBand K b := ChiralBand.exists_band
#print axioms ChiralBand.exists_band
example :
    ¬ ConvertibleBySingleSmoothing (torusKnot 9) (torusKnot (-9)) := ChiralBand.not_convertible_nine
#print axioms ChiralBand.not_convertible_nine
example :
    ¬ ConvertibleBySingleSmoothing (torusKnot (-9)) (torusKnot 9) := ChiralBand.not_convertible_neg_nine
#print axioms ChiralBand.not_convertible_neg_nine
