module

public import ChiralBand.Joint.CapHomologySmall

@[expose] public section

-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045

noncomputable section
namespace CapHomology.Mesh
open CategoryTheory CategoryTheory.Limits HomologicalComplex

/-- Every rational cycle of positive degree on the parameter simplex bounds.
The filler can be chosen once on that simplex and sent along any singular map. -/
theorem fillCycle (n : ℕ) (hn : n ≠ 0) (x : Q ⟶ (chains (TopCat.of (Delta n))).X n)
    (hx : x ≫ (chains (TopCat.of (Delta n))).d n (n-1) = 0) :
    ∃ y : Q ⟶ (chains (TopCat.of (Delta n))).X (n+1),
      y ≫ (chains (TopCat.of (Delta n))).d (n+1) n = x := by
  let K := chains (TopCat.of (Delta n))
  have h := (K.exactAt_iff' (n+1) n (n-1)
    ((ComplexShape.down ℕ).prev_eq' rfl)
    ((ComplexShape.down ℕ).next_eq' (show n-1+1=n by omega))).mp
    ((K.exactAt_iff_isZero_homology n).mpr (contractibleHomology (Delta n) n hn))
  exact ⟨h.liftFromProjective x hx,h.liftFromProjective_comp x hx⟩

end CapHomology.Mesh
