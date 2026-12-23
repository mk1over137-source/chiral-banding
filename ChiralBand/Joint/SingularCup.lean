-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.ActualFillings

@[expose] public section

/-! Alexander–Whitney product, in degrees one and one, on an arbitrary
simplicial set. The cocycle proof uses only the four faces of a tetrahedron. -/
namespace SingularTest
open CategoryTheory AlgebraicTopology Simplicial
variable (X : SSet.{0}) (a b : X _⦋1⦌ → ZMod 3)

def product (f : X _⦋2⦌) : ZMod 3 := a (X.δ 2 f) * b (X.δ 0 f)

theorem tetrahedron
    (ha : ∀ s : X _⦋2⦌, a (X.δ 1 s) = a (X.δ 2 s) + a (X.δ 0 s))
    (hb : ∀ s : X _⦋2⦌, b (X.δ 1 s) = b (X.δ 2 s) + b (X.δ 0 s))
    (z : X _⦋3⦌) :
    product X a b (X.δ 0 z) - product X a b (X.δ 1 z) +
      product X a b (X.δ 2 z) - product X a b (X.δ 3 z) = 0 := by
  have e₀ : X.δ 0 (X.δ 1 z) = X.δ 0 (X.δ 0 z) :=
    X.δ_comp_δ_apply (i := 0) (j := 0) (by decide) z
  have e₁ : X.δ 2 (X.δ 1 z) = X.δ 1 (X.δ 3 z) :=
    (X.δ_comp_δ_apply (i := 1) (j := 2) (by decide) z).symm
  have e₂ : X.δ 2 (X.δ 2 z) = X.δ 2 (X.δ 3 z) :=
    (X.δ_comp_δ_apply (i := 2) (j := 2) (by decide) z).symm
  have e₃ : X.δ 0 (X.δ 2 z) = X.δ 1 (X.δ 0 z) :=
    X.δ_comp_δ_apply (i := 0) (j := 1) (by decide) z
  have e₄ : X.δ 0 (X.δ 3 z) = X.δ 2 (X.δ 0 z) :=
    X.δ_comp_δ_apply (i := 0) (j := 2) (by decide) z
  unfold product
  rw [e₀,e₁,e₂,e₃,ha,hb,e₄]
  ring

end SingularTest
