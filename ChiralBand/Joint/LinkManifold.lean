-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.LinkSignature
public import ChiralBand.Joint.LinkConnected

@[expose] public section

/-! The statement that the closed manifold has charts (`ManifoldStep`), and the
signature of the zero class. -/
noncomputable section
namespace Chiral.Links
open Relative Cap LensTower.Cyclic

def ManifoldStep : Prop :=
  ∀ R : SmoothData, Nonempty (ChartedSpace Cap.Model (Cap.Base R))

theorem signature_zero (X : Type) [TopologicalSpace X] : signature (0 : H4 X) = 0 := by
  have eq : formOf (0 : H4 X) = 0 := by
    ext x
    change x (capH4 X 0 x) = 0
    simp
  unfold signature
  rw [eq,← sigPos_neg,neg_zero,sub_self]

end Chiral.Links
