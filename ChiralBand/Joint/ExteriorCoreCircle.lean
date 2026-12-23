-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.ModMeshOpen
public import ChiralBand.Joint.CapHomologyCircle
public import ChiralBand.Joint.ExteriorCore

@[expose] public section

/-! The punctured circle is contractible. Puncturing it twice gives a
space equivalent to two points, with zero first homology. Thus the two
punctured circle cover gives zero second homology over the field of three
elements. -/
noncomputable section
namespace ModHom
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology
open CapHomology (S1 ZeroSphere card_two punctureToZeroSphere)
open CapHomology.SphereCuts

def doublePuncture (a b : S1) :
    ↥(({a}ᶜ ∩ {b}ᶜ : Set S1)) ≃ₜ CapHomology.Cuts.overlap a b where
  toFun x := ⟨⟨x.val,x.property.1⟩,x.property.2⟩
  invFun y := ⟨y.val.val,y.val.property,y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem circleOverlapZero (a : S1) :
    IsZero ((chains (TopCat.of ↥(({a}ᶜ ∩ {-a}ᶜ : Set S1)))).homology 1) := by
  have : Fact (Module.finrank ℝ (R 2) = 1 + 1) := ⟨by simp [R]⟩
  let e := (doublePuncture a (-a)).toHomotopyEquiv.trans
    ((overlapChart 1 a).toHomotopyEquiv.trans punctureToZeroSphere)
  have : Finite ZeroSphere := Nat.finite_of_card_ne_zero (by rw [card_two]; decide)
  have : TotallyDisconnectedSpace (TopCat.of ZeroSphere) :=
    inferInstanceAs (TotallyDisconnectedSpace ZeroSphere)
  exact (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace V 1 Q
    (TopCat.of ZeroSphere) one_ne_zero).of_iso (homologyIso e 1)

theorem circleZero : IsZero ((chains (TopCat.of S1)).homology 2) := by
  let a := CapHomology.RealHandle.point
  let U := ({a}ᶜ : Set S1)
  let V := ({-a}ᶜ : Set S1)
  have : Fact (Module.finrank ℝ (R 2) = 1 + 1) := ⟨by simp [R]⟩
  have : ContractibleSpace ↥U := (chart 1 a).contractibleSpace
  have : ContractibleSpace ↥V := (chart 1 (-a)).contractibleSpace
  have h : U ∪ V = Set.univ := by
    ext x
    refine iff_true_intro ?_
    by_cases he : x = a
    · exact Or.inr (show x ≠ -a from he.symm ▸ (opposite a).symm)
    · exact Or.inl he
  have : Mono (OpenCover.left U V) := (TopCat.mono_iff_injective _).mpr
    (fun _ _ he => Subtype.ext (congrArg (Subtype.val : ↥U → S1) he))
  have := OpenCover.epi U V isClosed_singleton.isOpen_compl isClosed_singleton.isOpen_compl h
  exact IsZero.of_epi (homologyMap (OpenCover.comparison U V) 2)
    ((circleOverlapZero a).of_iso (push_two (OpenCover.left U V) (OpenCover.right U V)))

end ModHom
