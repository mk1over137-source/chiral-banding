-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.OrientCompatibility
public import ChiralBand.Joint.PinchComparison

@[expose] public section

/-! The overlap of a single polar handle contributes no rational
homology in degrees two or three. -/
noncomputable section
namespace Chiral.Orient
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CapHomology
open CapHomology.Cuts CapHomology.SphereCuts

def overlapHomeo {X : Type} [TopologicalSpace X] (a b : X) :
    ↥(({a}ᶜ ∩ {b}ᶜ) : Set X) ≃ₜ overlap a b where
  toFun x := ⟨⟨x.val,x.property.1⟩,x.property.2⟩
  invFun x := ⟨x.val.val,x.val.property,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _

def punctureShift {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (k : ℕ) [Fact (Module.finrank ℝ E = k+1)] (a : SphereCuts.unit E)
    (n : ℕ) (hn : n ≠ 0) :
    (chains (TopCat.of (SphereCuts.unit E))).homology (n+1) ≅
      (chains (TopCat.of (overlap a (-a)))).homology n := by
  let U := ({a}ᶜ : Set (SphereCuts.unit E))
  let T := ({-a}ᶜ : Set (SphereCuts.unit E))
  have cov : U ∪ T = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact or_iff_not_imp_left.mpr fun h => by
      have hx : x = a := not_not.mp h
      exact fun he => (opposite a) ((show x = -a from he).symm.trans hx)
  have := OpenCover.quasi_comparison U T isOpen_compl_singleton isOpen_compl_singleton cov
  have m : Mono (OpenCover.left U T) :=
    (TopCat.mono_iff_injective _).mpr fun _ _ h => Subtype.ext (congrArg (fun z : ↥U => z.val) h)
  let s := glueExact (singular.map (OpenCover.left U T)) (singular.map (OpenCover.right U T))
  have : ContractibleSpace ↥U := (chart k a).contractibleSpace
  have : ContractibleSpace ↥T := (chart k (-a)).contractibleSpace
  let z (i : ℕ) (hi : i ≠ 0) :=
    sumZero i (contractibleHomology ↥U i hi) (contractibleHomology ↥T i hi)
  exact (isoOfQuasiIsoAt (OpenCover.comparison U T) (n+1)).symm ≪≫
    s.δIso (n+1) n rfl (z (n+1) (by omega)) (z n hn) ≪≫
    homologyIso (overlapHomeo a (-a)).toHomotopyEquiv n

theorem circle_high (n : ℕ) (hn : n ≠ 0) :
    IsZero ((chains (TopCat.of S1)).homology (n+1)) := by
  obtain ⟨a,_⟩ := Mesh.smallSpheres_proved
  have : Fact (Module.finrank ℝ (R 2) = 1 + 1) := ⟨by simp [R]⟩
  have : Finite ZeroSphere := Nat.finite_of_card_ne_zero (by rw [card_two]; decide)
  have : TotallyDisconnectedSpace (TopCat.of ZeroSphere) :=
    inferInstanceAs (TotallyDisconnectedSpace ZeroSphere)
  have z := AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
    V n Q (TopCat.of ZeroSphere) hn
  let e := (overlapChart 1 a).toHomotopyEquiv.trans punctureToZeroSphere
  exact z.of_iso (punctureShift 1 a n hn ≪≫ homologyIso e n)

end Chiral.Orient
