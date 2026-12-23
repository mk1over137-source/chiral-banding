-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.NaturalH4
public import ChiralBand.Joint.PinchCap
public import ChiralBand.Joint.Principal

@[expose] public section

/-! Transfer on the actual principal covering gives compatible rational classes
on the two coned caps. No covering hypothesis at either cone vertex is used.
The construction works for every class downstairs and asserts no orientation. -/
noncomputable section
namespace Chiral
open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace Relative
open CapHomology

theorem push4_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (p : C(X,Y)) (q : C(Y,Z)) (x : H4 X) :
    push4 q (push4 p x) = push4 (q.comp p) x := by
  change (homologyMap (singular.map (TopCat.ofHom p)) 4 ≫
    homologyMap (singular.map (TopCat.ofHom q)) 4).hom x = _
  rw [← homologyMap_comp,← singular.map_comp]
  rfl

theorem capH4_degree {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p : C(X,Y)) (x : H4 X) (y : H4 Y) (d : ℚ) (h : push4 p x = d • y)
    (φ ψ : Module.Dual ℚ (H2 Y)) :
    (FundamentalPair.push p).dualMap ψ
        (capH4 X x ((FundamentalPair.push p).dualMap φ)) =
      d * ψ (capH4 Y y φ) := by
  rw [← capH4_push_eval,h,map_smul,LinearMap.smul_apply,map_smul,smul_eq_mul]

end Relative

namespace Cap
open LensTower LensTower.Cyclic FreePlug Pinch Relative
open CapHomology hiding Deck

variable (R : SmoothData) {b : R.surgery.trace.W}
  (χ : FundamentalGroup R.surgery.trace.W b →* Deck) (hs : Function.Surjective χ)

/-- Ordinary (unnormalized) singular transfer on the capped trace. -/
def transferChains : chains (TopCat.of (Base R)) ⟶ chains (TopCat.of (Top R χ hs)) :=
  letI := Principal.action R χ hs
  (3 : ℚ) • (quotientDeck (Principal.principal R χ hs)).transfer

theorem transferChains_projection :
    transferChains R χ hs ≫ inc (projection R χ hs) =
      (3 : ℚ) • 𝟙 (chains (TopCat.of (Base R))) := by
  let _ := Principal.action R χ hs
  let d := quotientDeck (Principal.principal R χ hs)
  have he : d.transfer ≫ inc (projection R χ hs) = 𝟙 _ := d.transfer_projection
  unfold transferChains
  erw [Linear.smul_comp,he]
  rfl

def transfer4 : H4 (Base R) →ₗ[ℚ] H4 (Top R χ hs) :=
  (homologyMap (transferChains R χ hs) 4).hom

theorem push4_transfer4 (u : H4 (Base R)) :
    push4 (projection R χ hs) (transfer4 R χ hs u) = (3 : ℚ) • u := by
  change (homologyMap (transferChains R χ hs) 4 ≫
    homologyMap (inc (projection R χ hs)) 4).hom u = _
  rw [← homologyMap_comp,transferChains_projection]
  change ((homologyFunctor CapHomology.V (.down ℕ) 4).map _).hom u = _
  erw [Functor.map_smul,(homologyFunctor CapHomology.V (.down ℕ) 4).map_id]
  rfl

theorem cone_degree4 (u : H4 (Base R)) (i : Fin 2) :
    push4 coneProjection (push4 (topPinch R χ hs i) (transfer4 R χ hs u)) =
      (3 : ℚ) • push4 (basePinch R i) u := by
  rw [push4_comp,← pinch_square,← push4_comp,push4_transfer4,map_smul]

theorem cone_eval4 (u : H4 (Base R)) (i : Fin 2)
    (φ ψ : Module.Dual ℚ (H2 (Cone lowRim))) :
    (FundamentalPair.push coneProjection).dualMap ψ
        (capH4 (Cone rim) (push4 (topPinch R χ hs i) (transfer4 R χ hs u))
          ((FundamentalPair.push coneProjection).dualMap φ)) =
      3 * ψ (capH4 (Cone lowRim) (push4 (basePinch R i) u) φ) :=
  capH4_degree coneProjection _ _ 3 (cone_degree4 R χ hs u i) φ ψ

variable (t : Q ⟶ (chains (TopCat.of (Base R))).X 4)
  (ht : t ≫ (chains (TopCat.of (Base R))).d 4 3 = 0)

end Cap
end Chiral
