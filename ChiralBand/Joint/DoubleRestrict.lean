-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.MatchBranch
public import ChiralBand.Joint.DoubleNine

@[expose] public section

noncomputable section
namespace MatchBoundary
open Chiral LensTower SphereBand

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]

def fibres (p : C(X,B)) (D : Set B) (b : D) :
    ↥(cut p D ⁻¹' {b}) ≃ ↥(p ⁻¹' {b.val}) where
  toFun x := ⟨x.val.val,congrArg Subtype.val
    (show cut p D x.val = b from x.property)⟩
  invFun x := ⟨⟨x.val,show p x.val ∈ D from
    (show p x.val = b.val from x.property).symm ▸ b.property⟩,Subtype.ext x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The properties of each actual lens projection pass to a closed
exterior. We only need the two connectivity properties on its regular part. -/
theorem restrictDouble (p : C(L9,Space)) (K : Set Space) (hp : IsDouble K p)
    (D : Set Space) (U : Set ↥D) (hu : ∀ b : D, b ∈ U ↔ b.val ∉ K)
    (paths : PathConnectedSpace ↥(cut p D ⁻¹' U))
    (localPaths : LocallyPathConnectedSpace ↥(cut p D ⁻¹' U)) :
    Double (cut p D) U := by
  obtain ⟨hq,_,hc,h1,h2,_⟩ := hp
  refine ⟨?_,?_,?_,?_,paths,localPaths⟩
  · intro b
    obtain ⟨x,hx⟩ := hq.surjective b.val
    exact ⟨⟨x,show p x ∈ D by rw [hx]; exact b.property⟩,Subtype.ext hx⟩
  · intro b hb x y he he'
    have hk : b.val ∈ K := by by_contra hn; exact hb ((hu b).mpr hn)
    have h := (Nat.card_eq_one_iff_unique.mp (h1 b.val hk)).1
    have hxy := h.elim (fibres p D b ⟨x,he⟩) (fibres p D b ⟨y,he'⟩)
    have heq := congrArg Subtype.val hxy
    exact Subtype.ext heq
  · exact IsCoveringMapOn.isCoveringMap_restrictPreimage U
      ((hc.restrictPreimage D).mono fun b h ↦ (hu b).mp h)
  · intro b
    exact (Nat.card_congr (fibres (cut p D) U b)).trans
      ((Nat.card_congr (fibres p D b.val)).trans (h2 _ ((hu b.val).mp b.property)))

end MatchBoundary
