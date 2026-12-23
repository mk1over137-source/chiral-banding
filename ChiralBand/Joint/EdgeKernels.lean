module

public import ChiralBand.Joint.EdgeWeight
public import ChiralBand.Joint.LensTowerImage

@[expose] public section

-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045

/-! Detecting the order-three subgroup using singular edge weights. -/

noncomputable section
namespace EdgeWeight
open LensTower.Cyclic LensTower Path.Homotopic.Quotient
open scoped unitInterval

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem of_path [PathConnectedSpace Y] {b : Y} (χ : FundamentalGroup Y b →* Deck)
    (f : C(X,Y)) (a : C(I,X)) (p : Path b b) (h : p.toContinuousMap = f.comp a) :
    w χ f a = (χ (.fromPath (mk p))).toAdd := by
  have h0 : f (a 0) = b := (DFunLike.congr_fun h 0).symm.trans p.source
  have h1 : f (a 1) = b := (DFunLike.congr_fun h 1).symm.trans p.target
  have he : (⟨f.comp a, h0, h1⟩ : Path b b) = p := by
    ext1
    funext t
    exact (DFunLike.congr_fun h t).symm
  rw [loop χ f a h0 h1, he]

theorem trivial [PathConnectedSpace Y] {b : Y} (χ : FundamentalGroup Y b →* Deck)
    (f : C(X,Y)) (a : C(I,X))
    (h : ∃ p : Path b b, p.toContinuousMap = f.comp a ∧ Path.Homotopic p (Path.refl b)) :
    w χ f a = 0 := by
  obtain ⟨p, hp, he⟩ := h
  rw [of_path χ f a p hp, Path.Homotopic.Quotient.eq.mpr he]
  change (χ 1).toAdd = 0
  rw [map_one]
  rfl

theorem power {b : L9} (χ : FundamentalGroup L9 b →* Deck) (f : C(X,L9))
    (a : C(I,X)) (hχ : Function.Surjective χ) (γ : FundamentalGroup L9 b)
    (h : ∃ p : Path b b, p.toContinuousMap = f.comp a ∧ mk p = γ.toPath)
    (hz : w χ f a = 0) : γ ^ 3 = 1 := by
  obtain ⟨p, hp, he⟩ := h
  rw [of_path χ f a p hp, he] at hz
  have hk : γ ∈ χ.ker := congrArg Multiplicative.ofAdd hz
  obtain ⟨z, rfl⟩ := quotientProject.surjective b
  rw [← piProject_range_eq_kernel z χ hχ (Nat.card_zmod 3)] at hk
  exact (piProject_range_iff _ _).mp hk

end EdgeWeight
