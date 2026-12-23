-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PillowDouble
public import ChiralBand.Joint.ExactExterior

@[expose] public section

/-! A homeomorphism on the inverse image of the closed box supplies the
entire filling, including the exact seam condition in polar coordinates. -/
noncomputable section
namespace Chiral.SmoothData
open SphereBand LensTower MatchBoundary Topology Set
open CapHomology (S1)
open scoped unitInterval

variable {R : SmoothData} {p : C(L9,Space)}

structure TorusBox (R : SmoothData) (p : C(L9,Space)) where
  a : Pillow.Solid ≃ₜ ↥(p ⁻¹' R.ball)
  wall : ∀ s t (r : I), p (a ((0,Dual.standard.q (s,r)),t)).val ∈ R.exterior ↔ r = 1

namespace TorusBox
variable (B : TorusBox R p)

def j : C(Pillow.Torus, ↥(p ⁻¹' R.exterior)) :=
  ⟨fun z ↦ ⟨(B.a (Pillow.rim z)).val, (B.wall z.1 z.2 1).mpr rfl⟩,
    (continuous_subtypeVal.comp (B.a.continuous.comp Pillow.rim.continuous)).subtype_mk _⟩

def filling : Dual.Filling Dual.standard B.j where
  i := ⟨Subtype.val,continuous_subtypeVal⟩
  a := ⟨fun x ↦ (B.a x).val,continuous_subtypeVal.comp B.a.continuous⟩
  inj := Subtype.val_injective
  emb := IsEmbedding.subtypeVal.comp B.a.isEmbedding
  cover := by
    intro y
    have h : p y ∈ R.ball ∪ R.exterior := by rw [R.covers]; trivial
    rcases h with h|h
    · exact Or.inr ⟨B.a.symm ⟨y,h⟩,congrArg Subtype.val (B.a.apply_symm_apply _)⟩
    · exact Or.inl ⟨⟨y,h⟩,rfl⟩
  seam := by
    intro x s t r
    change x.val = (B.a ((0,Dual.standard.q (s,r)),t)).val ↔ _
    constructor
    · intro h
      have hr := (B.wall s t r).mp (by rw [← h]; exact x.property)
      subst r
      exact ⟨Subtype.ext h,rfl⟩
    · rintro ⟨rfl,rfl⟩
      rfl
end TorusBox
end Chiral.SmoothData
