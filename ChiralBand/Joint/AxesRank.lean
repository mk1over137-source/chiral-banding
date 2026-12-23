-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.JoinGoal

@[expose] public section

noncomputable section
namespace Chiral.Axes
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology
open FreePlug FreePlug.A2 Pinch

theorem save {A B C D : CapHomology.V} {u : A ⟶ B} {v : B ⟶ C} {w : C ⟶ D}
    (uv : u ≫ v = 0) (vw : v ≫ w = 0) (e : (ShortComplex.mk v w vw).Exact)
    (b : AtMost B 2) (ne : u ≠ 0) : AtMost (ModuleCat.of ℚ (LinearMap.ker w.hom)) 1 := by
  have := b.finite
  have h : LinearMap.range v.hom = LinearMap.ker w.hom :=
    (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp e
  have hl : 0 < Module.finrank ℚ (LinearMap.ker v.hom) := by
    apply Module.finrank_pos_iff.mpr
    by_contra! hs
    apply ne
    ext x
    let y : LinearMap.ker v.hom := ⟨u x,ConcreteCategory.congr_hom uv x⟩
    exact congrArg Subtype.val (Subsingleton.elim y 0)
  rw [← h]
  have d := v.hom.finrank_range_add_finrank_ker
  have r := b.rank
  exact ⟨inferInstanceAs (Module.Finite ℚ (LinearMap.range v.hom)),by
    change Module.finrank ℚ (LinearMap.range v.hom) ≤ 1
    omega⟩

theorem finalRank {C D : CapHomology.V} (w : C ⟶ D)
    (b : AtMost (ModuleCat.of ℚ (LinearMap.ker w.hom)) 1) (d : AtMost D 1) : AtMost C 2 := by
  let i := ModuleCat.ofHom (LinearMap.ker w.hom).subtype
  have hi : i ≫ w = 0 := by ext x; exact x.prop
  apply rankExact (S := ShortComplex.mk i w hi) _ b d
  exact (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr (Submodule.range_subtype _)

end Chiral.Axes
