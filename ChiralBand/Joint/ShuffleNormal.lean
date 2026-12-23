-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.ShuffleBase

@[expose] public section

/-! A rational two-cocycle vanishing on all degenerate triangles. -/
noncomputable section
namespace Chiral.Shuffle
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Simplicial
open CapHomology CapHomology.Mesh.Universal AW Relative LocalForm
variable {X : Type} [TopologicalSpace X]

def correction (a : (K X).X 2 ⟶ Q) : (K X).X 1 ⟶ Q :=
  Sigma.desc fun e : S X 1 => gen (pre (SimplexCategory.σ 0) e) ≫ a

theorem gen_correction (a : (K X).X 2 ⟶ Q) (e : S X 1) :
    gen e ≫ correction a = gen (pre (SimplexCategory.σ 0) e) ≫ a :=
  Sigma.ι_comp_desc (f := fun _ : S X 1 => Q) _ e

def Normed (a : (K X).X 2 ⟶ Q) : Prop :=
  ∀ i : Fin 2, ∀ e : S X 1, gen (pre (SimplexCategory.σ i) e) ≫ a = 0

def flat (i : Fin 2) (e : S X 1) : S X 2 :=
  pre (SimplexCategory.σ 0) (pre (SimplexCategory.σ 0) (face (1-i) e))

theorem triple (e : S X 1) (i : Fin 2) (j : Fin 4) :
    (simplices (TopCat.of X)).δ j
      (pre (SimplexCategory.σ i.castSucc) (pre (SimplexCategory.σ i) e)) =
      if j.val + 3*i.val = 3 then flat i e else pre (SimplexCategory.σ i) e := by
  fin_cases i <;> fin_cases j <;> simp only [flat,face,pre,SimplicialObject.δ,
    ← ConcreteCategory.comp_apply,← Functor.map_comp,← op_comp] <;>
    (first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)]) <;>
    congr 4 <;> ext t <;> fin_cases t <;> rfl

theorem doubled (e : S X 1) (i : Fin 2) (j : Fin 3) :
    pre (SimplexCategory.σ 0) ((simplices (TopCat.of X)).δ j (pre (SimplexCategory.σ i) e)) =
      if j.val + 2*i.val = 2 then flat i e else pre (SimplexCategory.σ 0) e := by
  fin_cases i <;> fin_cases j <;> simp only [flat,face,pre,SimplicialObject.δ,
    ← ConcreteCategory.comp_apply,← Functor.map_comp,← op_comp] <;>
    (first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)]) <;>
    congr 4 <;> ext t <;> fin_cases t <;> rfl

theorem normed (a : (K X).X 2 ⟶ Q) (ha : (K X).d 3 2 ≫ a = 0) :
    Normed (a - (K X).d 2 1 ≫ correction a) := by
  intro i e
  let v := pre (SimplexCategory.σ (i.castSucc)) (pre (SimplexCategory.σ i) e)
  have h : (gen v ≫ (K X).d 3 2) ≫ a = 0 := by
    rw [Category.assoc,ha,Limits.comp_zero]
  rw [gen_d3,Preadditive.sub_comp,Preadditive.add_comp,Preadditive.sub_comp] at h
  rw [Preadditive.comp_sub,← Category.assoc,gen_d2,Preadditive.add_comp,Preadditive.sub_comp,
    gen_correction,gen_correction,gen_correction]
  unfold v at h
  simp only [triple,doubled] at h ⊢
  fin_cases i <;> norm_num at h ⊢
  · exact h
  · exact (sub_eq_zero.mpr (sub_eq_zero.mp h).symm)

theorem normalized (φ : Dual X) :
    ∃ a : (K X).X 2 ⟶ Q, Rep a φ ∧ Normed a := by
  obtain ⟨a,ha⟩ := exists_rep φ
  exact ⟨_,ha.iff_coboundary.mpr ⟨correction a,(sub_sub_cancel a _).symm⟩,
    normed a ha.closed⟩

end Chiral.Shuffle
