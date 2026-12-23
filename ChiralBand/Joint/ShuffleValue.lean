-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.ShuffleCycle
public import ChiralBand.Joint.ShuffleEval

@[expose] public section

/-! The square of a sum of the two projection pullbacks, evaluated
on the shuffle class, is twice the product of the two evaluations. -/
noncomputable section
namespace Chiral.Shuffle
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Simplicial
open CapHomology CapHomology.Mesh.Universal AW Relative LocalForm
variable {X : Type} [TopologicalSpace X]

variable {a : (K X).X 2 ⟶ Q} {φ : Dual X}

theorem row_val (ha : Normed a) (x : S X 2) :
    extendRow (square x) ≫ cap4 (both a) ≫ both a =
      a ≫ (gen x ≫ a) + a ≫ (gen x ≫ a) := by
  apply gen_ext
  intro y
  rw [← Category.assoc,gen_row,square_val ha,Preadditive.comp_add,
    ← Category.assoc (gen y),commute (gen y ≫ a) (gen x ≫ a)]

theorem column_val (ha : Normed a) (w : Q ⟶ (K X).X 2) :
    column w ≫ cap4 (both a) ≫ both a =
      a ≫ (w ≫ a) + a ≫ (w ≫ a) := by
  apply gen_ext
  intro x
  rw [column,← Category.assoc,gen_row,Category.assoc,row_val ha,
    Preadditive.comp_add,Preadditive.comp_add,← Category.assoc w,← Category.assoc (gen x),
    commute (w ≫ a) (gen x ≫ a)]

theorem value (ha : Normed a) (z w : Q ⟶ (K X).X 2) :
    (((z ≫ column w) ≫ cap4 (both a)) ≫ both a) (1 : ℚ) =
      2 * ((z ≫ a) (1 : ℚ)) * ((w ≫ a) (1 : ℚ)) := by
  rw [Category.assoc,Category.assoc,column_val ha,Preadditive.comp_add,← Category.assoc]
  change (w ≫ a) ((z ≫ a) (1 : ℚ)) + (w ≫ a) ((z ≫ a) (1 : ℚ)) = _
  rw [scalar (w ≫ a) ((z ≫ a) (1 : ℚ))]
  ring

theorem agree {b : (K X).X 2 ⟶ Q} (h : Rep a φ) (g : Rep b φ)
    (z : Q ⟶ (K X).X 2) (hz : z ≫ (K X).d 2 1 = 0) : z ≫ a = z ≫ b := by
  obtain ⟨u,hu⟩ := h.coboundary g
  rw [← sub_eq_zero,← Preadditive.comp_sub,← hu,← Category.assoc,hz,Limits.zero_comp]

theorem evaluated (h : Rep a φ) (z w : Q ⟶ (K X).X 2)
    (hz : z ≫ (K X).d 2 1 = 0) (hw : w ≫ (K X).d 2 1 = 0) :
    sqr (class4 (z ≫ column w) (cycle z w hz hw))
        (pull ContinuousMap.fst φ + pull ContinuousMap.snd φ) =
      2 * ((z ≫ a) (1 : ℚ)) * ((w ≫ a) (1 : ℚ)) := by
  obtain ⟨b,g,hn⟩ := normalized φ
  have hb : Rep (both b) (pull ContinuousMap.fst φ + pull ContinuousMap.snd φ) :=
    (g.pull ContinuousMap.fst).add (g.pull ContinuousMap.snd)
  rw [sqr,capH4_class4,capMap_eval _ _ hb hb,value hn,agree h g z hz,agree h g w hw]

end Chiral.Shuffle
