-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.ShuffleTriangles

@[expose] public section

/-! Evaluation of the Alexander–Whitney product on one shuffled pair.
Only the two paths that make a single turn contribute. -/
noncomputable section
namespace Chiral.Shuffle
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Simplicial
open CapHomology CapHomology.Mesh.Universal AW Relative LocalForm
variable {X : Type} [TopologicalSpace X]

def both (a : (K X).X 2 ⟶ Q) : (K (X × X)).X 2 ⟶ Q :=
  (inc (ContinuousMap.fst : C(X × X,X))).f 2 ≫ a +
  (inc (ContinuousMap.snd : C(X × X,X))).f 2 ≫ a

theorem join_both (a : (K X).X 2 ⟶ Q) (x y : S X 2) :
    gen (join x y) ≫ both a = gen x ≫ a + gen y ≫ a := by
  unfold both inc
  rw [Preadditive.comp_add,← Category.assoc,gen_map,join_fst,
    ← Category.assoc,gen_map,join_snd]

theorem tile_val (a : (K X).X 2 ⟶ Q) (x y : S X 4) :
    tile x y ≫ cap4 (both a) ≫ both a =
      (gen (front4 x) ≫ a + gen (front4 y) ≫ a) ≫
      (gen (back4 x) ≫ a + gen (back4 y) ≫ a) := by
  rw [tile,← Category.assoc,gen_cap4,Category.assoc,Category.assoc,
    show front4 (join x y) = join (front4 x) (front4 y) from rfl,
    show back4 (join x y) = join (back4 x) (back4 y) from rfl,
    join_both,← Category.assoc,join_both]

theorem scalar (b : Q ⟶ Q) (r : ℚ) : b r = r * b (1 : ℚ) := by
  have h := b.hom.map_smul r (1 : ℚ)
  simpa only [smul_eq_mul,mul_one] using h

theorem commute (b c : Q ⟶ Q) : b ≫ c = c ≫ b := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext (fun r => ?_)
  change c (b r) = b (c r)
  rw [scalar c (b r),scalar b (c r),scalar b r,scalar c r]
  ring

theorem square_val {a : (K X).X 2 ⟶ Q} (ha : Normed a) (x y : S X 2) :
    square x y ≫ cap4 (both a) ≫ both a =
      (gen x ≫ a) ≫ (gen y ≫ a) + (gen x ≫ a) ≫ (gen y ≫ a) := by
  unfold Normed at ha
  simp only [square,Preadditive.add_comp,Preadditive.sub_comp,tile_val]
  simp only [front01222,front01122,front01112,front00122,front00112,front00012,
    back01222,back00012,ha,zero_add,add_zero,Limits.zero_comp,sub_zero]
  rw [commute (gen y ≫ a) (gen x ≫ a)]

end Chiral.Shuffle
