-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.ModMeshOpen

@[expose] public section

/-! Natural homotopy operators preserve the pushout of chains in a two-set
cover. Restricting a null-homotopic correction and iterating it gives a
homotopy to the identity inside that pushout. -/
noncomputable section
namespace ModHom.OpenCover
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology

variable {X : Type} [TopologicalSpace X] (U V : Set X)
  (u : ∀ (Y : TopCat.{0}) (i j : ℕ), (ComplexShape.down ℕ).Rel j i →
      ((chains Y).X i ⟶ (chains Y).X j))
  (hu : ∀ {Y Z : TopCat.{0}} (f : Y ⟶ Z) i j h,
      u Y i j h ≫ (singular.map f).f j = (singular.map f).f i ≫ u Z i j h)

def smallRaise (i j : ℕ) (h : (ComplexShape.down ℕ).Rel j i) :
    (small U V).X i ⟶ (small U V).X j :=
  (comparison U V).f i ≫ u (TopCat.of X) i j h ≫ splitting U V j

include hu in
theorem smallRaise_piece {Y : TopCat.{0}} (f : Y ⟶ TopCat.of X)
    (v : chains Y ⟶ small U V) (e : v ≫ comparison U V = singular.map f)
    (i j : ℕ) (h : (ComplexShape.down ℕ).Rel j i) :
    v.f i ≫ smallRaise U V u i j h = u Y i j h ≫ v.f j := by
  rw [smallRaise, ← Category.assoc, ← comp_f, e, ← Category.assoc, ← hu f, e.symm,
    comp_f,Category.assoc,Category.assoc,split_id,Category.comp_id]

include hu in
theorem smallRaise_comp (i j : ℕ) (h : (ComplexShape.down ℕ).Rel j i) :
    smallRaise U V u i j h ≫ (comparison U V).f j =
      (comparison U V).f i ≫ u (TopCat.of X) i j h := by
  let a := singular.map (left U V)
  let b := singular.map (right U V)
  let ev := HomologicalComplex.eval ModHom.V (.down ℕ) i
  have sq := (IsPushout.of_hasPushout a b).map ev
  apply sq.hom_ext
  · change (pushout.inl a b).f i ≫ _ = (pushout.inl a b).f i ≫ _
    have e : pushout.inl a b ≫ comparison U V = singular.map (into U) := pushout.inl_desc _ _ _
    rw [← Category.assoc, smallRaise_piece U V u hu _ _ e, Category.assoc, ← comp_f, e,
      ← Category.assoc, ← comp_f, e, hu]
  · change (pushout.inr a b).f i ≫ _ = (pushout.inr a b).f i ≫ _
    have e : pushout.inr a b ≫ comparison U V = singular.map (into V) := pushout.inr_desc _ _ _
    rw [← Category.assoc, smallRaise_piece U V u hu _ _ e, Category.assoc, ← comp_f, e,
      ← Category.assoc, ← comp_f, e, hu]

include hu in
theorem restricted_step :
    (𝟙 _ + Homotopy.nullHomotopicMap' (smallRaise U V u)) ≫ comparison U V =
      comparison U V ≫ (𝟙 _ + Homotopy.nullHomotopicMap' (u (TopCat.of X))) := by
  rw [Preadditive.add_comp,Preadditive.comp_add,Category.id_comp,Category.comp_id,
    Homotopy.nullHomotopicMap'_comp,Homotopy.comp_nullHomotopicMap']
  congr 2
  funext i j h
  exact smallRaise_comp U V u hu i j h

include hu in
theorem restrict_subdivision (k : ℕ) :
    ∃ g : small U V ⟶ small U V, Nonempty (Homotopy g (𝟙 _)) ∧
      g ≫ comparison U V = comparison U V ≫
        (Nat.rec (𝟙 _) (fun _ prev => (𝟙 _ + Homotopy.nullHomotopicMap' (u (TopCat.of X))) ≫
          prev) k : chains (TopCat.of X) ⟶ chains (TopCat.of X)) := by
  let a := 𝟙 _ + Homotopy.nullHomotopicMap' (smallRaise U V u)
  let b := 𝟙 _ + Homotopy.nullHomotopicMap' (u (TopCat.of X))
  have hab : a ≫ comparison U V = comparison U V ≫ b := restricted_step U V u hu
  have ha : Homotopy a (𝟙 _) :=
    ((Homotopy.refl (𝟙 (small U V))).add (Homotopy.nullHomotopy' (smallRaise U V u))).trans
      (Homotopy.ofEq (add_zero _))
  induction k with
  | zero =>
    refine ⟨𝟙 _,⟨Homotopy.refl _⟩,?_⟩
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  | succ k ih =>
    obtain ⟨g,⟨hg⟩,e⟩ := ih
    refine ⟨a ≫ g,⟨(ha.compRightId g).trans hg⟩,?_⟩
    rw [Category.assoc,e,← Category.assoc,hab,Category.assoc]

end ModHom.OpenCover
