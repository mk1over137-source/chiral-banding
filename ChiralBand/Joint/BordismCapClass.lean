-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.BordismCapEval

@[expose] public section

/-! The absolute cap map depends only on the homology class of its four-cycle.
Pushing the four-cycle forward produces the pull-cap-push composite. -/
noncomputable section
namespace Chiral.Relative
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology AW

variable {B Y : Type} [TopologicalSpace B] [TopologicalSpace Y]
    (t : Q ⟶ (chains (TopCat.of B)).X 4) (ht : t ≫ (chains (TopCat.of B)).d 4 3 = 0)

def fourClass : Q ⟶ (chains (TopCat.of B)).homology 4 :=
  (chains (TopCat.of B)).liftCycles t 3 (ChainComplex.next_nat_succ 3) ht ≫
    (chains (TopCat.of B)).homologyπ 4

theorem capMap_homology (s : Q ⟶ (chains (TopCat.of B)).X 4)
    (hs : s ≫ (chains (TopCat.of B)).d 4 3 = 0)
    (h : fourClass t ht = fourClass s hs) : capMap t ht = capMap s hs := by
  let K := chains (TopCat.of B)
  obtain ⟨A,π,hπ,w,hw⟩ :=
    (K.liftCycles_comp_homologyπ_eq_iff_up_to_refinements 5 4 3
      (ChainComplex.prev ℕ 4) (ChainComplex.next_nat_succ 3) t s ht hs).mp h
  let l := Projective.factorThru (𝟙 Q) π
  have hl : l ≫ π = 𝟙 Q := Projective.factorThru_comp _ _
  apply capMap_congr t ht s hs (l ≫ w)
  have eq := congrArg (fun f => l ≫ f) hw
  rw [Preadditive.comp_add,← Category.assoc,hl,Category.id_comp,← Category.assoc,hl,
    Category.id_comp,← Category.assoc] at eq
  exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans eq.symm))

include ht in
theorem push_cycle (f : C(B,Y)) :
    (t ≫ (inc f).f 4) ≫ (chains (TopCat.of Y)).d 4 3 = 0 := by
  rw [Category.assoc,(inc f).comm,← Category.assoc,ht,Limits.zero_comp]

theorem capMap_natural (f : C(B,Y)) (φ : Module.Dual ℚ (H2 Y)) :
    capMap (t ≫ (inc f).f 4) (push_cycle t ht f) φ =
      (homologyMap (inc f) 2).hom (capMap t ht ((homologyMap (inc f) 2).hom.dualMap φ)) := by
  rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℚ]
  intro ψ
  rw [map_sub,sub_eq_zero]
  let F := (homologyMap (inc f) 2).hom
  change ψ (capMap _ _ φ) = (F.dualMap ψ) (capMap t ht (F.dualMap φ))
  obtain ⟨a,ha⟩ := exists_rep φ
  obtain ⟨b,hb⟩ := exists_rep ψ
  rw [capMap_eval _ _ ha hb,capMap_eval _ _ (ha.pull f) (hb.pull f)]
  unfold inc
  rw [Category.assoc t,cap4_natural,← Category.assoc t,Category.assoc]

end Chiral.Relative
