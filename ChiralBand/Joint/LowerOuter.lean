-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.LowerResolution
public import ChiralBand.Joint.ShellIrrep

@[expose] public section

/-! The cubic sheet action on the outer lens space has order dividing
three. Its rational third homology has dimension at most one, so this
action fixes every class. All detector coordinates therefore agree. -/
noncomputable section
namespace FreePlug.Detect
open LensTower CategoryTheory CategoryTheory.Limits HomologicalComplex
open CapHomology Chiral.Orient Chiral.Relative Chiral.Pinch

theorem fixed_outer (h : H) (x : H3 L3) :
    pushThree (sheet h) (pushThree outer x) = pushThree outer x := by
  obtain ⟨v,hv⟩ := outer_res h
  have e : (sheet h).comp outer = outer.comp v := ContinuousMap.ext hv
  have cube : (v.comp v).comp v = ContinuousMap.id L3 := by
    apply ContinuousMap.ext
    intro y
    apply outer_injective
    change outer (v (v (v y))) = outer y
    rw [← hv,← hv,← hv,sheet_cube]
  have period (y : H3 L3) :
      pushThree v (pushThree v (pushThree v y)) = y := by
    rw [push_comp,push_comp,cube]
    change (homologyMap (singular.map (𝟙 (TopCat.of L3))) 3).hom y = y
    rw [singular.map_id,homologyMap_id]
    rfl
  have := lens_three.finite
  have r := lens_three.rank
  have f : pushThree v x = x := by
    by_contra ne
    have k := (Chiral.ShellRep.cyclotomic (pushThree v)
      (r.trans (by decide)) period ⟨x,ne⟩).1
    exact (by decide : ¬ (2:ℕ) ≤ 1) (k.symm.trans_le r)
  rw [push_comp,e,← push_comp,f]

private theorem perm_inner (h : H) (k : Fin 3) :
    (sheet h).comp (inner k) = inner (label.symm (h * label k)) := by
  apply ContinuousMap.ext
  intro y
  refine Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_))
  change root h * root (label k) = root (label (label.symm (h * label k)))
  rw [label.apply_symm_apply,root_mul]

theorem equal_reads (x : H3 L3) (i j : Fin 3) :
    (run i).hom (pushThree outer x) = (run j).hom (pushThree outer x) := by
  let h := label j * (label i)⁻¹
  have t : label.symm (h * label i) = j := by
    rw [show h * label i = label j from inv_mul_cancel_right _ _,label.symm_apply_apply]
  have hne (k : Fin 3) (ne : k ≠ i) : label.symm (h * label k) ≠ j := by
    rw [← t]
    exact label.symm.injective.ne (mt mul_left_cancel (label.injective.ne ne))
  symm
  calc
    _ = (run j).hom (pushThree (sheet h) (pushThree outer x)) := by rw [fixed_outer]
    _ = _ := by
      conv_lhs => rw [resolution (pushThree outer x)]
      rw [map_sum,map_sum,Finset.sum_eq_single i]
      · rw [push_comp (inner i) (sheet h),perm_inner,t]
        exact ConcreteCategory.congr_hom ((pick j j).trans (ite_eq_left rfl)) _
      · intro k _ ne
        rw [push_comp (inner k) (sheet h),perm_inner]
        exact ConcreteCategory.congr_hom ((pick j _).trans (ite_eq_right (hne k ne))) _
      · simp

theorem outer_sum (x : H3 L3) :
    ∃ z : H3 S3, pushThree outer x = ∑ i, pushThree (inner i) z := by
  refine ⟨(run 0).hom (pushThree outer x),(resolution _).trans ?_⟩
  exact Finset.sum_congr rfl fun i _ => congrArg (pushThree (inner i)) (equal_reads x i 0)

end FreePlug.Detect
