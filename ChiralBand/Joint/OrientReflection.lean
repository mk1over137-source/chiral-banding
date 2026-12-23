-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.OrientFold
public import ChiralBand.Joint.OrientAdd
public import ChiralBand.Joint.OrientSphere

@[expose] public section

/-! A detector supported in the upper half turns reflection into a local
sum formula. This proves the sign on the actual compactification used by
the band statement. -/
noncomputable section
namespace Chiral.Orient
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open SphereBand Relative LensTower LocalForm Cap Topology Set
open CapHomology hiding Deck
open ChiralBand

theorem folded_sum (O : Set Space) (hO : closure O ⊆ north) (c : C(Space,Space))
    (hc : ∀ x ∉ O, c x = (↑(0:E3) : Space)) :
    homologyMap (inc c) 3 + homologyMap (inc (c.comp reflection)) 3 =
      homologyMap (inc (c.comp fold)) 3 +
        homologyMap (inc (ContinuousMap.const Space (↑(0:E3) : Space))) 3 := by
  classical
  let U := reflection ⁻¹' (closure O)ᶜ
  let T := (closure O)ᶜ
  have cov : U ∪ T = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    by_cases h : x ∈ closure O
    · exact Or.inl fun e => north_away (hO h) (hO e)
    · exact Or.inr h
  refine sum_push U T (isClosed_closure.isOpen_compl.preimage reflection.continuous)
    isClosed_closure.isOpen_compl cov _ _ _ _ ?_ ?_
  · intro x hx
    have a := hc (reflection x) (fun e => hx (subset_closure e))
    refine ⟨?_,a⟩
    change c x = c (if x ∈ north then x else reflection x)
    split
    · rfl
    · exact (hc x (fun e => ‹x ∉ north› (hO (subset_closure e)))).trans a.symm
  · intro x hx
    have a := hc x (fun e => hx (subset_closure e))
    refine ⟨a,?_⟩
    change c (reflection x) = c (if x ∈ north then x else reflection x)
    split
    · exact (hc _ (fun e => north_away ‹x ∈ north› (hO (subset_closure e)))).trans a.symm
    · rfl

theorem const_zero (v : Space) : homologyMap (inc (ContinuousMap.const Space v)) 3 = 0 := by
  let a := TopCat.ofHom (ContinuousMap.const Space ())
  let b := TopCat.ofHom (ContinuousMap.const Unit v)
  have h : homologyMap (singular.map a) 3 = 0 :=
    (contractibleHomology Unit 3 (by decide)).eq_of_tgt _ _
  change homologyMap (singular.map (a ≫ b)) 3 = _
  rw [singular.map_comp,homologyMap_comp,h,Limits.zero_comp]

theorem reflection_sign : homologyMap (inc reflection) 3 = -𝟙 (H3 Space) := by
  obtain ⟨x,hx⟩ := north_nonempty
  obtain ⟨O,hO,ho,ho'⟩ := normal_exists_closure_subset isClosed_singleton north_open
    (singleton_subset_iff.mpr hx)
  obtain ⟨c,hc,hv⟩ := local_detector hO ⟨x,ho rfl⟩
  have h := folded_sum O ho' c hv
  rw [const_zero,add_zero] at h
  have comp (f : C(Space,Space)) : homologyMap (inc (c.comp f)) 3 =
      homologyMap (inc f) 3 ≫ homologyMap (inc c) 3 := by
    unfold inc
    rw [← homologyMap_comp,← singular.map_comp]
    rfl
  rw [comp,comp,fold_zero,Limits.zero_comp,add_comm,add_eq_zero_iff_eq_neg] at h
  rw [← cancel_mono (homologyMap (inc c) 3),Preadditive.neg_comp,Category.id_comp]
  exact h

end Chiral.Orient
