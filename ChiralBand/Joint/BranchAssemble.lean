-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.OrientReflection

@[expose] public section

/-! Finite sums of maps supported on disjoint closed sets. -/
noncomputable section
namespace Chiral.Branch
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open SphereBand LensTower Relative Orient
open CapHomology hiding Deck
open Topology Set

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem const_null (v : Y) : homologyMap (inc (ContinuousMap.const X v)) 3 = 0 := by
  let a := TopCat.ofHom (ContinuousMap.const X ())
  let b := TopCat.ofHom (ContinuousMap.const Unit v)
  have h : homologyMap (singular.map a) 3 = 0 :=
    (contractibleHomology Unit 3 (by decide)).eq_of_tgt _ _
  change homologyMap (singular.map (a ≫ b)) 3 = _
  rw [singular.map_comp,homologyMap_comp,h,Limits.zero_comp]

theorem join_two (U T : Set X) (hu : IsOpen U) (ht : IsOpen T) (cov : U ∪ T = univ)
    (v : Y) (f g : C(X,Y)) (hf : ∀ x ∈ T, f x = v) (hg : ∀ x ∈ U, g x = v) :
    ∃ h : C(X,Y), EqOn h f U ∧ EqOn h g T ∧
      homologyMap (inc h) 3 = homologyMap (inc f) 3 + homologyMap (inc g) 3 := by
  classical
  let h (x : X) := if x ∈ U then f x else g x
  have e : EqOn h f U := fun x hx => ite_eq_left hx
  have e' : EqOn h g T := by
    intro x hx
    unfold h
    split
    · exact (hf x hx).trans (hg x ‹x ∈ U›).symm
    · rfl
  have a := f.continuous.continuousOn.congr e
  have b := g.continuous.continuousOn.congr e'
  have c := a.union_of_isOpen b hu ht
  rw [cov,continuousOn_univ] at c
  let k : C(X,Y) := ⟨h,c⟩
  refine ⟨k,e,e',?_⟩
  have t := sum_push U T hu ht cov f g k (ContinuousMap.const X v)
    (fun x hx => ⟨(e hx).symm,hg x hx⟩) (fun x hx => ⟨hf x hx,(e' hx).symm⟩)
  rw [const_null,add_zero] at t
  exact t.symm

theorem assemble {J : Type} (K : J → Set X) (hc : ∀ i, IsClosed (K i))
    (hd : ∀ i j x, x ∈ K i → x ∈ K j → i = j) (v : Y) (f : J → C(X,Y))
    (hv : ∀ i x, x ∉ K i → f i x = v) (s : Finset J) :
    ∃ h : C(X,Y), (∀ i ∈ s, EqOn h (f i) (K i)) ∧
      (∀ x, (∀ i ∈ s, x ∉ K i) → h x = v) ∧
      homologyMap (inc h) 3 = ∑ i ∈ s, homologyMap (inc (f i)) 3 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨ContinuousMap.const X v,by simp,fun _ _ => rfl,by rw [const_null,Finset.sum_empty]⟩
  | @insert i s hi ih =>
    obtain ⟨g,he,hg,hs⟩ := ih
    let U := (⋃ j ∈ s, K j)ᶜ
    have hu : IsOpen U := (s.finite_toSet.isClosed_biUnion (fun j _ => hc j)).isOpen_compl
    have hu' (x) : x ∈ U ↔ ∀ j ∈ s, x ∉ K j := by simp [U]
    have a (x) (hx : x ∈ K i) : x ∈ U :=
      (hu' x).mpr fun j hj h => hi ((hd j i x h hx) ▸ hj)
    have cov : U ∪ (K i)ᶜ = univ :=
      eq_univ_of_forall fun x => or_iff_not_imp_right.mpr fun h => a x (not_not.mp h)
    obtain ⟨k,ku,kt,ke⟩ := join_two U _ hu (hc i).isOpen_compl cov v (f i) g (hv i)
      (fun x hx => hg x ((hu' x).mp hx))
    refine ⟨k,?_,?_,by rw [ke,hs,Finset.sum_insert hi]⟩
    · intro j hj x hx
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact ku (a x hx)
      · exact (kt (fun h => hi ((hd j i x hx h) ▸ hj))).trans (he j hj hx)
    · intro x hx
      have ht := hx i (Finset.mem_insert_self _ _)
      exact (kt ht).trans (hg _ fun j hj => hx j (Finset.mem_insert_of_mem hj))

end Chiral.Branch
