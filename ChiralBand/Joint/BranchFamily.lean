-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.BranchAssemble

@[expose] public section

/-! Localize at one point whose preimages under distinct transformations
are disjoint. The resulting finite sum is constant on the quotient fibers. -/
noncomputable section
namespace Chiral.Branch
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open SphereBand LensTower Relative Orient
open CapHomology hiding Deck
open Topology Set

variable {J X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  (m : J → C(X,X))

theorem separated_zone [Finite J] [CompactSpace X] [T2Space X]
    (z : X) (hz : ∀ i j x, m i x = z → m j x = z → i = j) :
    ∃ O : Set X, IsOpen O ∧ z ∈ O ∧
      ∀ i j x, m i x ∈ closure O → m j x ∈ closure O → i = j := by
  let B := {d : J × J // d.1 ≠ d.2}
  let f (d : B) (x : X) := (m d.val.1 x,m d.val.2 x)
  let S := ⋃ d : B, range (f d)
  have cl : IsClosed S :=
    isClosed_iUnion_of_finite fun d => (isCompact_range
      ((m d.val.1).continuous.prodMk (m d.val.2).continuous)).isClosed
  have safe : (z,z) ∈ Sᶜ := by
    intro h
    obtain ⟨d,x,e⟩ := mem_iUnion.mp h
    exact d.property (hz _ _ x (congrArg Prod.fst e) (congrArg Prod.snd e))
  obtain ⟨U,T,hu,ht,uz,tz,h⟩ := isOpen_prod_iff.mp cl.isOpen_compl z z safe
  obtain ⟨O,hO,ho,ho'⟩ := normal_exists_closure_subset isClosed_singleton (hu.inter ht)
    (singleton_subset_iff.mpr ⟨uz,tz⟩)
  refine ⟨O,hO,ho rfl,fun i j x a b => ?_⟩
  by_contra e
  exact h (show (m i x,m j x) ∈ U ×ˢ T from ⟨(ho' a).1,(ho' b).2⟩)
    (mem_iUnion.mpr ⟨⟨(i,j),e⟩,x,rfl⟩)

variable (p : C(X,Y)) (c : C(X,Z)) (v : Z) (D : Set X)
  (fib : ∀ x y, p x = p y ↔ ∃ i, m i y = x)
  (hc : ∀ x, x ∉ D → c x = v)

include fib in
theorem constant_on_fibers (f : C(X,Z))
    (hf : ∀ i x, m i x ∈ D → f x = c (m i x))
    (ho : ∀ x, (∀ i, m i x ∉ D) → f x = v) : Function.FactorsThrough f p := by
  have a (x y : X) (e : p x = p y) (h : f x ≠ v) : f x = f y := by
    obtain ⟨i,hi⟩ : ∃ i, m i x ∈ D := by
      by_contra! q
      exact h (ho x q)
    have hxy := ((fib (m i x) x).mpr ⟨i,rfl⟩).trans e
    obtain ⟨j,hj⟩ := (fib _ _).mp hxy
    rw [hf i x hi,hf j y (hj.symm ▸ hi),hj]
  intro x y e
  by_cases hx : f x = v
  · by_cases hy : f y = v
    · exact hx.trans hy.symm
    · exact (a y x e.symm hy).symm
  · exact a x y e hx

include fib hc in
theorem localized_degree [Fintype J] (hp : IsQuotientMap p) (cl : IsClosed D)
    (uniq : ∀ i j x, m i x ∈ D → m j x ∈ D → i = j)
    (paths : ∀ i, (ContinuousMap.id X).Homotopic (m i)) :
    ∃ q : C(Y,Z), homologyMap (inc p) 3 ≫ homologyMap (inc q) 3 =
      Fintype.card J • homologyMap (inc c) 3 := by
  let K (i) := m i ⁻¹' D
  obtain ⟨f,hf,ho,hs⟩ := assemble K (fun i => cl.preimage (m i).continuous)
    uniq v (fun i => c.comp (m i)) (fun i x hx => hc _ hx) Finset.univ
  have factor := constant_on_fibers m p c v D fib f
    (fun i _ hx => hf i (Finset.mem_univ i) hx) (fun x h => ho x (fun i _ => h i))
  let q := hp.lift f factor
  have eq : q.comp p = f := ContinuousMap.ext fun x =>
    RealHandle.lift_apply hp f factor x
  have e (i : J) : homologyMap (inc (c.comp (m i))) 3 = homologyMap (inc c) 3 :=
    (maps_homotopic ((ContinuousMap.Homotopic.refl c).comp (paths i))).symm
  refine ⟨q,?_⟩
  have hh : homologyMap (inc p) 3 ≫ homologyMap (inc q) 3 = homologyMap (inc (q.comp p)) 3 := by
    unfold inc
    rw [← homologyMap_comp,← singular.map_comp]
    rfl
  rw [hh,eq,hs]
  simp only [e,Finset.sum_const,Finset.card_univ]

end Chiral.Branch
