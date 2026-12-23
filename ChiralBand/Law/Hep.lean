-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Law.Generic

@[expose] public section

/-! Extending a homotopy from one sheet of an evenly covered piece, equivariantly. -/

noncomputable section

namespace Chiral.Hep

open Topology
open scoped unitInterval

variable {E F : Type} [TopologicalSpace E] [CompactSpace E] [T2Space E]
  [TopologicalSpace F] [CompactSpace F]

/-- Two functions at once. -/
abbrev Two := ℂ × ℂ

/-- A homotopy given on one sheet of a piece with three disjoint sheets extends to an
equivariant change of the whole map, inside an open set of values. -/
theorem extend {ω : ℂ} (h3 : ω ^ 3 = 1) (r : C(E, E)) (r3 : ∀ x, r (r (r x)) = x)
    {O : Set Two} (hO : IsOpen O) (sO : ∀ v ∈ O, ω • v ∈ O) (f : C(E, Two))
    (ef : ∀ x, f (r x) = ω • f x) (fO : ∀ x, f x ∈ O) (n : C(F, E)) (ni : Function.Injective n)
    (n1 : ∀ x y, r (n x) ≠ n y) (n2 : ∀ x y, r (r (n x)) ≠ n y) (H : C(I × F, Two))
    (H0 : ∀ x, H (0, x) = f (n x)) (HO : ∀ p, H p ∈ O) :
    ∃ g : C(E, Two), (∀ x, g (r x) = ω • g x) ∧ (∀ x, g x ∈ O) ∧ ∀ x, g (n x) = H (1, x) := by
  classical
  -- the closed set on which the extension is prescribed
  let S := E ⊕ (I × F)
  let j : S → I × E := Sum.elim (fun x ↦ (0, x)) fun p ↦ (p.1, n p.2)
  have jc : Continuous j := continuous_sumElim.2 ⟨by fun_prop, by fun_prop⟩
  let K := Set.range j
  have cK : IsClosed K := (isCompact_range jc).isClosed
  let j' : C(S, K) := ⟨Set.rangeFactorization j, jc.subtype_mk _⟩
  have qj : IsQuotientMap j' :=
    (jc.subtype_mk _).isClosedMap.isQuotientMap (jc.subtype_mk _) Set.rangeFactorization_surjective
  let v : C(S, Two) := ⟨Sum.elim f H, continuous_sumElim.2 ⟨f.continuous, H.continuous⟩⟩
  have vj : ∀ a b, j' a = j' b → v a = v b := by
    intro a b e
    have e' : j a = j b := congrArg Subtype.val e
    rcases a with a | ⟨t, a⟩ <;> rcases b with b | ⟨s, b⟩ <;>
      simp only [j, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at e'
    · exact congrArg f e'.2
    · obtain ⟨rfl, rfl⟩ := e'; exact (H0 b).symm
    · obtain ⟨rfl, rfl⟩ := e'; exact H0 a
    · obtain ⟨rfl, k⟩ := e'; cases ni k; rfl
  let v' : C(K, Two) := qj.lift v vj
  obtain ⟨V, hV⟩ := ContinuousMap.exists_restrict_eq cK v'
  have Vj (a : S) : V (j a) = v a := by
    have := congrArg (fun k : C(K, Two) ↦ k (j' a)) hV
    exact this.trans (congrArg (fun k : C(S, Two) ↦ k a) (qj.lift_comp v vj))
  have V0 (x : E) : V (0, x) = f x := Vj (.inl x)
  have Vn (t : I) (x : F) : V (t, n x) = H (t, x) := Vj (.inr (t, x))
  -- a neighbourhood where the extension is allowed
  let A : Set E := {x | ∀ t : I, V (t, x) ∈ O}
  have oA : IsOpen A := by
    have : A = (Prod.snd '' (V ⁻¹' O)ᶜ)ᶜ := by
      ext x
      simp only [A, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_image, Prod.exists,
        exists_eq_right, Set.mem_preimage, not_exists, not_not]
    rw [this, isOpen_compl_iff]
    exact isClosedMap_snd_of_compactSpace _ (hO.preimage V.continuous).isClosed_compl
  let N : Set E := Set.range n
  have cN : IsCompact N := isCompact_range n.continuous
  have c1 : IsCompact (r '' N) := cN.image r.continuous
  have c2 : IsCompact (r '' (r '' N)) := c1.image r.continuous
  have d1 : Disjoint N (r '' N ∪ r '' (r '' N)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨y, rfl⟩ (⟨_, ⟨x, rfl⟩, e⟩ | ⟨_, ⟨_, ⟨x, rfl⟩, rfl⟩, e⟩)
    · exact n1 x y e
    · exact n2 x y e
  obtain ⟨P, Q, oP, oQ, NP, NQ, PQ⟩ := SeparatedNhds.of_isCompact_isCompact cN (c1.union c2) d1
  let B : Set E := A ∩ P ∩ (r ⁻¹' Q) ∩ (r ⁻¹' (r ⁻¹' Q))
  have oB : IsOpen B := ((oA.inter oP).inter (oQ.preimage r.continuous)).inter
    ((oQ.preimage r.continuous).preimage r.continuous)
  have NB : N ⊆ B := by
    rintro _ ⟨x, rfl⟩
    refine ⟨⟨⟨fun t ↦ ?_, NP ⟨x, rfl⟩⟩, NQ (.inl ⟨_, ⟨x, rfl⟩, rfl⟩)⟩,
      NQ (.inr ⟨_, ⟨_, ⟨x, rfl⟩, rfl⟩, rfl⟩)⟩
    rw [Vn]; exact HO _
  have b1 {x : E} (hx : x ∈ B) : r x ∉ B := fun k ↦ Set.disjoint_left.1 PQ k.1.1.2 hx.1.2
  have b2 {x : E} (hx : x ∈ B) : r (r x) ∉ B := fun k ↦ Set.disjoint_left.1 PQ k.1.1.2 hx.2
  obtain ⟨u, u0, u1, -⟩ := exists_continuous_zero_one_of_isClosed oB.isClosed_compl cN.isClosed
    (Set.disjoint_left.2 fun x hx k ↦ hx (NB k))
  let u' : C(E, I) := ⟨fun x ↦ Set.projIcc 0 1 zero_le_one (u x), by fun_prop⟩
  have u'0 {x : E} (hx : x ∉ B) : u' x = 0 := by
    change Set.projIcc (0 : ℝ) 1 zero_le_one (u x) = 0
    rw [u0 hx]; exact Set.projIcc_left (zero_le_one' ℝ)
  have u'1 (x : F) : u' (n x) = 1 := by
    change Set.projIcc (0 : ℝ) 1 zero_le_one (u (n x)) = 1
    rw [u1 ⟨x, rfl⟩]; exact Set.projIcc_right (zero_le_one' ℝ)
  let d : C(E, Two) := ⟨fun x ↦ V (u' x, x) - f x, by fun_prop⟩
  have d0 {x : E} (hx : x ∉ B) : d x = 0 := by
    change V (u' x, x) - f x = 0
    rw [u'0 hx, V0, sub_self]
  let g : C(E, Two) := ⟨fun x ↦ f x + d x + ω ^ 2 • d (r x) + ω • d (r (r x)), by fun_prop⟩
  have hg (x : E) : g x = f x + d x + ω ^ 2 • d (r x) + ω • d (r (r x)) := rfl
  have eg (x : E) : g (r x) = ω • g x := by
    rw [hg, hg, r3, ef, smul_add, smul_add, smul_add, smul_smul, smul_smul, ← pow_succ', h3,
      one_smul, ← pow_two]
    abel
  have near {x : E} (hx : x ∈ B) : g x = V (u' x, x) := by
    rw [hg, d0 (b1 hx), d0 (b2 hx), smul_zero, smul_zero, add_zero, add_zero]
    exact add_sub_cancel _ _
  have gB {x : E} (hx : x ∈ B) : g x ∈ O := by rw [near hx]; exact hx.1.1.1 _
  refine ⟨g, eg, fun x ↦ ?_, fun x ↦ ?_⟩
  · by_cases h0 : x ∈ B
    · exact gB h0
    by_cases h1 : r x ∈ B
    · have := sO _ (sO _ (gB h1))
      rw [eg, smul_smul, smul_smul, ← pow_two, ← pow_succ, h3, one_smul] at this
      exact this
    by_cases h2 : r (r x) ∈ B
    · have := sO _ (gB h2)
      rw [eg, eg, smul_smul, smul_smul, ← pow_two, ← pow_succ, h3, one_smul] at this
      exact this
    · rw [hg, d0 h0, d0 h1, d0 h2, smul_zero, smul_zero, add_zero, add_zero, add_zero]
      exact fO x
  · rw [near (NB ⟨x, rfl⟩), u'1, Vn]

end Chiral.Hep
