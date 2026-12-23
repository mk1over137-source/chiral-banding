-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import Mathlib
public import ChiralBand.Law.Rules
public import ChiralBand.Law.CutModel

@[expose] public section

/-! The fold along a cut, and the reflection of a collar.

`fold`, `fold'` : the maps that send the part of the collar below the cut to the
part above it, on the base and on a triple cover that is trivial over `{h < 1}`.
`flop_rev` : the reflection of the line factor of `P × ℝ` reverses every orientation.
`Wall.height` : a height function that is the collar coordinate near a wall.
`reflect` : the collar of a wall has a reflection that reverses the orientation.
The signature law across a wall is proved in `HoleStep.lean`. -/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Chiral.Carrier

open Module TopologicalSpace Topology

section Law

variable {M N E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E M] [ChartedSpace E N]
  {n : ℕ} {π : C(N, M)} {h : C(M, ℝ)} {s : Fin 3 → M → N} {ρ : M → M}
  {o : TauCeti.HomologicalOrientation M E n}

/-- The part of the collar below the cut, folded onto the part above it. -/
def fold (h : C(M, ℝ)) (ρ : M → M) (x : M) : M := if 0 ≤ h x then x else ρ x

/-- The fold on the cover. It keeps the number of the sheet. -/
def fold' (F : Flat h π s) (ρ : M → M) (y : N) : N :=
  if 0 ≤ h (π y) then y else s (F.name y) (ρ (π y))

omit [CompactSpace M] in
theorem fold_cont (Q : Mirror h o ρ) : ContinuousOn (fold h ρ) (upper h (-1)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_if_le (f := fun _ : upper h (-1) ↦ (0 : ℝ)) (g := fun x ↦ h x)
    (f' := fun x ↦ (x : M)) (g' := fun x ↦ ρ x) continuous_const
    (h.continuous.comp continuous_subtypeVal) continuous_subtypeVal.continuousOn ?_ ?_
  · exact Q.cont.comp continuous_subtypeVal.continuousOn fun x hx ↦
      ⟨x.2, show h x < 1 from lt_of_le_of_lt hx one_pos⟩
  · exact fun x hx ↦ (Q.fix x hx.symm).symm

omit [CompactSpace M] [T2Space N] [CompactSpace N] [ChartedSpace E N] in
theorem fold'_foot (F : Flat h π s) (Q : Mirror h o ρ) {y : N} (hy : -1 < h (π y)) :
    π (fold' F ρ y) = fold h ρ (π y) := by
  rw [fold, fold']
  split_ifs with c
  · rfl
  · exact F.sec _ _ (Q.maps ⟨hy, (lt_of_not_ge c).trans one_pos⟩).2

omit [CompactSpace M] [T2Space N] [CompactSpace N] [ChartedSpace E N] in
theorem fold'_cont (F : Flat h π s) (hπ : IsLocalHomeomorph π) (Q : Mirror h o ρ) :
    ContinuousOn (fold' F ρ) {y | -1 < h (π y)} := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_if_le (f := fun _ : {y | -1 < h (π y)} ↦ (0 : ℝ)) (g := fun y ↦ h (π y))
    (f' := fun y ↦ (y : N)) (g' := fun y ↦ s (F.name y) (ρ (π y))) continuous_const
    ((h.comp π).continuous.comp continuous_subtypeVal) continuous_subtypeVal.continuousOn ?_ ?_
  · have key := (sew F hπ Q).continuousOn.comp
      (f := fun y : N ↦ (π y, F.name y)) (s := π ⁻¹' collar h)
      (π.continuous.continuousOn.prodMk ((F.name_cont hπ).mono fun _ hy ↦ hy.2)) fun _ hy ↦ hy
    exact key.comp continuous_subtypeVal.continuousOn fun y hy ↦
      ⟨y.2, show h (π y) < 1 from lt_of_le_of_lt hy one_pos⟩
  · intro y hy
    rw [Q.fix _ hy.symm]
    exact (F.name_spec (hy.symm.trans_lt one_pos)).symm

omit [CompactSpace M] in
theorem fold_even (Q : Mirror h o ρ) {x : M} (hx : x ∈ collar h) :
    fold h ρ (ρ x) = fold h ρ x := by
  have e := Q.odd x hx
  rcases lt_trichotomy (h x) 0 with c | c | c
  · rw [fold, fold, ite_eq_left (by linarith), ite_eq_right (by linarith)]
  · rw [Q.fix x c]
  · rw [fold, fold, ite_eq_right (by linarith), ite_eq_left c.le, Q.inv x hx]

end Law

section Collar

open CategoryTheory TauCeti

variable {P F E : Type} [TopologicalSpace P] [T2Space P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ}

/-- Two orientations that agree at one end of a path agree at the other end. -/
theorem spread {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace E X] {n : ℕ}
    (u v : HomologicalOrientation X E n) {x y : X} (γ : Path x y) (e : u x = v x) : u y = v y := by
  let f : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y := Path.Homotopic.Quotient.mk γ
  have a := u.localOrientationTransport_apply f
  have b := v.localOrientationTransport_apply f
  exact a.symm.trans ((congrArg (localOrientationTransport X E n f) e).trans b)

/-- Reflection in the line factor reverses every orientation. -/
theorem flop_rev [ChartedSpace E (P × ℝ)] (hF : finrank ℝ F = m)
    (u : HomologicalOrientation (P × ℝ) E (m + 1)) :
    u.comap (flop P).isOpenEmbedding = -u := by
  have mid (p : P) : u.comap (flop P).isOpenEmbedding (p, 0) = (-u) (p, 0) := by
    apply ((flop P).isOpenEmbedding.localOrientationEquiv (p, 0) (m + 1)).injective
    rw [HomologicalOrientation.localOrientationEquiv_comap_apply, HomologicalOrientation.neg_apply,
      IsOpenEmbedding.localOrientationEquiv_neg]
    apply Subtype.ext
    rw [LocalOrientation.coe_neg, IsOpenEmbedding.coe_localOrientationEquiv,
      localHomologyIsoOfIsOpenEmbedding_hom]
    -- The reflection fixes the point, but only up to the equation `-0 = 0`.
    have gen (y : P × ℝ) (hy : flop P (p, 0) = y)
        (hf : (⟨flop P, (flop P).continuous⟩ : C(P × ℝ, P × ℝ)) ⁻¹' {y} ⊆ {(p, 0)})
        (k : (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟨flop P, (flop P).continuous⟩ hf
          (m + 1)).hom (u (p, 0)).val = -(u y).val)
        (hg : (⟨flop P, (flop P).continuous⟩ : C(P × ℝ, P × ℝ)) ⁻¹' {flop P (p, 0)} ⊆ {(p, 0)}) :
        (u (flop P (p, 0))).val = -(localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
          ⟨flop P, (flop P).continuous⟩ hg (m + 1)).hom (u (p, 0)).val := by
      subst hy
      rw [k, neg_neg]
    refine gen (p, 0) (Prod.ext rfl neg_zero) ?_ ?_ _
    · intro z hz
      have hz : flop P z = (p, 0) := hz
      exact Prod.ext (Prod.ext_iff.1 hz).1 (neg_eq_zero.1 (Prod.ext_iff.1 hz).2)
    · have hl : (.ofClass (-ContinuousLinearMap.id ℝ ℝ) : C(ℝ, ℝ)) ⁻¹' {0} ⊆ {0} := by
        intro z hz
        have hz : -z = 0 := hz
        exact neg_eq_zero.1 hz
      have hq : (ContinuousMap.id P).prodMap (.ofClass (-ContinuousLinearMap.id ℝ ℝ) : C(ℝ, ℝ)) ⁻¹' {(p, 0)} ⊆ {(p, 0)} := by
        intro z hz
        have hz : (z.1, -z.2) = (p, 0) := hz
        exact Prod.ext (Prod.ext_iff.1 hz).1 (neg_eq_zero.1 (Prod.ext_iff.1 hz).2)
      have line : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
          (.ofClass (-ContinuousLinearMap.id ℝ ℝ) : C(ℝ, ℝ)) hl 1 = (-1 : ℤ) • 𝟙 _ := by
        refine (localHomologyMap_continuousLinearMap_eq_sign_det_smul _ _ hl 1).trans ?_
        congr 1
        simp [ContinuousLinearMap.det]
      have key := localHomologyMap_uliftInt_prodMap_eq_smul (chartAt F p) (mem_chart_source F p)
        (OpenPartialHomeomorph.refl ℝ) (y := 0) trivial hF (finrank_self ℝ)
        (f := ContinuousMap.id P) (g := (.ofClass (-ContinuousLinearMap.id ℝ ℝ) : C(ℝ, ℝ)))
        (fun _ h ↦ h) hl hq
        (a := 1) (b := -1) ((localHomologyMap_eq_id _ rfl _ _).trans (one_smul _ _).symm) line
      refine (ConcreteCategory.congr_hom key (u (p, 0)).val).trans ?_
      simp
  ext ⟨p, t⟩ : 1
  let γ : Path (p, (0 : ℝ)) (p, t) :=
    { toFun r := (p, r * t)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  exact spread _ _ γ (mid p)

end Collar

section Statement

variable {M N P E F : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [TopologicalSpace N] [T2Space N] [CompactSpace N] [TopologicalSpace P] [T2Space P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace E M] [ChartedSpace E N] [ChartedSpace F P]
  {n : ℕ} {π : C(N, M)}

variable {κ : P × ℝ → M} {A B : Set M}

omit [CompactSpace M] [T2Space P] in
/-- A height function that is the collar coordinate near the wall. -/
theorem Wall.height [CompactSpace P] (W : Wall κ A B) :
    ∃ h : C(M, ℝ), (∀ p t, -1 < t → t < 1 → h (κ (p, t)) = t) ∧
      (∀ x ∈ collar h, ∃ p t, -1 < t ∧ t < 1 ∧ κ (p, t) = x) ∧
      (∀ x, h x < 1 → x ∈ A ∪ Set.range κ) ∧ (∀ x, -1 < h x → x ∈ B ∪ Set.range κ) ∧
      ∀ q, h (κ q) = max (-1) (min 1 q.2) := by
  classical
  let f (x : M) : ℝ := if k : ∃ q, κ q = x then max (-1) (min 1 k.choose.2) else
    if x ∈ B then 1 else -1
  have fk (q : P × ℝ) : f (κ q) = max (-1) (min 1 q.2) := by
    have k : ∃ q', κ q' = κ q := ⟨q, rfl⟩
    change dite _ _ _ = _
    rw [dite_eq_left k, W.emb.injective k.choose_spec]
  have far (q : P × ℝ) (hB : κ q ∈ B) : 0 ≤ q.2 := by
    by_contra c
    exact Set.disjoint_left.1 W.apart (W.neg q.1 q.2 (not_le.1 c)) hB
  have far' (q : P × ℝ) (hA : κ q ∈ A) : q.2 ≤ 0 := by
    by_contra c
    exact Set.disjoint_left.1 W.apart hA (W.pos q.1 q.2 (not_le.1 c))
  let C : Set M := κ '' (Set.univ ×ˢ Set.Icc (-1) 1)
  have hC : IsClosed C := ((isCompact_univ.prod isCompact_Icc).image W.emb.continuous).isClosed
  have up (x : M) (hB : x ∈ B) (hx : x ∉ C) : f x = 1 := by
    by_cases k : ∃ q, κ q = x
    · obtain ⟨q, rfl⟩ := k
      have : 1 < q.2 := by
        by_contra c
        exact hx ⟨q, ⟨trivial, by linarith [far q hB], not_lt.1 c⟩, rfl⟩
      rw [fk, min_eq_left this.le]
      norm_num
    · change dite _ _ _ = _
      rw [dite_eq_right k, ite_eq_left hB]
  have dn (x : M) (hA : x ∈ A) (hx : x ∉ C) : f x = -1 := by
    by_cases k : ∃ q, κ q = x
    · obtain ⟨q, rfl⟩ := k
      have : q.2 < -1 := by
        by_contra c
        exact hx ⟨q, ⟨trivial, not_lt.1 c, by linarith [far' q hA]⟩, rfl⟩
      rw [fk, min_eq_right (by linarith), max_eq_left this.le]
    · change dite _ _ _ = _
      rw [dite_eq_right k, ite_eq_right fun hB ↦ Set.disjoint_left.1 W.apart hA hB]
  have cont : Continuous f := by
    refine continuous_iff_continuousAt.2 fun x ↦ ?_
    by_cases k : ∃ q, κ q = x
    · obtain ⟨q, rfl⟩ := k
      rw [← W.emb.continuousAt_iff]
      have : f ∘ κ = fun q ↦ max (-1) (min 1 q.2) := funext fk
      rw [this]
      fun_prop
    · have hx : x ∉ C := fun ⟨q, _, e⟩ ↦ k ⟨q, e⟩
      rcases W.all x with hA | hB | ⟨p, e⟩
      · exact continuousAt_const.congr (Filter.eventually_of_mem
          ((W.openA.inter hC.isOpen_compl).mem_nhds ⟨hA, hx⟩) fun z hz ↦ (dn z hz.1 hz.2).symm)
      · exact continuousAt_const.congr (Filter.eventually_of_mem
          ((W.openB.inter hC.isOpen_compl).mem_nhds ⟨hB, hx⟩) fun z hz ↦ (up z hz.1 hz.2).symm)
      · exact absurd ⟨_, e⟩ k
  refine ⟨⟨f, cont⟩, fun p t lt gt ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fk⟩
  · refine (fk _).trans ?_
    rw [min_eq_right gt.le, max_eq_right lt.le]
  · by_cases k : ∃ q, κ q = x
    · obtain ⟨⟨p, t⟩, rfl⟩ := k
      have a : -1 < f (κ (p, t)) := hx.1
      have b : f (κ (p, t)) < 1 := hx.2
      rw [fk] at a b
      have a' : -1 < t := by
        rcases lt_max_iff.1 a with c | c
        · exact absurd c (lt_irrefl _)
        · exact (lt_min_iff.1 c).2
      have b' : t < 1 := by
        rcases min_lt_iff.1 (max_lt_iff.1 b).2 with c | c
        · exact absurd c (lt_irrefl _)
        · exact c
      exact ⟨p, t, a', b', rfl⟩
    · have hC : x ∉ C := fun ⟨q, _, e⟩ ↦ k ⟨q, e⟩
      have a : -1 < f x := hx.1
      have b : f x < 1 := hx.2
      rcases W.all x with hA | hB | ⟨p, e⟩
      · exact absurd a (by rw [dn x hA hC]; exact lt_irrefl _)
      · exact absurd b (by rw [up x hB hC]; exact lt_irrefl _)
      · exact absurd ⟨_, e⟩ k
  · by_cases k : x ∈ Set.range κ
    · exact Or.inr k
    · have hC : x ∉ C := fun ⟨q, _, e⟩ ↦ k ⟨q, e⟩
      have b : f x < 1 := hx
      rcases W.all x with hA | hB | ⟨p, e⟩
      · exact Or.inl hA
      · exact absurd b (by rw [up x hB hC]; exact lt_irrefl _)
      · exact absurd ⟨_, e⟩ k
  · by_cases k : x ∈ Set.range κ
    · exact Or.inr k
    · have hC : x ∉ C := fun ⟨q, _, e⟩ ↦ k ⟨q, e⟩
      have a : -1 < f x := hx
      rcases W.all x with hA | hB | ⟨p, e⟩
      · exact absurd a (by rw [dn x hA hC]; exact lt_irrefl _)
      · exact Or.inl hB
      · exact absurd ⟨_, e⟩ k

omit [CompactSpace M] in
/-- The collar of a wall has a reflection that reverses the orientation. -/
theorem reflect (hF : finrank ℝ F + 1 = n) (o : TauCeti.HomologicalOrientation M E n)
    (emb : IsOpenEmbedding κ) {h : C(M, ℝ)} (hh : ∀ p t, -1 < t → t < 1 → h (κ (p, t)) = t)
    (onto : ∀ x ∈ collar h, ∃ p t, -1 < t ∧ t < 1 ∧ κ (p, t) = x) :
    ∃ ρ : M → M, Mirror h o ρ ∧ ∀ q, ρ (κ q) = κ (flop P q) := by
  classical
  subst hF
  let ρ (x : M) : M := if k : ∃ q, κ q = x then κ (flop P k.choose) else x
  have ρk (q : P × ℝ) : ρ (κ q) = κ (flop P q) := by
    have k : ∃ q', κ q' = κ q := ⟨q, rfl⟩
    change dite _ _ _ = _
    rw [dite_eq_left k, emb.injective k.choose_spec]
  have two (q : P × ℝ) : flop P (flop P q) = q := Prod.ext rfl (neg_neg _)
  refine ⟨ρ, ⟨?_, ?_, ?_, ?_, fun e ↦ ?_⟩, ρk⟩
  · intro x hx
    obtain ⟨p, t, -, -, rfl⟩ := onto x hx
    refine ContinuousAt.continuousWithinAt ?_
    rw [← emb.continuousAt_iff]
    have : ρ ∘ κ = κ ∘ flop P := funext ρk
    rw [this]
    exact (emb.continuous.comp (flop P).continuous).continuousAt
  · intro x hx
    obtain ⟨p, t, a, b, rfl⟩ := onto x hx
    rw [ρk, hh p t a b]
    exact hh p (-t) (neg_lt_neg b) (neg_lt.1 a)
  · intro x hx
    obtain ⟨p, t, a, b, rfl⟩ := onto x hx
    rw [ρk, ρk, two]
  · intro x hx
    obtain ⟨p, t, a, b, rfl⟩ := onto x (by
      constructor
      · change -1 < h x
        rw [hx]
        norm_num
      · change h x < 1
        rw [hx]
        norm_num)
    rw [hh p t a b] at hx
    subst hx
    rw [ρk]
    exact congrArg κ (Prod.ext rfl neg_zero)
  · -- Both sides pull back to the same orientation of the product.
    let _ : ChartedSpace E (P × ℝ) := charts emb.isLocalHomeomorph
    refine test fun x ↦ ?_
    let S : Opens (P × ℝ) := ⟨{q | -1 < q.2 ∧ q.2 < 1},
      (isOpen_Ioo (a := (-1 : ℝ)) (b := 1)).preimage continuous_snd⟩
    have mem (q : S) : κ q ∈ collar h := by
      have e := hh q.1.1 q.1.2 q.2.1 q.2.2
      exact ⟨lt_of_lt_of_eq q.2.1 e.symm, lt_of_eq_of_lt e q.2.2⟩
    let j : S → collar h := fun q ↦ ⟨κ q, mem q⟩
    have hv : IsOpenEmbedding (within (collar h) ∘ j) := emb.comp S.isOpenEmbedding'
    have hj : IsOpenEmbedding j := (within_open _).isLocalHomeomorph.isOpenEmbedding_of_comp hv
      ((emb.continuous.comp continuous_subtypeVal).subtype_mk _)
    have sj : Function.Surjective j := fun ⟨x, hx⟩ ↦ by
      obtain ⟨p, t, a, b, rfl⟩ := onto x hx
      exact ⟨⟨(p, t), a, b⟩, rfl⟩
    have hf : IsOpenEmbedding (κ ∘ flop P) := emb.comp (flop P).isOpenEmbedding
    have main : (o.comap e).comap hj = ((-o).comap (within_open (collar h))).comap hj := by
      rw [o.comap_comap_of_comp_eq e hj (hf.comp S.isOpenEmbedding') (funext fun q ↦ ρk q),
        ← o.comap_comap hf S.isOpenEmbedding', ← o.comap_comap emb (flop P).isOpenEmbedding,
        flop_rev rfl, (-o).comap_comap_of_comp_eq (within_open _) hj
          (emb.comp S.isOpenEmbedding') rfl, ← (-o).comap_comap emb S.isOpenEmbedding',
        TauCeti.HomologicalOrientation.comap_neg o emb]
    refine ⟨⊤, trivial, ?_⟩
    congr 1
    ext x : 1
    obtain ⟨q, rfl⟩ := sj x
    have := congrArg (hj.localOrientationEquiv q _) (DFunLike.congr_fun main q)
    rwa [TauCeti.HomologicalOrientation.localOrientationEquiv_comap_apply,
      TauCeti.HomologicalOrientation.localOrientationEquiv_comap_apply] at this

end Statement

end Chiral.Carrier
