module

public import ChiralBand.Joint.LensTower

@[expose] public section

-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045

namespace LensTower
noncomputable section

section TwoCharts
open Set
open scoped unitInterval
open Path.Homotopic.Quotient
variable {X : Type*} [TopologicalSpace X]

/-- Paths between fixed endpoints in a simply connected chart agree in the
ambient fundamental groupoid. -/
theorem chartPaths {U : Set X} (hU : IsSimplyConnected U) {x y : X}
    (p q : Path x y) (hp : ∀ t, p t ∈ U) (hq : ∀ t, q t ∈ U) :
    p.Homotopic q := by
  let := hU.simplyConnectedSpace
  let a : U := ⟨x, by simpa using hp 0⟩
  let b : U := ⟨y, by simpa using hp 1⟩
  let r : Path a b :=
    { toFun := fun t => ⟨p t, hp t⟩
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }
  let s : Path a b :=
    { toFun := fun t => ⟨q t, hq t⟩
      source' := Subtype.ext q.source
      target' := Subtype.ext q.target }
  exact (SimplyConnectedSpace.paths_homotopic r s).map
    (⟨Subtype.val, continuous_subtypeVal⟩ : C(↥U, X))

/-- If composing a reference path with a short path gives the next reference
path up to homotopy, this holds for an arbitrary path by finite subdivision. -/
theorem extendBySubdivision {ι : Type*} (U : ι → Set X)
    (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i)
    (b : X) (r : ∀ x, Path b x)
    (hs : ∀ {x y : X} (p : Path x y) (i : ι), (∀ t, p t ∈ U i) →
      ((r x).trans p).Homotopic (r y))
    {x y : X} (p : Path x y) : ((r x).trans p).Homotopic (r y) := by
  obtain ⟨t, ht0, htm, ⟨N, htN⟩, hstep⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (c := fun i => p ⁻¹' U i)
      (fun i => (ho i).preimage p.continuous)
      (fun a _ => mem_iUnion.mpr (hc (p a)))
  have all (n : ℕ) : ((r (p 0)).trans (p.subpath 0 (t n))).Homotopic (r (p (t n))) := by
    induction n with
    | zero =>
      rw [ht0, Path.subpath_self]
      exact ⟨Path.Homotopy.transRefl _⟩
    | succ n ih =>
      obtain ⟨i, hi⟩ := hstep n
      have he : ∀ u, (p.subpath (t n) (t (n+1))) u ∈ U i := by
        intro u
        have hu := mem_range_self (f := p.subpath (t n) (t (n+1))) u
        rw [p.range_subpath_of_le _ _ (htm (Nat.le_succ n))] at hu
        exact image_subset_iff.mpr hi hu
      have hseg := hs _ i he
      have htrans : ((p.subpath 0 (t n)).trans (p.subpath (t n) (t (n+1)))).Homotopic
          (p.subpath 0 (t (n+1))) := ⟨Path.Homotopy.subpathTransSubpath _ _ _ _⟩
      rw [← eq, mk_trans, ← eq.mpr htrans, mk_trans, ← trans_assoc,
          ← mk_trans, eq.mpr ih, ← mk_trans, eq.mpr hseg]
  have hz := all N
  rw [htN N le_rfl, Path.subpath_zero_one] at hz
  have uncast {a d : X} (ha : a = x) (hd : d = y)
      (h : ((r a).trans (p.cast ha hd)).Homotopic (r d)) :
      ((r x).trans p).Homotopic (r y) := by
    subst a d
    exact h
  exact uncast _ _ hz

/-- A simply connected open cover by two charts with path-connected
intersection suffices. This is the trivial-groups case of van Kampen. -/
theorem simplyConnectedOfTwoCharts [PathConnectedSpace X] (U V : Set X)
    (hu : IsOpen U) (hv : IsOpen V) (hcov : ∀ x, x ∈ U ∨ x ∈ V)
    (hU : IsSimplyConnected U) (hV : IsSimplyConnected V)
    (hUV : IsPathConnected (U ∩ V)) : SimplyConnectedSpace X := by
  obtain ⟨b, hb⟩ := hUV.nonempty
  have refs (x : X) : ∃ p : Path b x,
      (x ∈ U → ∀ t, p t ∈ U) ∧ (x ∈ V → ∀ t, p t ∈ V) := by
    by_cases hx : x ∈ U
    · by_cases hy : x ∈ V
      · have h := hUV.joinedIn b hb x ⟨hx, hy⟩
        exact ⟨h.somePath, fun _ t => (h.somePath_mem t).1, fun _ t => (h.somePath_mem t).2⟩
      · have h := hU.isPathConnected.joinedIn b hb.1 x hx
        exact ⟨h.somePath, fun _ => h.somePath_mem, fun e => (hy e).elim⟩
    · have h := hV.isPathConnected.joinedIn b hb.2 x ((hcov x).resolve_left hx)
      exact ⟨h.somePath, fun e => (hx e).elim, fun _ => h.somePath_mem⟩
  choose r hr using refs
  let W : Bool → Set X := fun i => if i then U else V
  have ho (i) : IsOpen (W i) := by cases i; exact hv; exact hu
  have hc (x) : ∃ i, x ∈ W i := (hcov x).elim (fun e => ⟨true, e⟩) (fun e => ⟨false, e⟩)
  have hW (i) : IsSimplyConnected (W i) := by cases i; exact hV; exact hU
  have hr' (i) (x) : x ∈ W i → ∀ t, r x t ∈ W i := by
    cases i; exact (hr x).2; exact (hr x).1
  have step {x y : X} (p : Path x y) (i : Bool) (hp : ∀ t, p t ∈ W i) :
      ((r x).trans p).Homotopic (r y) := by
    have hx : x ∈ W i := by simpa using hp 0
    have hy : y ∈ W i := by simpa using hp 1
    apply chartPaths (hW i) _ _ _ (hr' i y hy)
    intro t
    rw [Path.trans_apply]
    split
    · apply hr' i x hx
    · apply hp
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨inferInstance, fun x p => ?_⟩
  have ht := extendBySubdivision W ho hc b r step p
  rw [← eq, mk_trans] at ht
  rw [← eq]
  have he := congrArg (trans (symm (mk (r x)))) ht
  simpa [← trans_assoc] using he

end TwoCharts

open Set Metric Topology

/-- Removing a point of S³ leaves a copy of ℝ³ via stereographic projection. -/
def sphereChart (x : S3) : ↥({x}ᶜ : Set S3) ≃ₜ EuclideanSpace ℝ (Fin 3) := by
  let _ : Fact (Module.finrank ℝ V = 3 + 1) := ⟨dimV⟩
  have h := (stereographic' 3 x).toHomeomorphSourceTarget
  rw [stereographic'_source, stereographic'_target] at h
  exact h.trans (Homeomorph.Set.univ _)

theorem sphereChartSimplyConnected (x : S3) : IsSimplyConnected ({x}ᶜ : Set S3) :=
  (sphereChart x).toHomotopyEquiv.simplyConnectedSpace

/-- The overlap corresponds to punctured ℝ³ in the first chart. -/
theorem sphereOverlap (x y : S3) (hne : x ≠ y) :
    IsPathConnected (({x}ᶜ : Set S3) ∩ {y}ᶜ) := by
  let D : Set S3 := {x}ᶜ
  let a : D := ⟨y, hne.symm⟩
  have hr : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) :=
    Module.one_lt_rank_of_one_lt_finrank (by rw [finrank_euclideanSpace_fin]; decide)
  have h := (sphereChart x).isPathConnected_preimage.mpr
    (isPathConnected_compl_singleton_of_one_lt_rank hr (sphereChart x a))
  have he : Subtype.val '' ((sphereChart x) ⁻¹' ({sphereChart x a}ᶜ)) =
      (({x}ᶜ : Set S3) ∩ {y}ᶜ) := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨w.prop, fun e => hw ?_⟩
      exact congrArg (sphereChart x) (Subtype.ext e)
    · rintro ⟨hz, hzy⟩
      refine ⟨⟨z, hz⟩, fun hza => hzy ?_, rfl⟩
      exact congrArg Subtype.val ((sphereChart x).injective hza)
  rw [← he]
  exact h.image continuous_subtypeVal

theorem sphereSimplyConnected : SimplyConnectedSpace S3 := by
  obtain ⟨x⟩ := (inferInstance : Nonempty S3)
  have hx := ne_neg_of_mem_unit_sphere ℂ x
  refine simplyConnectedOfTwoCharts {x}ᶜ {-x}ᶜ isClosed_singleton.isOpen_compl
    isClosed_singleton.isOpen_compl ?_ (sphereChartSimplyConnected x)
    (sphereChartSimplyConnected (-x)) (sphereOverlap x (-x) hx)
  intro y
  by_cases h : y = x
  · exact Or.inr (h.symm ▸ hx)
  · exact Or.inl h

scoped instance : SimplyConnectedSpace S3 := sphereSimplyConnected

/-- Fundamental groups obtained from universal covering maps, for arbitrary
basepoints. The opposite convention agrees with mathlib's path multiplication. -/
def piL3 (x : L3) : FundamentalGroup L3 x ≃* Hᵐᵒᵖ := by
  let a := (covering3.toIsQuotientMap.surjective x).choose
  exact covering3.fundamentalGroupEquiv (x := x)
    ⟨a, (covering3.toIsQuotientMap.surjective x).choose_spec⟩

def piL9 (x : L9) : FundamentalGroup L9 x ≃* Gᵐᵒᵖ := by
  let a := (covering9.toIsQuotientMap.surjective x).choose
  exact covering9.fundamentalGroupEquiv (x := x)
    ⟨a, (covering9.toIsQuotientMap.surjective x).choose_spec⟩

theorem cardPiL3 (x : L3) : Nat.card (FundamentalGroup L3 x) = 3 :=
  (Nat.card_congr (piL3 x).toEquiv).trans
    ((Nat.card_congr MulOpposite.opEquiv.symm).trans cardH)

theorem cardPiL9 (x : L9) : Nat.card (FundamentalGroup L9 x) = 9 :=
  (Nat.card_congr (piL9 x).toEquiv).trans
    ((Nat.card_congr MulOpposite.opEquiv.symm).trans cardG)

end
end LensTower
