-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import Mathlib
public import ChiralBand.Law.Planar

@[expose] public section

/-! Three copies of a closed manifold joined along a framed surface.

`τ : S × ℂ → Y` is a tube around a surface in the closed manifold `Y`. The space
`Join τ U` consists of three copies of the complement of the tube and of the
product of `S` with a sphere that has three holes. It is a closed manifold
(`join`), and its signature is three times that of `Y` (`Trio.law`). Both
statements are in `JoinLaw.lean`. -/

set_option backward.isDefEq.respectTransparency false

set_option linter.unusedSectionVars false

noncomputable section

namespace Chiral.Carrier

open Module TopologicalSpace Topology TauCeti ComplexConjugate

section Tools

variable {A Z : Type} [TopologicalSpace A] [TopologicalSpace Z]

/-- A continuous map with a continuous inverse on an open set is an open embedding. -/
theorem open_emb {f : A → Z} (hf : Continuous f) {W : Set Z} (hW : IsOpen W) (fW : ∀ a, f a ∈ W)
    (g : W → A) (hg : Continuous g) (gf : ∀ a, g ⟨f a, fW a⟩ = a) (fg : ∀ z, f (g z) = z) :
    IsOpenEmbedding f := by
  let e : A ≃ₜ W :=
    { toFun a := ⟨f a, fW a⟩
      invFun := g
      left_inv := gf
      right_inv z := Subtype.ext (fg z)
      continuous_toFun := hf.subtype_mk _
      continuous_invFun := hg }
  exact hW.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

end Tools

variable {Y S E V : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [ChartedSpace E Y] [ChartedSpace V S] [ChartedSpace E (S × ℂ)] {n : ℕ}

section Extend

variable {Z : Type} [TopologicalSpace Z] {τ : S × ℂ → Y} (hτ : IsOpenEmbedding τ)

include hτ

omit [T2Space Y] [CompactSpace Y] [T2Space S] [CompactSpace S] in
theorem extend_on {g : S × ℂ → Z} (e : Z) {p : S × ℂ} (hg : ContinuousAt g p) :
    ContinuousAt (Function.extend τ g fun _ ↦ e) (τ p) := by
  rw [← hτ.continuousAt_iff]
  have : (Function.extend τ g fun _ ↦ e) ∘ τ = g := funext fun q ↦ hτ.injective.extend_apply _ _ _
  rwa [this]

omit [CompactSpace Y] [T2Space S] in
theorem extend_off {g : S × ℂ → Z} {e : Z} {k : Y} (hk : k ∉ Set.range τ)
    (hg : ∀ O ∈ 𝓝 e, ∃ R : ℝ, ∀ p : S × ℂ, R < ‖p.2‖ → g p ∈ O) :
    ContinuousAt (Function.extend τ g fun _ ↦ e) k := by
  intro O hO
  rw [Function.extend_apply' _ _ _ hk] at hO
  obtain ⟨R, hR⟩ := hg O hO
  have hC : IsClosed (τ '' (Set.univ ×ˢ Metric.closedBall 0 R)) :=
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image hτ.continuous).isClosed
  refine Filter.mem_map.2 (Filter.mem_of_superset (hC.isOpen_compl.mem_nhds
    fun ⟨p, _, h⟩ ↦ hk ⟨p, h⟩) fun l hl ↦ ?_)
  change Function.extend τ g (fun _ ↦ e) l ∈ O
  by_cases h : l ∈ Set.range τ
  · obtain ⟨p, rfl⟩ := h
    rw [hτ.injective.extend_apply]
    refine hR p (not_le.1 fun c ↦ hl ⟨p, ⟨trivial, ?_⟩, rfl⟩)
    simpa using c
  · rw [Function.extend_apply' _ _ _ h]
    exact mem_of_mem_nhds hO

end Extend

section Space

variable (τ : S × ℂ → Y) (U : C(S, Circle))

/-- The complement of the closed tube of radius three. -/
def outer (τ : S × ℂ → Y) : Set Y := (τ '' (Set.univ ×ˢ Metric.closedBall 0 3))ᶜ

/-- The normal coordinate, infinite off the tube. -/
def hat : Y → OnePoint ℂ := Function.extend τ (fun p ↦ (p.2 : OnePoint ℂ)) fun _ ↦ OnePoint.infty

/-- The inverted normal coordinate, zero off the tube. -/
def tilt : Y → ℂ := Function.extend τ (fun p ↦ ((3 / 4 : ℝ) : ℂ) * (U p.1 : ℂ) * (p.2)⁻¹) fun _ ↦ 0

/-- The position of a point on a sheet. -/
def spot (r : Fin 3) (k : Y) : OnePoint ℂ :=
  match r with
  | 0 => hat τ k
  | 1 => ((1 + tilt τ U k : ℂ) : OnePoint ℂ)
  | 2 => ((-1 + tilt τ U k : ℂ) : OnePoint ℂ)

variable {τ U}

omit [CompactSpace Y] [T2Space S] in
theorem outer_open (hτ : IsOpenEmbedding τ) : IsOpen (outer τ) :=
  ((isCompact_univ.prod (isCompact_closedBall _ _)).image hτ.continuous).isClosed.isOpen_compl

omit [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [TopologicalSpace S] [T2Space S]
  [CompactSpace S] [ChartedSpace E Y] [ChartedSpace V S] [ChartedSpace E (S × ℂ)] in
theorem mem_outer {τ : S × ℂ → Y} (hτ : Function.Injective τ) {p : S × ℂ} :
    τ p ∈ outer τ ↔ 3 < ‖p.2‖ := by
  constructor
  · intro h
    refine not_le.1 fun c ↦ h ⟨p, ⟨trivial, ?_⟩, rfl⟩
    simpa using c
  · rintro h ⟨q, ⟨-, hq⟩, e⟩
    rw [hτ e] at hq
    simp only [Metric.mem_closedBall, dist_zero_right] at hq
    exact not_lt.2 hq h

omit [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [TopologicalSpace S] [T2Space S]
  [CompactSpace S] [ChartedSpace E Y] [ChartedSpace V S] [ChartedSpace E (S × ℂ)] in
theorem outer_off {τ : S × ℂ → Y} {k : Y} (h : k ∉ Set.range τ) : k ∈ outer τ :=
  fun ⟨p, _, e⟩ ↦ h ⟨p, e⟩

omit [T2Space Y] [CompactSpace Y] [T2Space S] [CompactSpace S] in
theorem spot_on (hτ : IsOpenEmbedding τ) (r : Fin 3) (x : S) (v : ℂ) :
    spot τ U r (τ (x, v)) = (leaf (U x) r v : ℂ) := by
  match r with
  | 0 =>
    change hat τ (τ (x, v)) = _
    exact hτ.injective.extend_apply _ _ _
  | 1 => exact congrArg (fun z : ℂ ↦ ((1 + z : ℂ) : OnePoint ℂ)) (hτ.injective.extend_apply _ _ _)
  | 2 => exact congrArg (fun z : ℂ ↦ ((-1 + z : ℂ) : OnePoint ℂ)) (hτ.injective.extend_apply _ _ _)

omit [T2Space Y] [CompactSpace Y] [T2Space S] [CompactSpace S] in
theorem spot_off (r : Fin 3) {k : Y} (h : k ∉ Set.range τ) :
    spot τ U r k = ![OnePoint.infty, ((1 : ℂ) : OnePoint ℂ), ((-1 : ℂ) : OnePoint ℂ)] r := by
  have e : tilt τ U k = 0 := Function.extend_apply' _ _ _ h
  match r with
  | 0 =>
    change hat τ k = _
    exact Function.extend_apply' _ _ _ h
  | 1 =>
    change ((1 + tilt τ U k : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ)
    rw [e, add_zero]
  | 2 =>
    change ((-1 + tilt τ U k : ℂ) : OnePoint ℂ) = ((-1 : ℂ) : OnePoint ℂ)
    rw [e, add_zero]

omit [CompactSpace Y] in
theorem spot_cont (hτ : IsOpenEmbedding τ) (r : Fin 3) : ContinuousOn (spot τ U r) (outer τ) := by
  have h₀ : ContinuousOn (hat τ) (outer τ) := by
    intro k hk
    refine ContinuousAt.continuousWithinAt ?_
    by_cases h : k ∈ Set.range τ
    · obtain ⟨p, rfl⟩ := h
      exact extend_on hτ _ (OnePoint.continuous_coe.comp continuous_snd).continuousAt
    · refine extend_off hτ h fun O hO ↦ ?_
      have := OnePoint.tendsto_coe_infty (X := ℂ) hO
      rw [Filter.mem_map, Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
        Filter.hasBasis_cobounded_norm.mem_iff] at this
      obtain ⟨R, -, hR⟩ := this
      exact ⟨R, fun p hp ↦ hR (show R ≤ ‖p.2‖ from hp.le)⟩
  have h₁ : ContinuousOn (tilt τ U) (outer τ) := by
    intro k hk
    refine ContinuousAt.continuousWithinAt ?_
    by_cases h : k ∈ Set.range τ
    · obtain ⟨p, rfl⟩ := h
      have nz : p.2 ≠ 0 := fun e ↦ by
        have := (mem_outer hτ.injective).1 hk
        rw [e] at this
        norm_num at this
      refine extend_on hτ _ (ContinuousAt.mul (by fun_prop) (continuousAt_snd.inv₀ nz))
    · refine extend_off hτ h fun O hO ↦ ?_
      obtain ⟨ε, hε, sub⟩ := Metric.mem_nhds_iff.1 hO
      refine ⟨ε⁻¹, fun p hp ↦ sub ?_⟩
      have pos : 0 < ‖p.2‖ := (inv_pos.2 hε).trans hp
      rw [mem_ball_zero_iff, norm_mul, norm_mul, Circle.norm_coe, Complex.norm_real, norm_inv,
        Real.norm_of_nonneg (by norm_num)]
      have := (inv_lt_comm₀ hε pos).1 hp
      have := inv_pos.2 pos
      linarith
  match r with
  | 0 => exact h₀
  | 1 => exact OnePoint.continuous_coe.comp_continuousOn (continuousOn_const.add h₁)
  | 2 => exact OnePoint.continuous_coe.comp_continuousOn (continuousOn_const.add h₁)

/-- The three regions of the sphere where the sheets are. -/
def zone (r : Fin 3) : Set (OnePoint ℂ) :=
  match r with
  | 0 => ((↑) '' Metric.closedBall (0 : ℂ) 3)ᶜ
  | 1 => (↑) '' Metric.ball (1 : ℂ) (1 / 4)
  | 2 => (↑) '' Metric.ball (-1 : ℂ) (1 / 4)

theorem zone_open (r : Fin 3) : IsOpen (zone r) := by
  match r with
  | 0 => exact OnePoint.isOpen_compl_image_coe.2 ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩
  | 1 => exact OnePoint.isOpen_image_coe.2 Metric.isOpen_ball
  | 2 => exact OnePoint.isOpen_image_coe.2 Metric.isOpen_ball

theorem zone_disj {r s : Fin 3} {q : OnePoint ℂ} (hr : q ∈ zone r) (hs : q ∈ zone s) : r = s := by
  have one {q : ℂ} (h : ‖q - 1‖ < 1 / 4) : ‖q‖ ≤ 3 := by linarith [near_one q]
  have neg {q : ℂ} (h : ‖q + 1‖ < 1 / 4) : ‖q‖ ≤ 3 := by linarith [near_neg q]
  have two {q : ℂ} (h : ‖q - 1‖ < 1 / 4) (k : ‖q + 1‖ < 1 / 4) : False := by linarith [gap q]
  have m₁ {q : OnePoint ℂ} (h : q ∈ zone 1) : ∃ z : ℂ, q = z ∧ ‖z - 1‖ < 1 / 4 := by
    obtain ⟨z, hz, rfl⟩ := h
    exact ⟨z, rfl, by simpa [dist_eq_norm] using hz⟩
  have m₂ {q : OnePoint ℂ} (h : q ∈ zone 2) : ∃ z : ℂ, q = z ∧ ‖z + 1‖ < 1 / 4 := by
    obtain ⟨z, hz, rfl⟩ := h
    exact ⟨z, rfl, by simpa [dist_eq_norm] using hz⟩
  have m₀ {z : ℂ} (h : (z : OnePoint ℂ) ∈ zone 0) (k : ‖z‖ ≤ 3) : False :=
    h ⟨z, by simpa using k, rfl⟩
  match r, s with
  | 0, 0 => rfl
  | 1, 1 => rfl
  | 2, 2 => rfl
  | 0, 1 =>
    obtain ⟨z, rfl, hz⟩ := m₁ hs
    exact (m₀ hr (one hz)).elim
  | 0, 2 =>
    obtain ⟨z, rfl, hz⟩ := m₂ hs
    exact (m₀ hr (neg hz)).elim
  | 1, 0 =>
    obtain ⟨z, rfl, hz⟩ := m₁ hr
    exact (m₀ hs (one hz)).elim
  | 2, 0 =>
    obtain ⟨z, rfl, hz⟩ := m₂ hr
    exact (m₀ hs (neg hz)).elim
  | 1, 2 =>
    obtain ⟨z, rfl, hz⟩ := m₁ hr
    obtain ⟨w, e, hw⟩ := m₂ hs
    exact (two hz (OnePoint.coe_injective e ▸ hw)).elim
  | 2, 1 =>
    obtain ⟨z, rfl, hz⟩ := m₂ hr
    obtain ⟨w, e, hw⟩ := m₁ hs
    exact (two (OnePoint.coe_injective e ▸ hw) hz).elim

theorem leaf_zone (a : Circle) (r : Fin 3) {v : ℂ} (h : 3 < ‖v‖) :
    ((leaf a r v : ℂ) : OnePoint ℂ) ∈ zone r := by
  have k : ‖((3 / 4 : ℝ) * a * v⁻¹ : ℂ)‖ < 1 / 4 := by
    rw [norm_mul, norm_mul, Circle.norm_coe, Complex.norm_real, norm_inv,
      Real.norm_of_nonneg (by norm_num)]
    have : ‖v‖⁻¹ < 3⁻¹ := inv_strictAnti₀ (by norm_num) h
    linarith
  match r with
  | 0 =>
    rintro ⟨z, hz, e⟩
    rw [OnePoint.coe_injective e] at hz
    simp only [Metric.mem_closedBall, dist_zero_right] at hz
    exact not_lt.2 hz h
  | 1 =>
    refine ⟨_, ?_, rfl⟩
    rwa [Metric.mem_ball, dist_eq_norm, leaf, add_sub_cancel_left]
  | 2 =>
    refine ⟨_, ?_, rfl⟩
    rwa [Metric.mem_ball, dist_eq_norm, leaf, add_sub_cancel_left]

omit [T2Space Y] [CompactSpace Y] [T2Space S] [CompactSpace S] in
theorem spot_zone (hτ : IsOpenEmbedding τ) (r : Fin 3) {k : Y} (hk : k ∈ outer τ) :
    spot τ U r k ∈ zone r := by
  by_cases h : k ∈ Set.range τ
  · obtain ⟨⟨x, v⟩, rfl⟩ := h
    rw [spot_on hτ]
    exact leaf_zone _ _ ((mem_outer hτ.injective).1 hk)
  · rw [spot_off r h]
    match r with
    | 0 =>
      rintro ⟨z, -, e⟩
      exact OnePoint.coe_ne_infty z e
    | 1 => exact ⟨1, Metric.mem_ball_self (by norm_num), rfl⟩
    | 2 => exact ⟨-1, Metric.mem_ball_self (by norm_num), rfl⟩

end Space

section Glue

variable (τ : S × ℂ → Y) (U : C(S, Circle))

/-- The part of the product off the punctures. -/
def hole (S : Type) [TopologicalSpace S] : Opens (S × ℂ) :=
  ⟨{p | p.2 ∈ Holes}, holes_open.preimage continuous_snd⟩

def middle (p : S × ℂ) : Y × OnePoint ℂ := (τ (p.1, pant (U p.1) p.2), p.2)

def plate (r : Fin 3) (k : Y) : Y × OnePoint ℂ := (k, spot τ U r k)

/-- The joined space inside the product with the sphere. -/
def Join : Set (Y × OnePoint ℂ) := middle τ U '' {p | p.2 ∈ Holes} ∪ ⋃ r, plate τ U r '' outer τ

variable {τ U} (hτ : IsOpenEmbedding τ)

include hτ

theorem middle_cont : ContinuousOn (middle τ U) {p | p.2 ∈ Holes} := by
  refine ContinuousOn.prodMk (hτ.continuous.comp_continuousOn ?_)
    (OnePoint.continuous_coe.comp continuous_snd).continuousOn
  exact continuousOn_fst.prodMk (pant_cont.comp (f := fun p : S × ℂ ↦ (U p.1, p.2))
    (by fun_prop) fun _ h ↦ h)

theorem plate_cont (r : Fin 3) : ContinuousOn (plate τ U r) (outer τ) :=
  continuousOn_id.prodMk (spot_cont hτ r)

/-- On a sheet the two descriptions agree. -/
theorem meet (r : Fin 3) (x : S) {v : ℂ} (h : 3 ≤ ‖v‖) :
    middle τ U (x, leaf (U x) r v) = plate τ U r (τ (x, v)) := by
  rw [middle, plate, spot_on hτ, pant_leaf _ r h]

/-- Outside the closed tube every point of the joined space is on a sheet. -/
theorem on_plate {z : Y × OnePoint ℂ} (hz : z ∈ Join τ U) (hk : z.1 ∈ outer τ) :
    ∃ r, plate τ U r z.1 = z := by
  rcases hz with ⟨⟨x, q⟩, hq, rfl⟩ | hz
  · obtain ⟨r, hr⟩ := sheet (U x) ((mem_outer hτ.injective).1 hk)
    refine ⟨r, Prod.ext rfl ?_⟩
    change spot τ U r (τ (x, pant (U x) q)) = q
    rw [spot_on hτ, hr]
  · obtain ⟨r, k, -, rfl⟩ := Set.mem_iUnion.1 hz
    exact ⟨r, rfl⟩

/-- Where the second coordinate is not a puncture the point is in the middle part. -/
theorem in_middle {z : Y × OnePoint ℂ} (hz : z ∈ Join τ U) (hq : z.2 ∈ (↑) '' Holes) :
    ∃ p : S × ℂ, p.2 ∈ Holes ∧ middle τ U p = z := by
  rcases hz with ⟨p, hp, rfl⟩ | hz
  · exact ⟨p, hp, rfl⟩
  · obtain ⟨r, k, hk, rfl⟩ := Set.mem_iUnion.1 hz
    by_cases h : k ∈ Set.range τ
    · obtain ⟨⟨x, v⟩, rfl⟩ := h
      have hv := ((mem_outer hτ.injective).1 hk).le
      exact ⟨(x, leaf (U x) r v), leaf_holes _ _ hv, meet hτ r x hv⟩
    · obtain ⟨q, hq, e⟩ := hq
      have e : (q : OnePoint ℂ) = spot τ U r k := e
      rw [spot_off r h] at e
      match r with
      | 0 => exact absurd e (OnePoint.coe_ne_infty q)
      | 1 => exact absurd (OnePoint.coe_injective e) hq.1
      | 2 => exact absurd (OnePoint.coe_injective e) hq.2

theorem join_compact : IsCompact (Join τ U) := by
  let C : Set (S × ℂ) := {p | ‖p.2‖ ≤ 4 ∧ 1 / 8 ≤ ‖p.2 - 1‖ ∧ 1 / 8 ≤ ‖p.2 + 1‖}
  let D : Set Y := (τ '' {p | ‖p.2‖ < 4})ᶜ
  have hC : IsCompact C := by
    refine (isCompact_univ.prod (isCompact_closedBall (0 : ℂ) 4)).of_isClosed_subset ?_ ?_
    · have a : Continuous fun p : S × ℂ ↦ ‖p.2‖ := by fun_prop
      have b : Continuous fun p : S × ℂ ↦ ‖p.2 - 1‖ := by fun_prop
      have c : Continuous fun p : S × ℂ ↦ ‖p.2 + 1‖ := by fun_prop
      exact (isClosed_le a continuous_const).inter ((isClosed_le continuous_const b).inter
        (isClosed_le continuous_const c))
    · exact fun p hp ↦ ⟨trivial, by simpa using hp.1⟩
  have CH : C ⊆ {p | p.2 ∈ Holes} := by
    rintro ⟨x, q⟩ ⟨-, h, k⟩
    constructor
    · rintro rfl
      norm_num at h
    · rintro rfl
      norm_num at k
  have hD : IsCompact D :=
    (hτ.isOpenMap _ (isOpen_lt (by fun_prop) (by fun_prop))).isClosed_compl.isCompact
  have DO : D ⊆ outer τ := fun k hk ⟨p, ⟨_, hp⟩, e⟩ ↦ hk ⟨p, by
    have : ‖p.2‖ ≤ 3 := by simpa using hp
    exact this.trans_lt (by norm_num : (3 : ℝ) < 4), e⟩
  have eq : Join τ U = middle τ U '' C ∪ ⋃ r, plate τ U r '' D := by
    apply Set.Subset.antisymm
    · rintro _ (⟨⟨x, q⟩, hq, rfl⟩ | hz)
      · by_cases h : size q ≤ 4
        · exact Or.inl ⟨(x, q), core h hq, rfl⟩
        · have h := not_le.1 h
          rw [← pant_norm (U x)] at h
          obtain ⟨r, hr⟩ := sheet (U x) (h.trans' (by norm_num))
          refine Or.inr (Set.mem_iUnion.2 ⟨r, τ (x, pant (U x) q), ?_, ?_⟩)
          · rintro ⟨p, hp, e⟩
            rw [hτ.injective e] at hp
            exact lt_asymm h hp
          · rw [← meet hτ r x (h.le.trans' (by norm_num)), hr]
      · obtain ⟨r, k, hk, rfl⟩ := Set.mem_iUnion.1 hz
        by_cases h : k ∈ D
        · exact Or.inr (Set.mem_iUnion.2 ⟨r, k, h, rfl⟩)
        · obtain ⟨⟨x, v⟩, hv, rfl⟩ := not_not.1 h
          have h₃ := ((mem_outer hτ.injective).1 hk).le
          rw [← meet hτ r x h₃]
          refine Or.inl ⟨_, core ?_ (leaf_holes _ _ h₃), rfl⟩
          rw [← pant_norm (U x), pant_leaf _ _ h₃]
          exact le_of_lt hv
    · refine Set.union_subset_union (Set.image_mono CH) (Set.iUnion_mono fun r ↦ Set.image_mono DO)
  rw [eq]
  exact (hC.image_of_continuousOn ((middle_cont hτ).mono CH)).union
    (isCompact_iUnion fun r ↦ hD.image_of_continuousOn ((plate_cont hτ r).mono DO))

omit hτ in
variable (τ U) in
/-- The middle piece of the joined space. -/
def core_map : hole S → Join τ U := fun p ↦ ⟨middle τ U p, Or.inl ⟨p, p.2, rfl⟩⟩

theorem core_open : IsOpenEmbedding (core_map τ U) := by
  let f := hτ.isEmbedding.toHomeomorph
  let g := (OnePoint.isOpenEmbedding_coe (X := ℂ)).isEmbedding.toHomeomorph
  let W : Set (Join τ U) := {z | z.1.2 ∈ (↑) '' Holes}
  have tube (z : W) : z.1.1.1 ∈ Set.range τ := by
    obtain ⟨p, -, e⟩ := in_middle hτ z.1.2 z.2
    exact ⟨_, congrArg Prod.fst e⟩
  have fin (z : W) : z.1.1.2 ∈ Set.range ((↑) : ℂ → OnePoint ℂ) := by
    obtain ⟨q, -, e⟩ := z.2
    exact ⟨q, e⟩
  have hole' (z : W) : g.symm ⟨_, fin z⟩ ∈ Holes := by
    obtain ⟨q, hq, e⟩ := z.2
    have : g q = ⟨_, fin z⟩ := Subtype.ext e
    rwa [← this, g.symm_apply_apply]
  refine open_emb (((middle_cont hτ).comp_continuous continuous_subtypeVal fun p ↦ p.2).subtype_mk _)
    (W := W) ((OnePoint.isOpen_image_coe.2 holes_open).preimage
      (continuous_snd.comp continuous_subtypeVal))
    (fun p ↦ ⟨_, p.2, rfl⟩) (fun z ↦ ⟨((f.symm ⟨_, tube z⟩).1, g.symm ⟨_, fin z⟩), hole' z⟩)
    ?_ ?_ ?_
  · refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact continuous_fst.comp (f.symm.continuous.comp ((continuous_fst.comp
        (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _))
    · exact g.symm.continuous.comp ((continuous_snd.comp
        (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _)
  · intro p
    refine Subtype.ext (Prod.ext ?_ ?_)
    · have : f (p.1.1, pant (U p.1.1) p.1.2) = ⟨_, tube ⟨core_map τ U p, ⟨_, p.2, rfl⟩⟩⟩ := rfl
      change (f.symm _).1 = _
      rw [← this, f.symm_apply_apply]
    · exact g.symm_apply_apply p.1.2
  · intro z
    obtain ⟨⟨x, q⟩, hq, e⟩ := in_middle hτ z.1.2 z.2
    have a : f.symm ⟨_, tube z⟩ = (x, pant (U x) q) := by
      rw [Homeomorph.symm_apply_eq]
      exact Subtype.ext (congrArg Prod.fst e).symm
    have b : g.symm ⟨_, fin z⟩ = q := by
      rw [Homeomorph.symm_apply_eq]
      exact Subtype.ext (congrArg Prod.snd e).symm
    refine Subtype.ext (Eq.trans ?_ e)
    change middle τ U ((f.symm ⟨_, tube z⟩).1, g.symm ⟨_, fin z⟩) = _
    rw [a, b]

/-- The sheets of the joined space. -/
def sheet_map (r : Fin 3) : (⟨outer τ, outer_open hτ⟩ : Opens Y) → Join τ U :=
  fun k ↦ ⟨plate τ U r k, Or.inr (Set.mem_iUnion.2 ⟨r, k, k.2, rfl⟩)⟩

theorem sheet_open (r : Fin 3) : IsOpenEmbedding (sheet_map (U := U) hτ r) := by
  let W : Set (Join τ U) := {z | z.1.1 ∈ outer τ ∧ z.1.2 ∈ zone r}
  refine open_emb (((plate_cont hτ r).comp_continuous continuous_subtypeVal fun p ↦ p.2).subtype_mk _)
    (W := W) (((outer_open hτ).preimage (continuous_fst.comp continuous_subtypeVal)).inter
      ((zone_open r).preimage (continuous_snd.comp continuous_subtypeVal)))
    (fun k ↦ ⟨k.2, spot_zone hτ r k.2⟩) (fun z ↦ ⟨z.1.1.1, z.2.1⟩) ?_ (fun _ ↦ rfl) ?_
  · exact (continuous_fst.comp (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _
  · intro z
    obtain ⟨s, hs⟩ := on_plate hτ z.1.2 z.2.1
    have : z.1.1.2 ∈ zone s := by
      have := spot_zone (U := U) hτ s z.2.1
      rwa [show spot τ U s z.1.1.1 = z.1.1.2 from congrArg Prod.snd hs] at this
    obtain rfl := zone_disj this z.2.2
    exact Subtype.ext hs

theorem sheet_disj {r s : Fin 3} {k l} (h : sheet_map (U := U) hτ r k = sheet_map hτ s l) :
    r = s := by
  have e : spot τ U r k = spot τ U s l := congrArg (fun z : Join τ U ↦ z.1.2) h
  exact zone_disj (spot_zone hτ r k.2) (e ▸ spot_zone hτ s l.2)

theorem join_all (z : Join τ U) :
    (∃ p, core_map τ U p = z) ∨ ∃ k : _ × Fin 3, sheet_map hτ k.2 k.1 = z := by
  obtain ⟨z, ⟨p, hp, rfl⟩ | hz⟩ := z
  · exact Or.inl ⟨⟨p, hp⟩, rfl⟩
  · obtain ⟨r, k, hk, rfl⟩ := Set.mem_iUnion.1 hz
    exact Or.inr ⟨(⟨k, hk⟩, r), rfl⟩

end Glue

end Chiral.Carrier
