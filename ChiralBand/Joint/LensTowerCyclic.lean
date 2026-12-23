module

public import ChiralBand.Joint.LensTowerPull

@[expose] public section

-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045

/-!
Construct a three-sheeted covering from a character on the fundamental group.
The fiber labels are relative to arbitrary reference paths. The topology is
defined by transport along paths in open neighborhoods.
-/
noncomputable section
namespace LensTower.Cyclic
open Set Topology Filter
open Path.Homotopic.Quotient

abbrev Deck := Multiplicative (ZMod 3)
variable {W : Type*} [TopologicalSpace W] {b : W}
  (χ : FundamentalGroup W b →* Deck)

structure Total (χ : FundamentalGroup W b →* Deck) where
  point : W
  tag : Deck

def pr (z : Total χ) : W := z.point

def fiberEquiv (x : W) : (pr χ ⁻¹' {x}) ≃ Deck where
  toFun z := z.val.tag
  invFun a := ⟨⟨x, a⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨y, a⟩, h⟩
    change y = x at h
    subst y
    rfl
  right_inv _ := rfl

theorem degree (x : W) : Nat.card (pr χ ⁻¹' {x}) = 3 :=
  (Nat.card_congr (fiberEquiv χ x)).trans (Nat.card_zmod 3)

variable [PathConnectedSpace W]

def reference (b x : W) : Path.Homotopic.Quotient b x := by
  classical
  exact if h : x = b then (refl b).cast rfl h else mk (PathConnectedSpace.somePath b x)

@[simp] theorem reference_self (b : W) : reference b b = refl b := by simp [reference]

def wt {x y : W} (γ : Path.Homotopic.Quotient x y) : Deck :=
  χ (.fromPath (((reference b x).trans γ).trans (reference b y).symm))

theorem wt_trans {x y z : W} (γ : Path.Homotopic.Quotient x y)
    (δ : Path.Homotopic.Quotient y z) : wt χ (γ.trans δ) = wt χ γ * wt χ δ := by
  unfold wt
  rw [mul_comm, ← map_mul, FundamentalGroup.mul_def]
  change χ (FundamentalGroup.fromPath _) = χ (FundamentalGroup.fromPath _)
  congr 2
  simp only [FundamentalGroup.fromPath, FundamentalGroup.fromArrow, trans_assoc]
  rw [← trans_assoc (reference b y).symm, symm_trans, refl_trans]

theorem wt_refl (x : W) : wt χ (refl x) = 1 := by
  unfold wt
  rw [trans_refl, trans_symm]
  exact map_one χ

theorem wt_loop (γ : Path.Homotopic.Quotient b b) : wt χ γ = χ (.fromPath γ) := by
  unfold wt
  rw [reference_self, refl_trans]
  have h : (refl b).symm = refl b := by
    simpa using symm_trans (refl b)
  rw [h, trans_refl]

instance : TopologicalSpace (Total χ) where
  IsOpen O := ∀ z ∈ O, ∃ U : Set W, IsOpen U ∧ z.point ∈ U ∧
    ∀ y (γ : Path z.point y), (∀ t, γ t ∈ U) → (⟨y, z.tag * wt χ (mk γ)⟩ : Total χ) ∈ O
  isOpen_univ z _ := ⟨univ, isOpen_univ, trivial, fun _ _ _ => trivial⟩
  isOpen_inter O P hO hP z hz := by
    obtain ⟨U, hu, hx, hs⟩ := hO z hz.1
    obtain ⟨V, hv, hy, ht⟩ := hP z hz.2
    exact ⟨U ∩ V, hu.inter hv, ⟨hx, hy⟩, fun y γ hγ =>
      ⟨hs y γ (fun t => (hγ t).1), ht y γ (fun t => (hγ t).2)⟩⟩
  isOpen_sUnion S hS z hz := by
    obtain ⟨O, hO, hz⟩ := mem_sUnion.mp hz
    obtain ⟨U, hu, hx, hs⟩ := hS O hO z hz
    exact ⟨U, hu, hx, fun y γ hγ => mem_sUnion.mpr ⟨O, hO, hs y γ hγ⟩⟩

theorem open_iff (O : Set (Total χ)) : IsOpen O ↔
    ∀ z ∈ O, ∃ U : Set W, IsOpen U ∧ z.point ∈ U ∧
    ∀ y (γ : Path z.point y), (∀ t, γ t ∈ U) → (⟨y, z.tag * wt χ (mk γ)⟩ : Total χ) ∈ O := Iff.rfl

theorem continuous_pr : Continuous (pr χ) := by
  constructor
  intro U hu
  rw [open_iff]
  refine fun z hz => ⟨U, hu, hz, fun y γ hγ => ?_⟩
  change y ∈ U
  simpa using hγ 1

section Chart
variable {U : Set W} (hu : IsOpen U) (hU : IsSimplyConnected U) (x : U)

/-- The change of fiber label from a fixed reference path to the chart centered at x. -/
def offset (hU : IsSimplyConnected U) (x y : U) : Deck :=
  wt χ (mk (hU.isPathConnected.joinedIn x.val x.prop y.val y.prop).somePath)

include hU in
theorem offset_trans (y z : U) (γ : Path y.val z.val) (hγ : ∀ t, γ t ∈ U) :
    offset χ hU x z = offset χ hU x y * wt χ (mk γ) := by
  have hy := hU.isPathConnected.joinedIn x.val x.prop y.val y.prop
  have hz := hU.isPathConnected.joinedIn x.val x.prop z.val z.prop
  have h : (hy.somePath.trans γ).Homotopic hz.somePath := by
    apply chartPaths hU _ _ _ hz.somePath_mem
    intro t
    rw [Path.trans_apply]
    split
    · exact hy.somePath_mem _
    · exact hγ _
  unfold offset
  rw [← wt_trans, ← mk_trans]
  exact congrArg (wt χ) (Path.Homotopic.Quotient.eq.mpr h).symm

def label (hU : IsSimplyConnected U) (x : U) (z : pr χ ⁻¹' U) : Deck :=
  z.val.tag / offset χ hU x ⟨z.val.point, z.prop⟩

include hu in
theorem labelContinuous : Continuous (label χ hU x) := by
  constructor
  intro S _
  let O : Set (Total χ) := {z | ∃ h : pr χ z ∈ U, label χ hU x ⟨z, h⟩ ∈ S}
  have ho : IsOpen O := by
    rw [open_iff]
    rintro z ⟨hz, hs⟩
    refine ⟨U, hu, hz, fun y γ hγ => ?_⟩
    have hy : y ∈ U := by simpa using hγ 1
    refine ⟨hy, ?_⟩
    change z.tag * wt χ (mk γ) / offset χ hU x ⟨y, hy⟩ ∈ S
    rw [offset_trans χ hU x ⟨z.point, hz⟩ ⟨y, hy⟩ γ hγ, mul_div_mul_right_eq_div]
    exact hs
  have he : label χ hU x ⁻¹' S = Subtype.val ⁻¹' O := by
    ext z
    exact ⟨fun h => ⟨z.prop, h⟩, fun ⟨_, h⟩ => h⟩
  rw [he]
  exact ho.preimage continuous_subtypeVal

def fromChart (hU : IsSimplyConnected U) (x : U) (w : U × Deck) : Total χ :=
  ⟨w.1.val, w.2 * offset χ hU x w.1⟩

variable [LocallyPathConnectedSpace W]

include hu in
theorem fromChartContinuous : Continuous (fromChart χ hU x) := by
  constructor
  intro O hO
  rw [isOpen_iff_mem_nhds]
  intro w hw
  obtain ⟨V, hv, hx, hs⟩ := (open_iff χ O).mp hO _ hw
  let D := pathComponentIn (U ∩ V) w.1.val
  have hop : IsOpen D := (hu.inter hv).pathComponentIn _
  have hmem : w.1.val ∈ D := mem_pathComponentIn_self ⟨w.1.prop, hx⟩
  have h₁ : (fun z : U × Deck => z.1.val) ⁻¹' D ∈ 𝓝 w :=
    (hop.preimage (continuous_subtypeVal.comp continuous_fst)).mem_nhds hmem
  have h₂ : (Prod.snd : U × Deck → Deck) ⁻¹' {w.2} ∈ 𝓝 w :=
    ((isOpen_discrete _).preimage continuous_snd).mem_nhds rfl
  filter_upwards [h₁, h₂] with z hz he
  have h : JoinedIn (U ∩ V) w.1.val z.1.val := hz
  change z.2 = w.2 at he
  change (⟨z.1.val, z.2 * offset χ hU x z.1⟩ : Total χ) ∈ O
  rw [he, offset_trans χ hU x w.1 z.1 h.somePath (fun t => (h.somePath_mem t).1),
    ← mul_assoc]
  exact hs z.1.val h.somePath (fun t => (h.somePath_mem t).2)

def chart (hu : IsOpen U) (hU : IsSimplyConnected U) (x : U) :
    (pr χ ⁻¹' U) ≃ₜ U × Deck where
  toFun z := (⟨z.val.point, z.prop⟩, label χ hU x z)
  invFun w := ⟨fromChart χ hU x w, w.1.prop⟩
  left_inv := by
    rintro ⟨⟨y, a⟩, hy⟩
    simp [fromChart, label]
  right_inv := by
    rintro ⟨y, a⟩
    simp [fromChart, label]
  continuous_toFun :=
    (((continuous_pr χ).comp continuous_subtypeVal).subtype_mk _).prodMk
      (labelContinuous χ hu hU x)
  continuous_invFun := (fromChartContinuous χ hu hU x).subtype_mk _

end Chart

/-- Open simply connected neighborhoods, as supplied by manifold charts. -/
def ChartCondition (W : Type*) [TopologicalSpace W] : Prop :=
  ∀ x : W, ∃ U : Set W, IsOpen U ∧ x ∈ U ∧ IsSimplyConnected U

theorem covering [LocallyPathConnectedSpace W] (hW : ChartCondition W) :
    IsCoveringMap (pr χ) := by
  intro x
  obtain ⟨U, hu, hx, hU⟩ := hW x
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Deck)
  exact ⟨inferInstance, U, hx, hu, hu.preimage (continuous_pr χ),
    chart χ hu hU ⟨x, hx⟩, fun _ => rfl⟩

open scoped unitInterval

def tracePath {x y : W} (a : Deck) (γ : Path x y) (t : I) : Total χ :=
  ⟨γ t, a * wt χ (mk (γ.subpath 0 t))⟩

theorem tracePath_zero {x y : W} (a : Deck) (γ : Path x y) :
    tracePath χ a γ 0 = ⟨x, a⟩ := by
  unfold tracePath
  rw [Path.subpath_self, mk_refl, wt_refl, mul_one, γ.source]

theorem wt_cast {x y z w : W} (p : Path x y) (hx : z = x) (hy : w = y) :
    wt χ (mk (p.cast hx hy)) = wt χ (mk p) := by
  subst z w
  rfl

theorem tracePath_one {x y : W} (a : Deck) (γ : Path x y) :
    tracePath χ a γ 1 = ⟨y, a * wt χ (mk γ)⟩ := by
  unfold tracePath
  rw [Path.subpath_zero_one, wt_cast, γ.target]

theorem traceContinuous {x y : W} (a : Deck) (γ : Path x y) :
    Continuous (tracePath χ a γ) := by
  constructor
  intro O hO
  rw [isOpen_iff_mem_nhds]
  intro t ht
  obtain ⟨U, hu, hx, hs⟩ := (open_iff χ O).mp hO _ ht
  have hm : t ∈ γ ⁻¹' U := hx
  filter_upwards [ordConnectedComponent_mem_nhds.mpr ((hu.preimage γ.continuous).mem_nhds hm)]
    with u hu'
  have hsub : Set.uIcc t u ⊆ γ ⁻¹' U := hu'
  have hγ (s : I) : (γ.subpath t u) s ∈ U := by
    have h := mem_range_self (f := γ.subpath t u) s
    rw [Path.range_subpath] at h
    exact image_subset_iff.mpr hsub h
  have hcat : ((γ.subpath 0 t).trans (γ.subpath t u)).Homotopic (γ.subpath 0 u) :=
    ⟨Path.Homotopy.subpathTransSubpath _ _ _ _⟩
  change (⟨γ u, a * wt χ (mk (γ.subpath 0 u))⟩ : Total χ) ∈ O
  rw [← Path.Homotopic.Quotient.eq.mpr hcat, mk_trans, wt_trans, ← mul_assoc]
  exact hs _ (γ.subpath t u) hγ

def lift {x y : W} (a : Deck) (γ : Path x y) :
    Path (⟨x, a⟩ : Total χ) ⟨y, a * wt χ (mk γ)⟩ where
  toFun := tracePath χ a γ
  continuous_toFun := traceContinuous χ a γ
  source' := tracePath_zero χ a γ
  target' := tracePath_one χ a γ

theorem pathConnected (hs : Function.Surjective χ) : PathConnectedSpace (Total χ) := by
  let o : Total χ := ⟨b, 1⟩
  have h (z : Total χ) : Joined o z := by
    obtain ⟨y, a⟩ := z
    let c := PathConnectedSpace.somePath b y
    obtain ⟨α, hα⟩ := hs (a / wt χ (mk c))
    obtain ⟨r, hr⟩ := mk_surjective α.toPath
    have he : 1 * wt χ (mk (r.trans c)) = a := by
      rw [one_mul, mk_trans, wt_trans, hr, wt_loop]
      change χ α * wt χ (mk c) = a
      rw [hα, div_mul_cancel]
    exact ⟨(lift χ 1 (r.trans c)).cast rfl (congrArg (Total.mk y) he.symm)⟩
  exact ⟨⟨o⟩, fun x y => (h x).symm.trans (h y)⟩

variable [LocallyPathConnectedSpace W]

/-- The cyclic cover built from the character restricts to L(3,1) over
each L(9,1) whose map surjects on fundamental groups. -/
theorem lensRestriction (hW : ChartCondition W) (hχ : Function.Surjective χ)
    (i : C(L9, W)) (x : L9) (hi : Function.Surjective (FundamentalGroup.map i x)) :
    ∃ e : L3 ≃ₜ Pull i (pr χ), Pull.proj i (pr χ) ∘ e = project := by
  have := pathConnected χ hχ
  exact Pull.lensRestriction i (covering χ hW) (degree χ) x hi

end LensTower.Cyclic
