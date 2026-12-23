-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import Mathlib
public import ChiralBand.Law.CutCount
public import TauCeti.Topology.Category.TopCat.GlueData.PartialHomeomorph

@[expose] public section

/-! The glued manifold.

`Mirror` : a reflection of the collar `{-1 < h < 1}` that reverses the
orientation. `build_meet` : with such a reflection the model of `CutCount`
exists. -/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Chiral.Carrier

open Module TopologicalSpace Topology

variable {M N E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E M] [ChartedSpace E N]
  {n : ℕ} {π : C(N, M)}

/-- The collar of the cut. -/
def collar (h : C(M, ℝ)) : Opens M := upper h (-1) ⊓ lower h 1

/-- A reflection of the collar that reverses the orientation. -/
structure Mirror (h : C(M, ℝ)) (o : TauCeti.HomologicalOrientation M E n) (ρ : M → M) : Prop where
  cont : ContinuousOn ρ (collar h)
  odd : ∀ x ∈ collar h, h (ρ x) = -h x
  inv : ∀ x ∈ collar h, ρ (ρ x) = x
  fix : ∀ x, h x = 0 → ρ x = x
  rev : ∀ e : IsOpenEmbedding fun x : collar h ↦ ρ x,
    o.comap e = (-o).comap (within_open (collar h))

section Pieces

variable {h : C(M, ℝ)} {s : Fin 3 → M → N} {ρ : M → M}

omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] in
theorem Flat.lift (F : Flat h π s) (hπ : IsLocalHomeomorph π) (r : Fin 3) :
    IsOpenEmbedding fun x : lower h 1 ↦ s r x := by
  have e : π ∘ (fun x : lower h 1 ↦ s r x) = within (lower h 1) := funext fun x ↦ F.sec r x x.2
  exact hπ.isOpenEmbedding_of_comp (e ▸ within_open _)
    ((F.cont r).comp_continuous continuous_subtypeVal fun x ↦ x.2)

/-- The number of the section through a point. -/
def Flat.name (F : Flat h π s) (y : N) : Fin 3 :=
  if hy : h (π y) < 1 then (F.all y hy).choose else 0

omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] in
theorem Flat.name_spec (F : Flat h π s) {y : N} (hy : h (π y) < 1) : s (F.name y) (π y) = y := by
  rw [Flat.name, dite_eq_left hy]
  exact (F.all y hy).choose_spec

omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] in
theorem Flat.name_eq (F : Flat h π s) {x : M} (hx : h x < 1) (r : Fin 3) : F.name (s r x) = r := by
  have e := F.sec r x hx
  have hy : h (π (s r x)) < 1 := e.symm ▸ hx
  have := F.name_spec hy
  rw [e] at this
  exact F.one _ _ x hx this

omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] in
theorem Flat.name_cont (F : Flat h π s) (hπ : IsLocalHomeomorph π) :
    ContinuousOn F.name {y | h (π y) < 1} := by
  intro y hy
  refine ContinuousAt.continuousWithinAt ?_
  have near : Set.range (fun x : lower h 1 ↦ s (F.name y) x) ∈ 𝓝 y :=
    (F.lift hπ _).isOpen_range.mem_nhds ⟨⟨π y, hy⟩, F.name_spec hy⟩
  refine continuousAt_const.congr (Filter.eventually_of_mem near ?_ : ∀ᶠ z in 𝓝 y, F.name y = F.name z)
  rintro _ ⟨x, rfl⟩
  exact (F.name_eq x.2 _).symm

variable {o : TauCeti.HomologicalOrientation M E n}

omit [CompactSpace M] in
theorem Mirror.maps (Q : Mirror h o ρ) {x : M} (hx : x ∈ collar h) : ρ x ∈ collar h := by
  have := Q.odd x hx
  constructor
  · change -1 < h (ρ x)
    rw [this]
    exact neg_lt_neg hx.2
  · change h (ρ x) < 1
    rw [this]
    exact neg_lt.1 hx.1

omit [CompactSpace M] in
theorem Mirror.embeds (Q : Mirror h o ρ) : IsOpenEmbedding fun x : collar h ↦ ρ x := by
  let e : collar h ≃ₜ collar h :=
    { toFun x := ⟨ρ x, Q.maps x.2⟩
      invFun x := ⟨ρ x, Q.maps x.2⟩
      left_inv x := Subtype.ext (Q.inv x x.2)
      right_inv x := Subtype.ext (Q.inv x x.2)
      continuous_toFun := (Q.cont.comp_continuous continuous_subtypeVal fun x ↦ x.2).subtype_mk _
      continuous_invFun := (Q.cont.comp_continuous continuous_subtypeVal fun x ↦ x.2).subtype_mk _ }
  exact (within_open _).comp e.isOpenEmbedding

/-- The gluing map: a point of a copy of the base goes to the point of the
cover over its mirror image, on the sheet with the same number. -/
def sew (F : Flat h π s) (hπ : IsLocalHomeomorph π) (Q : Mirror h o ρ) :
    OpenPartialHomeomorph (M × Fin 3) N where
  toFun q := s q.2 (ρ q.1)
  invFun y := (ρ (π y), F.name y)
  source := Prod.fst ⁻¹' collar h
  target := π ⁻¹' collar h
  map_source' q hq := by
    change π (s q.2 (ρ q.1)) ∈ collar h
    rw [F.sec _ _ (Q.maps hq).2]
    exact Q.maps hq
  map_target' y hy := Q.maps hy
  left_inv' q hq := by
    rw [F.sec _ _ (Q.maps hq).2, Q.inv _ hq, F.name_eq (Q.maps hq).2]
  right_inv' y hy := by
    rw [Q.inv _ hy]
    exact F.name_spec hy.2
  open_source := (collar h).isOpen.preimage continuous_fst
  open_target := (collar h).isOpen.preimage π.continuous
  continuousOn_toFun := by
    have key (r : Fin 3) : ContinuousOn (fun q : M × Fin 3 ↦ s r (ρ q.1)) (Prod.fst ⁻¹' collar h) :=
      (F.cont r).comp (Q.cont.comp continuous_fst.continuousOn fun _ hq ↦ hq)
        fun q hq ↦ (Q.maps hq).2
    intro q hq
    have near : {p : M × Fin 3 | p.2 = q.2} ∈ 𝓝 q :=
      ((isOpen_discrete {q.2}).preimage continuous_snd).mem_nhds rfl
    refine (key q.2 q hq).congr_of_eventuallyEq
      (Filter.eventually_of_mem (mem_nhdsWithin_of_mem_nhds near) fun p hp ↦ ?_) rfl
    exact congrArg (fun r ↦ s r (ρ p.1)) hp
  continuousOn_invFun := (Q.cont.comp π.continuous.continuousOn fun _ hy ↦ hy).prodMk
    ((F.name_cont hπ).mono fun _ hy ↦ hy.2)

end Pieces

section Trim

variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]

open Classical in
/-- A gluing map read between open sets that contain its source and target. -/
def trim (e : OpenPartialHomeomorph A B) {U : Opens A} {V : Opens B} (a₀ : U) (b₀ : V)
    (hs : ∀ a ∈ e.source, a ∈ U) (ht : ∀ b ∈ e.target, b ∈ V) : OpenPartialHomeomorph U V where
  toFun a := if h : e a ∈ V then ⟨e a, h⟩ else b₀
  invFun b := if h : e.symm b ∈ U then ⟨e.symm b, h⟩ else a₀
  source := Subtype.val ⁻¹' e.source
  target := Subtype.val ⁻¹' e.target
  map_source' a ha := by
    rw [dite_eq_left (ht _ (e.map_source ha))]
    exact e.map_source ha
  map_target' b hb := by
    rw [dite_eq_left (hs _ (e.map_target hb))]
    exact e.map_target hb
  left_inv' a ha := by
    have k : e.symm (e a) = a := e.left_inv ha
    rw [dite_eq_left (ht _ (e.map_source ha)), dite_eq_left (k.symm ▸ a.2)]
    exact Subtype.ext k
  right_inv' b hb := by
    have k : e (e.symm b) = b := e.right_inv hb
    rw [dite_eq_left (hs _ (e.map_target hb)), dite_eq_left (k.symm ▸ b.2)]
    exact Subtype.ext k
  open_source := e.open_source.preimage continuous_subtypeVal
  open_target := e.open_target.preimage continuous_subtypeVal
  continuousOn_toFun := by
    rw [IsInducing.subtypeVal.continuousOn_iff]
    refine (e.continuousOn.comp continuous_subtypeVal.continuousOn fun _ h ↦ h).congr fun a ha ↦ ?_
    exact congrArg Subtype.val (dite_eq_left (ht _ (e.map_source ha)))
  continuousOn_invFun := by
    rw [IsInducing.subtypeVal.continuousOn_iff]
    refine (e.symm.continuousOn.comp continuous_subtypeVal.continuousOn fun _ h ↦ h).congr
      fun b hb ↦ ?_
    exact congrArg Subtype.val (dite_eq_left (hs _ (e.map_target hb)))

theorem trim_apply (e : OpenPartialHomeomorph A B) {U : Opens A} {V : Opens B} (a₀ : U) (b₀ : V)
    (hs : ∀ a ∈ e.source, a ∈ U) (ht : ∀ b ∈ e.target, b ∈ V) {a : U} (ha : (a : A) ∈ e.source) :
    (trim e a₀ b₀ hs ht a : B) = e a :=
  congrArg Subtype.val (dite_eq_left (ht _ (e.map_source ha)))

end Trim

section Build

variable {h : C(M, ℝ)} {s : Fin 3 → M → N} {ρ : M → M}
  {o : TauCeti.HomologicalOrientation M E n}

/-- Three copies of the part `{-1 < h}` of the base. -/
def copies (h : C(M, ℝ)) : Opens (M × Fin 3) :=
  ⟨Prod.fst ⁻¹' upper h (-1), (upper h (-1)).isOpen.preimage continuous_fst⟩

/-- The gluing map between the open pieces. -/
def seam (F : Flat h π s) (hπ : IsLocalHomeomorph π) (Q : Mirror h o ρ) (q₀ : copies h)
    (y₀ : upper (h.comp π) (-1)) :
    OpenPartialHomeomorph (copies h) (upper (h.comp π) (-1)) :=
  trim (sew F hπ Q) q₀ y₀ (fun _ hq ↦ hq.1) (fun _ hy ↦ hy.1)

variable (F : Flat h π s) (hπ : IsLocalHomeomorph π) (Q : Mirror h o ρ) (q₀ : copies h)
    (y₀ : upper (h.comp π) (-1))

omit [CompactSpace M] [T2Space N] [CompactSpace N] [ChartedSpace E N] in
theorem seam_apply {q : copies h} (hq : h q.1.1 < 1) :
    (seam F hπ Q q₀ y₀ q : N) = s q.1.2 (ρ q.1.1) :=
  trim_apply (sew F hπ Q) q₀ y₀ _ _ (a := q) ⟨q.2, hq⟩

omit [CompactSpace M] [T2Space N] [CompactSpace N] [ChartedSpace E N] in
theorem seam_foot {q : copies h} (hq : h q.1.1 < 1) :
    π (seam F hπ Q q₀ y₀ q) = ρ q.1.1 := by
  rw [seam_apply F hπ Q q₀ y₀ hq]
  exact F.sec _ _ (Q.maps ⟨q.2, hq⟩).2

omit [CompactSpace M] [T2Space N] [CompactSpace N] [ChartedSpace E N] in
theorem seam_height {q : copies h} (hq : h q.1.1 < 1) :
    h (π (seam F hπ Q q₀ y₀ q)) = -h q.1.1 := by
  rw [seam_foot F hπ Q q₀ y₀ hq]
  exact Q.odd _ ⟨q.2, hq⟩

/-- The glued space. -/
abbrev Sewn : Type := (seam F hπ Q q₀ y₀).glueData.toGlueData.glued

omit [CompactSpace M] [CompactSpace N] [ChartedSpace E N] in
/-- The glued space is Hausdorff: near the edge of the collar the two heights
are far apart. -/
theorem sewn_t2 : T2Space (Sewn F hπ Q q₀ y₀) := by
  refine OpenPartialHomeomorph.t2Space_glueData ?_
  let C : Set (copies h × upper (h.comp π) (-1)) := {p | h (π p.2) = -h p.1.1.1}
  have hC : IsClosed C := isClosed_eq
    (h.continuous.comp (π.continuous.comp (continuous_subtypeVal.comp continuous_snd)))
    (h.continuous.comp (continuous_fst.comp (continuous_subtypeVal.comp continuous_fst))).neg
  have sub (p) (hp : p ∈ C) : h p.1.1.1 < 1 := by
    have a : -1 < h (π p.2) := p.2.2
    have b : h (π p.2) = -h p.1.1.1 := hp
    linarith
  have cont : ContinuousOn
      (fun p : copies h × upper (h.comp π) (-1) ↦ (seam F hπ Q q₀ y₀ p.1, p.2)) C :=
    (((seam F hπ Q q₀ y₀).continuousOn.comp continuous_fst.continuousOn
      fun p hp ↦ ⟨p.1.2, sub p hp⟩)).prodMk continuous_snd.continuousOn
  have := cont.preimage_isClosed_of_isClosed hC isClosed_diagonal
  convert this using 1
  ext ⟨q, y⟩
  rw [Set.mem_graphOn]
  constructor
  · intro ⟨hq, e⟩
    have e : seam F hπ Q q₀ y₀ q = y := e
    refine ⟨?_, e⟩
    change h (π y) = -h q.1.1
    rw [← e]
    exact seam_height F hπ Q q₀ y₀ hq.2
  · rintro ⟨hC, e⟩
    exact ⟨⟨q.2, sub _ hC⟩, e⟩

omit [T2Space N] [ChartedSpace E N] in
/-- The glued space is compact. -/
theorem sewn_compact : CompactSpace (Sewn F hπ Q q₀ y₀) := by
  let e := seam F hπ Q q₀ y₀
  let A : Set (upper (h.comp π) (-1)) := {y | 0 ≤ h (π y)}
  let B : Set (copies h) := {q | 0 ≤ h q.1.1}
  have hA : IsCompact A := by
    rw [Subtype.isCompact_iff]
    have : (Subtype.val '' A : Set N) = {y | 0 ≤ h (π y)} := by
      ext y
      exact ⟨fun ⟨_, a, b⟩ ↦ b ▸ a, fun a ↦ ⟨⟨y, show -1 < h (π y) from neg_one_lt_zero.trans_le a⟩, a, rfl⟩⟩
    rw [this]
    exact (isClosed_le continuous_const (h.comp π).continuous).isCompact
  have hB : IsCompact B := by
    rw [Subtype.isCompact_iff]
    have : (Subtype.val '' B : Set (M × Fin 3)) = {q | 0 ≤ h q.1} := by
      ext y
      exact ⟨fun ⟨_, a, b⟩ ↦ b ▸ a, fun a ↦ ⟨⟨y, show -1 < h y.1 from neg_one_lt_zero.trans_le a⟩, a, rfl⟩⟩
    rw [this]
    exact (isClosed_le continuous_const (h.continuous.comp continuous_fst)).isCompact
  refine ⟨((hA.image e.glueInl.continuous).union (hB.image e.glueInr.continuous)).of_isClosed_subset
    isClosed_univ fun k _ ↦ ?_⟩
  obtain ⟨y, rfl⟩ | ⟨q, rfl⟩ := OpenPartialHomeomorph.exists_glueInl_eq_or_exists_glueInr_eq e k
  · by_cases hy : 0 ≤ h (π y)
    · exact Or.inl ⟨y, hy, rfl⟩
    · have ty : y ∈ e.target := ⟨y.2, (lt_of_not_ge hy).trans one_pos⟩
      have sy := e.map_target ty
      refine Or.inr ⟨e.symm y, ?_, ?_⟩
      · have := seam_height F hπ Q q₀ y₀ sy.2
        change h (π (e (e.symm y))) = _ at this
        rw [e.right_inv ty] at this
        change 0 ≤ h (e.symm y).1.1
        linarith
      · rw [← OpenPartialHomeomorph.glueInl_apply_eq_glueInr sy, e.right_inv ty]
  · by_cases hq : 0 ≤ h q.1.1
    · exact Or.inr ⟨q, hq, rfl⟩
    · have sq : q ∈ e.source := ⟨q.2, (lt_of_not_ge hq).trans one_pos⟩
      refine Or.inl ⟨e q, ?_, OpenPartialHomeomorph.glueInl_apply_eq_glueInr sq⟩
      have := seam_height F hπ Q q₀ y₀ sq.2
      change 0 ≤ h (π (e q))
      rw [this]
      linarith

omit [T2Space M] [CompactSpace M] in
theorem fst_local : IsLocalHomeomorph (Prod.fst : M × Fin 3 → M) :=
  (Homeomorph.prodPUnit M).isLocalHomeomorph.comp
    (IsLocalHomeomorph.prodMap (IsOpenEmbedding.id.isLocalHomeomorph)
      (show IsLocalHomeomorph fun _ : Fin 3 ↦ PUnit.unit.{1} from
        TauCeti.isLocalHomeomorph_of_discreteTopology))

/-- One of the three copies. -/
def slot (h : C(M, ℝ)) (r : Fin 3) : C(upper h (-1), copies h) :=
  ⟨fun x ↦ ⟨(x, r), x.2⟩, (continuous_subtypeVal.prodMk continuous_const).subtype_mk _⟩

/-- The base point of a point of a copy. -/
def base (h : C(M, ℝ)) : C(copies h, M) := ⟨fun q ↦ q.1.1, continuous_fst.comp continuous_subtypeVal⟩

omit [T2Space M] [CompactSpace M] in
theorem base_local (h : C(M, ℝ)) : IsLocalHomeomorph (base h) :=
  fst_local.comp (within_open (copies h)).isLocalHomeomorph

omit [T2Space M] [CompactSpace M] in
theorem slot_open (h : C(M, ℝ)) (r : Fin 3) : IsOpenEmbedding (slot h r) :=
  (base_local h).isOpenEmbedding_of_comp (f := slot h r) (within_open _) (slot h r).continuous

include F Q q₀ y₀ in
/-- The model of `CutCount` exists, and its pieces meet as the gluing map says. -/
theorem build_meet {θ : M → Circle} (hθ : ContinuousOn θ (upper h (-1)))
    (sym : ∀ x ∈ collar h, θ (ρ x) = θ x) :
    ∃ (K : Type) (_ : TopologicalSpace K) (_ : T2Space K) (_ : CompactSpace K)
      (_ : ChartedSpace E K) (G : Model hπ o h θ K),
      ∀ y r x, G.a y = G.b r x → h x < 1 ∧ (y : N) = s r (ρ x) := by
  let e := seam F hπ Q q₀ y₀
  have t := sewn_t2 F hπ Q q₀ y₀
  have c := sewn_compact F hπ Q q₀ y₀
  have ei : IsOpenEmbedding e.glueInl := e.isOpenEmbedding_glueInl
  have ej : IsOpenEmbedding e.glueInr := e.isOpenEmbedding_glueInr
  have all := e.exists_glueInl_eq_or_exists_glueInr_eq
  let _ : ChartedSpace E (copies h) := charts (base_local h)
  let _ : ChartedSpace E (Sewn F hπ Q q₀ y₀) := made fun k ↦ by
    obtain ⟨y, rfl⟩ | ⟨q, rfl⟩ := all k
    · refine ⟨(ei.isLocalHomeomorph.localInverseAt y).trans (chartAt E y), ?_⟩
      simp
    · refine ⟨(ej.isLocalHomeomorph.localInverseAt q).trans (chartAt E q), ?_⟩
      simp
  let u := (raise hπ o).comap (within_open (upper (h.comp π) (-1)))
  let v := raise (base_local h) (-o)
  have agree (a : upper (h.comp π) (-1)) (b : copies h) (k : e.glueInl a = e.glueInr b) :
      k ▸ ei.localOrientationEquiv a n (u a) = ej.localOrientationEquiv b n (v b) := by
    obtain ⟨hb, rfl⟩ := OpenPartialHomeomorph.glueInl_eq_glueInr_iff.1 k
    have lt : h b.1.1 < 1 := hb.2
    -- The collar maps into both pieces.
    let g : collar h → copies h := fun x ↦ ⟨(x, b.1.2), x.2.1⟩
    let f : collar h → upper (h.comp π) (-1) := fun x ↦ e (g x)
    have src (x : collar h) : g x ∈ e.source := x.2
    have cg : Continuous g := (continuous_subtypeVal.prodMk continuous_const).subtype_mk _
    have hg : IsOpenEmbedding g := (base_local h).isOpenEmbedding_of_comp (f := g)
      (within_open (collar h)) cg
    have cf : Continuous f := e.continuousOn.comp_continuous cg src
    have pf : π ∘ within (upper (h.comp π) (-1)) ∘ f = fun x : collar h ↦ ρ x :=
      funext fun x ↦ seam_foot F hπ Q q₀ y₀ (q := g x) x.2.2
    have hw : IsOpenEmbedding (within (upper (h.comp π) (-1)) ∘ f) :=
      hπ.isOpenEmbedding_of_comp (pf ▸ Q.embeds) ((within _).continuous.comp cf)
    have hf : IsOpenEmbedding f :=
      (within_open _).isLocalHomeomorph.isOpenEmbedding_of_comp hw cf
    have or : u.comap hf = v.comap hg := by
      refine ((raise hπ o).comap_comap (within_open _) hf).trans ?_
      refine (raise_comap hπ o hw (pf ▸ Q.embeds)).trans ?_
      refine (o.comap_congr _ Q.embeds pf).trans ((Q.rev _).trans ?_)
      exact (raise_comap (base_local h) (-o) hg (within_open (collar h))).symm
    exact overlap ei ej u v hf hg
      (funext fun x ↦ OpenPartialHomeomorph.glueInl_apply_eq_glueInr (src x)) or
      ⟨b.1.1, b.2, lt⟩ k
  obtain ⟨w, wa, wb⟩ := joint ei ej all u v agree
  let f := e.glueDesc ((h.comp π).comp (within _)) (-(h.comp (base h)))
    fun q hq ↦ seam_height F hπ Q q₀ y₀ hq.2
  let cX : C(upper (h.comp π) (-1), Circle) := ⟨fun y ↦ θ (π y),
    hθ.comp_continuous (π.continuous.comp continuous_subtypeVal) fun y ↦ y.2⟩
  let cY : C(copies h, Circle) := ⟨fun q ↦ θ q.1.1,
    hθ.comp_continuous (base h).continuous fun q ↦ q.2⟩
  let d := e.glueDesc cX cY fun q hq ↦
    (congrArg θ (seam_foot F hπ Q q₀ y₀ hq.2)).trans (sym _ hq)
  have fa (y) : f (e.glueInl y) = h (π y) := OpenPartialHomeomorph.glueDesc_glueInl _ y
  have fb (q) : f (e.glueInr q) = -h q.1.1 := OpenPartialHomeomorph.glueDesc_glueInr _ q
  refine ⟨Sewn F hπ Q q₀ y₀, inferInstance, t, c, inferInstance,
    { a := e.glueInl
      b := fun r ↦ e.glueInr.comp (slot h r)
      ha := ei
      hb := fun r ↦ ej.comp (slot_open h r)
      one := fun r s x y k ↦ congrArg (fun q : copies h ↦ q.1.2) (ej.injective k)
      f := f
      fa := fa
      fb := fun r x ↦ fb (slot h r x)
      left := fun k hk ↦ by
        obtain ⟨y, rfl⟩ | ⟨q, rfl⟩ := all k
        · exact ⟨y, rfl⟩
        · rw [fb] at hk
          exact ⟨e q, OpenPartialHomeomorph.glueInl_apply_eq_glueInr ⟨q.2, neg_lt_neg_iff.1 hk⟩⟩
      right := fun k hk ↦ by
        obtain ⟨y, rfl⟩ | ⟨q, rfl⟩ := all k
        · rw [fa] at hk
          have ty : y ∈ e.target := ⟨y.2, hk⟩
          refine ⟨(e.symm y).1.2, ⟨(e.symm y).1.1, (e.symm y).2⟩, ?_⟩
          have := OpenPartialHomeomorph.glueInl_apply_eq_glueInr (e.map_target ty)
          rw [e.right_inv ty] at this
          exact this.symm
        · exact ⟨q.1.2, ⟨q.1.1, q.2⟩, rfl⟩
      c := d
      ca := fun y ↦ OpenPartialHomeomorph.glueDesc_glueInl _ y
      cb := fun r x ↦ OpenPartialHomeomorph.glueDesc_glueInr _ (slot h r x)
      u := w
      ua := wa
      ub := fun r ↦ by
        refine (w.comap_comap ej (slot_open h r)).symm.trans ?_
        rw [wb]
        exact raise_comap (base_local h) (-o) (slot_open h r) (within_open _) },
    fun y r x k ↦ ?_⟩
  obtain ⟨hb, e₁⟩ := OpenPartialHomeomorph.glueInl_eq_glueInr_iff.1 k
  exact ⟨hb.2, (congrArg Subtype.val e₁).symm.trans
    (seam_apply F hπ Q q₀ y₀ (q := slot h r x) hb.2)⟩

end Build

end Chiral.Carrier
