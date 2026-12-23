-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Law.Low

@[expose] public section

/-! Local injectivity of the charts, and what invariance of domain gives. -/

noncomputable section

namespace Chiral.Generic

open Topology LensTower FreePlug DoubleCyl CapForm GlueCover Chiral.Cap Chiral.Carrier
open scoped unitInterval ComplexConjugate

/-- Four-dimensional space. -/
abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- Invariance of domain in dimension four. -/
def Domains : Prop := ∀ (f : E4 → E4) (U : Set E4), IsOpen U → ContinuousOn f U → Set.InjOn f U →
  IsOpen (f '' U)

section Charted

variable {V X M : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [TopologicalSpace M] [ChartedSpace V X] [ChartedSpace E4 M]

theorem Domains.image (H : Domains) (hV : Module.finrank ℝ V = 4) {f : X → M} {U : Set X}
    (hU : IsOpen U) (c : ContinuousOn f U) (i : Set.InjOn f U) : IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  let e : V ≃L[ℝ] E4 := ContinuousLinearEquiv.ofFinrankEq (by rw [hV]; simp)
  let φ := chartAt V x
  let ψ := chartAt E4 (f x)
  let O : Set X := U ∩ f ⁻¹' ψ.source ∩ φ.source
  have hO : IsOpen O := (c.isOpen_inter_preimage hU ψ.open_source).inter φ.open_source
  have xO : x ∈ O := ⟨⟨hx, mem_chart_source E4 (f x)⟩, mem_chart_source V x⟩
  let S : Set E4 := e '' (φ '' O)
  have hS : IsOpen S := e.toHomeomorph.isOpenMap _ (φ.isOpen_image_of_subset_source hO fun _ h ↦ h.2)
  let g : E4 → E4 := fun y ↦ ψ (f (φ.symm (e.symm y)))
  have back {y} (hy : y ∈ O) : φ.symm (e.symm (e (φ y))) = y := by
    rw [e.symm_apply_apply, φ.left_inv hy.2]
  have cg : ContinuousOn g S := by
    have c1 : ContinuousOn (fun y ↦ φ.symm (e.symm y)) S := by
      refine φ.continuousOn_symm.comp e.symm.continuous.continuousOn ?_
      rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rw [e.symm_apply_apply]
      exact φ.map_source hy.2
    have c2 : ContinuousOn (fun y ↦ f (φ.symm (e.symm y))) S := by
      refine c.comp c1 ?_
      rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      beta_reduce
      rw [back hy]
      exact hy.1.1
    refine ψ.continuousOn.comp c2 ?_
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    beta_reduce
    rw [back hy]
    exact hy.1.2
  have ig : Set.InjOn g S := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩ _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ h
    simp only [g, back hy, back hz] at h
    rw [i hy.1.1 hz.1.1 (ψ.injOn hy.1.2 hz.1.2 h)]
  have im : g '' S = ψ '' (f '' O) := by
    ext y
    constructor
    · rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨z, hz, rfl⟩, by simp only [g, back hz]⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, by simp only [g, back hz]⟩
  have op := H g S hS cg ig
  rw [im] at op
  have sub : f '' O ⊆ ψ.source := by rintro _ ⟨z, hz, rfl⟩; exact hz.1.2
  have op' : IsOpen (f '' O) := by
    have h := ψ.symm.isOpen_image_of_subset_source op (by
      rintro _ ⟨y, hy, rfl⟩
      exact ψ.map_source (sub hy))
    have k : ψ.symm '' (ψ '' (f '' O)) = f '' O := by
      rw [Set.image_image]
      refine (Set.image_congr fun y hy ↦ ψ.left_inv (sub hy)).trans (Set.image_id' _)
    rwa [k] at h
  exact Filter.mem_of_superset (op'.mem_nhds ⟨x, xO, rfl⟩) (Set.image_mono fun _ h ↦ h.1.1)

theorem Domains.embedding (H : Domains) (hV : Module.finrank ℝ V = 4) {f : X → M}
    (c : Continuous f) (i : Function.Injective f) : IsOpenEmbedding f :=
  .of_continuous_injective_isOpenMap c i fun _ hU ↦ H.image hV hU c.continuousOn i.injOn

/-- A map that is injective near a point is a chart there. -/
theorem Domains.germ (H : Domains) (hV : Module.finrank ℝ V = 4) {f : V → M} {U : Set V} {u : V}
    (hU : IsOpen U) (hu : u ∈ U) (c : ContinuousOn f U) (i : Set.InjOn f U) :
    ∃ e : OpenPartialHomeomorph V M, u ∈ e.source ∧ e.source ⊆ U ∧ ∀ x ∈ e.source, e x = f x := by
  classical
  have : Nonempty V := ⟨0⟩
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict (i.toPartialEquiv f U) c (by
    rw [Set.InjOn.toPartialEquiv]
    intro O hO
    obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO
    have : (U.domRestrict f) '' (Subtype.val ⁻¹' O') = f '' (U ∩ O') := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.1, ⟨x.2, hx⟩, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx.1⟩, hx.2, rfl⟩
    exact this ▸ H.image hV (hU.inter hO') (c.mono Set.inter_subset_left) (i.mono Set.inter_subset_left)) hU
  exact ⟨e, hu, fun _ h ↦ h, fun _ _ ↦ rfl⟩

end Charted

theorem nine_finite : {a : ℂ | a ^ 9 = 1 ∧ a ≠ 1}.Finite := by
  refine (Polynomial.nthRootsFinset 9 (1 : ℂ)).finite_toSet.subset fun a h ↦ ?_
  exact (Polynomial.mem_nthRootsFinset (by decide) 1).2 h.1

theorem rot_ne {a : ℂ} (h : a ≠ 1) {p : Pl} (hp : p ≠ 0) : rot a p ≠ p := by
  intro e
  apply hp
  have e1 : (a - 1) * p.1 = 0 := by
    have : a * p.1 = p.1 := congrArg Prod.fst e
    linear_combination this
  have e2 : (a - 1) * p.2 = 0 := by
    have : a * p.2 = p.2 := congrArg Prod.snd e
    linear_combination this
  exact Prod.ext ((mul_eq_zero.1 e1).resolve_left (sub_ne_zero.2 h))
    ((mul_eq_zero.1 e2).resolve_left (sub_ne_zero.2 h))

variable {W : Type} [TopologicalSpace W] (b : C(Fin 2 × L9, W))

theorem low9_inj (i : Fin 2) {p : Pl} (hp : p ∈ Dom) :
    ∃ U, IsOpen U ∧ p ∈ U ∧ U ⊆ Dom ∧ Set.InjOn (low9 b i) U := by
  have a : ∀ᶠ x : Pl × Pl in 𝓝 (p, p), ∀ a ∈ {a : ℂ | a ^ 9 = 1 ∧ a ≠ 1}, rot a x.1 ≠ x.2 := by
    rw [Filter.eventually_all_finite nine_finite]
    intro a ha
    have c : Continuous fun x : Pl × Pl ↦ rot a x.1 :=
      (rot_smooth a).continuous.comp continuous_fst
    exact (isOpen_ne_fun c continuous_snd).mem_nhds (rot_ne ha.2 hp.1)
  have s : ∀ᶠ x : Pl in 𝓝 p, clock x < 1 ∨ (disc x ≠ 0 ∧ sheet x = sheet p) := by
    rcases hp.2.1 with l | l
    · filter_upwards [(isOpen_lt clock_cont continuous_const).mem_nhds
        (show clock p < 1 by linarith)] with x hx using Or.inl hx
    · filter_upwards [sheet_near l, (Complex.isOpen_slitPlane.preimage disc_cont).mem_nhds l] with x hx hd
      exact Or.inr ⟨Complex.slitPlane_ne_zero hd, hx⟩
  rw [nhds_prod_eq] at a
  obtain ⟨S, hS, a⟩ := Filter.eventually_prod_self_iff'.1 a
  obtain ⟨U, hU, oU, pU⟩ := mem_nhds_iff.1 (Filter.inter_mem (Filter.inter_mem hS s) (Dom.open.mem_nhds hp))
  refine ⟨U, oU, pU, fun x hx ↦ (hU hx).2, fun x hx y hy e ↦ ?_⟩
  obtain ⟨⟨xS, xs⟩, xD⟩ := hU hx
  obtain ⟨⟨yS, ys⟩, yD⟩ := hU hy
  obtain ⟨-, c, hc, f⟩ := low9_fib b xD yD e
  rcases f with f | ⟨f1, f2, f3, -⟩
  · by_cases c1 : c = 1
    · rw [f, c1, rot_one]
    · exact absurd f.symm (a x xS y yS c ⟨hc, c1⟩)
  · have n := nine_norm hc
    rw [clock_rot n] at f1
    rcases xs with xs | xs
    · exact absurd f1 (not_le.2 xs)
    · rcases ys with ys | ys
      · exact absurd f2 (not_le.2 ys)
      · rw [sheet_rot n xs.1, xs.2, ys.2] at f3
        exact absurd rfl f3

/-- The charts form a soft atlas. -/
theorem Caps.soft (H : Domains) [ChartedSpace E4 (D b (two lowRim))] : Soft (Caps b) where
  emb := by
    rintro _ u ⟨i, rfl, hu⟩
    obtain ⟨U, oU, uU, sU, inj⟩ := low9_inj b i hu
    obtain ⟨e, e1, e2, e3⟩ := H.germ (by simp) oU uU ((low9_cont b i).mono sU) inj
    exact ⟨e, e1, fun x hx ↦ ⟨e3 x hx, i, rfl, sU (e2 hx)⟩⟩
  join := Caps.join b

end Chiral.Generic
