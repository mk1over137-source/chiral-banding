-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Law.Begin

@[expose] public section

/-! The section over a trace: constant along the collar, without zeros on the handle. -/

noncomputable section

namespace Chiral.Begin

open Topology LensTower FreePlug Chiral.Carrier Chiral.Generic Chiral.Hep Chiral.Lifts GlueCover
open CapHomology CapHomology.RealHandle
open scoped ComplexConjugate unitInterval

/-- Points of the cover with one image are turns of each other. -/
theorem lens_eq {x y : L3} (h : lens x = lens y) : ∃ g : G, x = spin g y := by
  obtain ⟨a, rfl⟩ := covering3.toIsQuotientMap.surjective x
  obtain ⟨b, rfl⟩ := covering3.toIsQuotientMap.surjective y
  obtain ⟨g, k⟩ := Quotient.exact h
  exact ⟨g, congrArg q3 k.symm⟩

theorem lens_onto : Function.Surjective lens := by
  intro y
  obtain ⟨a, rfl⟩ := covering9.toIsQuotientMap.surjective y
  exact ⟨q3 a, rfl⟩

variable {W T : Type} [TopologicalSpace W] [TopologicalSpace T]
  {A : Adjunction W L9 1} {p : C(T, W)} {e : C(L3, T)} {τ : C(T, T)} {g : G}

/-- The section over the trace, with everything that is used later. -/
structure Over (A : Adjunction W L9 1) (p : C(T, W)) (e : C(L3, T)) (τ : C(T, T)) (ω : ℂ)
    (K : C(L3 × I, T)) (Z : C(T, ℂ)) (t : C(L3, ℂ)) (f : C(L3, ℂ)) : Prop where
  init : ∀ x, K (x, 0) = e x
  foot : ∀ x s, p (K (x, s)) = A.collar (lens x, s)
  inj : Function.Injective K
  turn : ∀ x, Z (τ x) = ω * Z x
  collar : ∀ x s, Z (K (x, s)) = f x
  zero : ∀ y, Z y = 0 → ∃ x s, f x = 0 ∧ y = K (x, s)
  weight : ∀ (h : G) x, t (spin h x) = ((h.val : ℂˣ) : ℂ) ^ 3 * t x
  slit : ∀ x, f x = 0 → t x ^ 3 ∈ Complex.slitPlane
  off : ∀ x, f x = 0 → ∀ z, A.attach z ≠ lens x

theorem section_over [T2Space T] {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (hg : ((g.val : ℂˣ) : ℂ) ^ 3 = ω)
    (D : Data A p lens e τ (spin g)) (onto : Function.Surjective p) :
    ∃ (b z w f k : Pl → ℂ) (ε : ℝ) (N : Neck ω b ε z w f k) (K : C(L3 × I, T)) (Z : C(T, ℂ)) (t : C(L3, ℂ)),
      Over A p e τ ω K Z t (down N.weight_f fun p hp ↦ (N.smooth_f p hp).continuousAt.continuousWithinAt) := by
  have hgp : IsPrimitiveRoot (((g.val : ℂˣ) : ℂ) ^ 3) 3 := hg ▸ hω
  obtain ⟨K, K0, Kp, Kρ, Ki⟩ := D.collar
  let s0 : S1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨t0, ht0⟩ := onto (A.handle (((0, (0, 0)), s0), 0))
  obtain ⟨h, hp, h0⟩ := D.handle s0 t0 ht0
  obtain ⟨a, qa, Ka⟩ := D.attach K0 Kp hp
  have ia : Function.Injective fun z ↦ lens (a z) := fun x y k ↦
    A.solidTori.injective ((qa x).symm.trans (k.trans (qa y)))
  obtain ⟨c, F, c1, Fw, Fo, Fa⟩ := calm hgp ia
  let F1 : C(L3, ℂ) := ⟨fun x ↦ (F x).1, by fun_prop⟩
  let F2 : C(L3, ℂ) := ⟨fun x ↦ (F x).2, by fun_prop⟩
  let C1 : Set L3 := {x | F2 x ^ 3 ∈ Complex.slitPlane}ᶜ ∪ {x | lens x ∈ Set.range A.attach}
  have cC : IsCompact C1 := by
    refine IsClosed.isCompact (IsClosed.union ?_ ?_)
    · exact (Complex.isOpen_slitPlane.preimage (F2.continuous.pow 3)).isClosed_compl
    · exact (isCompact_range A.attach.continuous).isClosed.preimage lens.continuous
  have nz : ∀ x ∈ C1, F1 x ≠ 0 := by
    rintro x (hx | ⟨z, hz⟩) k
    · rcases Fo x with o | o
      · exact o k
      · exact hx o
    · obtain ⟨b, rfl⟩ := lens_eq (hz.symm.trans (qa z).symm)
      have : F1 (spin b (a z)) = ((b.val : ℂˣ) : ℂ) ^ 3 * c.1 := by
        change (F (spin b (a z))).1 = _
        rw [Fw, Fa]; rfl
      rw [this] at k
      exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) c1 k
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ > 0, ∀ x ∈ C1, δ ≤ ‖F1 x‖ := by
    rcases C1.eq_empty_or_nonempty with k | k
    · exact ⟨1, one_pos, by simp [k]⟩
    · obtain ⟨x, hx, mx⟩ := cC.exists_isMinOn k (f := fun x ↦ ‖F1 x‖) (by fun_prop)
      exact ⟨‖F1 x‖, norm_pos_iff.2 (nz x hx), mx⟩
  obtain ⟨b, z, w, f, k, N, near⟩ := fine hω F1 (fun h x ↦ congrArg Prod.fst (Fw h x))
    (lt_min δ0 (norm_pos_iff.2 c1))
  have near' (x : L3) : ‖down N.weight_f (fun p hp ↦
      (N.smooth_f p hp).continuousAt.continuousWithinAt) x - F1 x‖ < min δ ‖c.1‖ := by
    obtain ⟨x, rfl⟩ := covering3.toIsQuotientMap.surjective x
    exact near x
  obtain ⟨Z, Zt, ZK, Z0⟩ := D.fill hω.pow_eq_one lens_onto Kp Kρ Ki hp h0 Ka
    (u := down N.weight_f fun p hp ↦ (N.smooth_f p hp).continuousAt.continuousWithinAt) (c := c.1)
    (fun x ↦ (down_spin _ _ g x).trans (by rw [hg])) (fun z ↦ by
      have := (near' (a z)).trans_le (min_le_right _ _)
      rwa [show F1 (a z) = c.1 from congrArg Prod.fst (Fa z)] at this)
  have out {x : L3} (hx : down N.weight_f (fun p hp ↦
      (N.smooth_f p hp).continuousAt.continuousWithinAt) x = 0) : x ∉ C1 := fun hc ↦ by
    have := (near' x).trans_le (min_le_left _ _)
    rw [hx, zero_sub, norm_neg] at this
    exact this.not_ge (hδ x hc)
  refine ⟨b, z, w, f, k, _, N, K, Z, F2, K0, Kp, Ki, Zt, ZK, Z0, fun h x ↦ congrArg Prod.snd (Fw h x),
    fun x hx ↦ ?_, fun x hx z hz ↦ ?_⟩
  · by_contra k
    exact out hx (.inl k)
  · exact out hx (.inr ⟨z, hz⟩)

end Chiral.Begin
