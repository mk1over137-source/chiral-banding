module

public import ChiralBand.Joint.LensTowerPi

@[expose] public section

-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045

/-! Fundamental groups of a two-chart handle attachment. -/

noncomputable section
namespace PiHandle
open Set Path.Homotopic.Quotient
open scoped unitInterval ContinuousMap

variable {W X : Type*} [TopologicalSpace W] [TopologicalSpace X]

abbrev incl (U : Set W) : C(↥U, W) := ⟨Subtype.val, continuous_subtypeVal⟩

/-- A property of path classes closed under composition and containing
the identities can be checked on paths contained in one open set. -/
theorem subdivide {ι : Type*} (U : ι → Set W)
    (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i)
    (P : ∀ {x y : W}, Path.Homotopic.Quotient x y → Prop)
    (hid : ∀ x, P (refl x))
    (hcomp : ∀ {x y z : W} (p : Path.Homotopic.Quotient x y)
      (q : Path.Homotopic.Quotient y z), P p → P q → P (trans p q))
    (hs : ∀ {x y : W} (p : Path x y) (i : ι), (∀ t, p t ∈ U i) → P (mk p))
    {x y : W} (p : Path x y) : P (mk p) := by
  obtain ⟨t, ht0, htm, ⟨N, htN⟩, hstep⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (c := fun i => p ⁻¹' U i)
      (fun i => (ho i).preimage p.continuous)
      (fun a _ => mem_iUnion.mpr (hc (p a)))
  have all (n : ℕ) : P (mk (p.subpath 0 (t n))) := by
    induction n with
    | zero => rw [ht0, Path.subpath_self, mk_refl]; exact hid _
    | succ n ih =>
      obtain ⟨i, hi⟩ := hstep n
      have he : ∀ u, (p.subpath (t n) (t (n+1))) u ∈ U i := by
        intro u
        have hu := mem_range_self (f := p.subpath (t n) (t (n+1))) u
        rw [p.range_subpath_of_le _ _ (htm (Nat.le_succ n))] at hu
        exact image_subset_iff.mpr hi hu
      have htrans : ((p.subpath 0 (t n)).trans (p.subpath (t n) (t (n+1)))).Homotopic
          (p.subpath 0 (t (n+1))) := ⟨Path.Homotopy.subpathTransSubpath _ _ _ _⟩
      rw [← eq.mpr htrans, mk_trans]
      exact hcomp _ _ ih (hs _ i he)
  have hz := all N
  rw [htN N le_rfl, Path.subpath_zero_one] at hz
  have uncast {a b : W} (ha : a = x) (hb : b = y) (h : P (mk (p.cast ha hb))) :
      P (mk p) := by subst a b; exact h
  exact uncast _ _ hz

private def Connector (U V : Set W) {a x : W} (r : Path a x) : Prop :=
  (x ∈ U → ∀ t, r t ∈ U) ∧ (x ∈ V → ∀ t, r t ∈ V)

/-- Inclusion surjects on the fundamental group at every basepoint of U.
No connectedness hypothesis on U is required. -/
theorem incl_surjective (U V : Set W) (hu : IsOpen U) (hv : IsOpen V)
    (hcov : ∀ x, x ∈ U ∨ x ∈ V) (hV : IsSimplyConnected V)
    (hUV : IsPathConnected (U ∩ V)) (b : U) :
    Function.Surjective (FundamentalGroup.map (incl U) b) := by
  have refs (x : W) : ∃ a ∈ U, ∃ r : Path a x, Connector U V r := by
    by_cases hx : x ∈ U
    · exact ⟨x, hx, Path.refl x, fun h _ => h, fun h _ => h⟩
    · obtain ⟨a, ha⟩ := hUV.nonempty
      have h := hV.isPathConnected.joinedIn a ha.2 x ((hcov x).resolve_left hx)
      exact ⟨a, ha.1, h.somePath, fun h => (hx h).elim, fun _ => h.somePath_mem⟩
  let P : ∀ {x y : W}, Path.Homotopic.Quotient x y → Prop :=
    fun {x y} p => ∀ {a d : W}, a ∈ U → d ∈ U → ∀ (r : Path a x) (s : Path d y),
      Connector U V r → Connector U V s →
      ∃ q : Path a d, (∀ t, q t ∈ U) ∧ mk q = (trans (mk r) p).trans (symm (mk s))
  let A : Bool → Set W := fun i => if i then U else V
  have ho (i) : IsOpen (A i) := by cases i; exact hv; exact hu
  have hc (x) : ∃ i, x ∈ A i := (hcov x).elim (fun h => ⟨true, h⟩) (fun h => ⟨false, h⟩)
  have step {x y : W} (p : Path x y) (i : Bool) (hp : ∀ t, p t ∈ A i) : P (mk p) := by
    intro a d ha hd r s hr hs
    have hx : x ∈ A i := by simpa using hp 0
    have hy : y ∈ A i := by simpa using hp 1
    have hr' : ∀ t, r t ∈ A i := by cases i; exact hr.2 hx; exact hr.1 hx
    have hs' : ∀ t, s t ∈ A i := by cases i; exact hs.2 hy; exact hs.1 hy
    have ht : ∀ t, ((r.trans p).trans s.symm) t ∈ A i := by
      intro t
      rw [Path.trans_apply]
      split
      · rw [Path.trans_apply]; split
        · apply hr'
        · apply hp
      · exact hs' _
    rw [← mk_trans, ← mk_symm, ← mk_trans]
    cases i
    · have ha' : a ∈ V := by simpa [A] using hr' 0
      have hd' : d ∈ V := by simpa [A] using hs' 0
      have j := hUV.joinedIn a ⟨ha, ha'⟩ d ⟨hd, hd'⟩
      exact ⟨j.somePath, fun t => (j.somePath_mem t).1, eq.mpr
        (LensTower.chartPaths hV _ _ (fun t => (j.somePath_mem t).2) ht)⟩
    · exact ⟨_, ht, rfl⟩
  have comp {x y z : W} (p : Path.Homotopic.Quotient x y)
      (q : Path.Homotopic.Quotient y z) (hp : P p) (hq : P q) : P (trans p q) := by
    intro a d ha hd r s hr hs
    obtain ⟨c, hcu, u, hu'⟩ := refs y
    obtain ⟨v, hv', ev⟩ := hp ha hcu r u hr hu'
    obtain ⟨w, hw', ew⟩ := hq hcu hd u s hu' hs
    refine ⟨v.trans w, ?_, ?_⟩
    · intro t
      rw [Path.trans_apply]
      split
      · apply hv'
      · apply hw'
    · rw [mk_trans, ev, ew, ← trans_assoc, ← trans_assoc, ← trans_assoc,
          trans_assoc _ (symm (mk u)) (mk u), symm_trans, trans_refl]
  have hid (x : W) : P (refl x) := by
    obtain ⟨i, hi⟩ := hc x
    exact step (Path.refl x) i (fun _ => hi)
  intro γ
  obtain ⟨p, hp⟩ := mk_surjective (FundamentalGroup.toPath γ)
  have h : P (mk p) := subdivide A ho hc P hid comp step p
  have hr : Connector U V (Path.refl b.val) := ⟨fun e _ => e, fun e _ => e⟩
  obtain ⟨q, hq, eq'⟩ := h b.prop b.prop _ _ hr hr
  let q' : Path b b :=
    { toFun := fun t => ⟨q t, hq t⟩
      source' := Subtype.ext q.source
      target' := Subtype.ext q.target }
  refine ⟨FundamentalGroup.fromPath (mk q'), ?_⟩
  apply congrArg FundamentalGroup.fromPath (a₂ := FundamentalGroup.toPath γ)
  change mk q = FundamentalGroup.toPath γ
  rw [eq', mk_refl, refl_trans]
  exact (trans_refl _).trans hp

theorem equiv_bijective (e : X ≃ₕ W) (x : X) :
    Function.Bijective (FundamentalGroup.map e.toFun x) := by
  let F := FundamentalGroupoidFunctor.equivOfHomotopyEquiv e
  have h := F.fullyFaithfulFunctor.map_bijective (FundamentalGroupoid.mk x) (FundamentalGroupoid.mk x)
  refine ⟨fun a b hab => ?_, fun b => ?_⟩
  · exact CategoryTheory.End.ext (h.1 (congrArg CategoryTheory.End.asHom hab))
  · obtain ⟨a, ha⟩ := h.2 b.asHom
    exact ⟨.of a, CategoryTheory.End.ext ha⟩

theorem end_surjective (U V : Set W) (hu : IsOpen U) (hv : IsOpen V)
    (hcov : ∀ x, x ∈ U ∨ x ∈ V) (hV : IsSimplyConnected V)
    (hUV : IsPathConnected (U ∩ V)) (e : X ≃ₕ ↥U) (x : X) :
    Function.Surjective (FundamentalGroup.map ((incl U).comp e.toFun) x) := by
  intro γ
  obtain ⟨δ, hδ⟩ := incl_surjective U V hu hv hcov hV hUV (e x) γ
  obtain ⟨ε, hε⟩ := (equiv_bijective e x).2 δ
  refine ⟨ε, Eq.trans ?_ ((congrArg (FundamentalGroup.map (incl U) (e x)) hε).trans hδ)⟩
  exact congrArg FundamentalGroup.fromPath Path.Homotopic.Quotient.map_comp

end PiHandle
