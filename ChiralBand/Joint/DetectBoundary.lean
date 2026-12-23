-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.DetectGlue
public import ChiralBand.Joint.MatchBoundary

@[expose] public section

/-!
# Boundary detection from tubular neighborhoods

Let U be the regular complement in a simply connected space, V an open
neighborhood of the deleted set. The overlap need not be connected.
If its inclusion in U can be moved into the regular boundary, then the
boundary tests of MatchBoundary detect every character modulo two.
-/
noncomputable section
namespace DetectBoundary
open Set DetectCover MatchBoundary PiHandle Path.Homotopic.Quotient
open scoped unitInterval

variable {Y Z T : Type} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace T]

/-- Every based loop of the regular boundary yields a test. Its lift may
end on a different sheet. -/
theorem loop_test (m : C(Z,Y)) (o : Z) (hm : IsCoveringMap (rangeFactorization m))
    (p : Path (rangeFactorization m o) (rangeFactorization m o)) :
    FundamentalGroup.fromPath (mk (p.map (incl (range m)).continuous)) ∈ tests m o := by
  let l := hm.liftPath p.toContinuousMap o p.source
  let a : Path o (l 1) := ⟨l, hm.liftPath_zero _ _ _, rfl⟩
  have he (t : I) : m (a t) = (p t).val :=
    congrArg Subtype.val (congrFun (hm.liftPath_lifts p.toContinuousMap o p.source) t)
  have h : m (l 1) = m o := (he 1).trans (congrArg Subtype.val p.target)
  refine ⟨l 1, h, a, ?_⟩
  change mk (a.map m.continuous) =
    mk ((p.map (incl (range m)).continuous).cast rfl h)
  exact congrArg mk (Path.ext (funext he))

/-- A character vanishing on all tests has a single-valued transport
coordinate along the entire regular boundary. -/
theorem coordinate [PathConnectedSpace Y] [PathConnectedSpace Z]
    (m : C(Z,Y)) (o : Z) (hm : IsCoveringMap (rangeFactorization m))
    (χ : FundamentalGroup Y (m o) →* Deck)
    (hχ : ∀ γ ∈ tests m o, χ γ = 1) :
    ∃ d : ↥(range m) → Deck, ∀ {x y : ↥(range m)} (p : Path x y),
      d y = d x * wt χ (mk (p.map (incl (range m)).continuous)) := by
  let := isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_range m.continuous)
  let r (x : ↥(range m)) := PathConnectedSpace.somePath (rangeFactorization m o) x
  let i := incl (range m)
  let d (x : ↥(range m)) := wt χ (mk ((r x).map i.continuous))
  refine ⟨d, ?_⟩
  intro x y p
  have h := hχ _ (loop_test m o hm (((r x).trans p).trans (r y).symm))
  have he : wt χ (mk ((((r x).trans p).trans (r y).symm).map i.continuous)) = 1 := by
    erw [wt_loop]
    exact h
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm, mk_trans, mk_trans,
    mk_symm, wt_trans, wt_trans] at he
  apply mul_right_cancel (b := wt χ (symm (mk ((r y).map i.continuous))))
  change wt χ (mk ((r y).map i.continuous)) * _ =
    wt χ (mk ((r x).map i.continuous)) * wt χ (mk (p.map i.continuous)) * _
  rw [he, ← wt_trans, trans_symm, wt_refl]

/-- Transport coordinates pull back across a homotopy. -/
theorem move [PathConnectedSpace Y] {b : Y} (χ : FundamentalGroup Y b →* Deck)
    {f g : C(T,Y)} (H : f.Homotopy g) (d : T → Deck)
    (hd : ∀ {x y : T} (p : Path x y), d y = d x * wt χ (mk (p.map f.continuous))) :
    ∃ e : T → Deck, ∀ {x y : T} (p : Path x y), e y = e x * wt χ (mk (p.map g.continuous)) := by
  refine ⟨fun t => d t * wt χ (mk (H.evalAt t)), ?_⟩
  intro x y p
  have h := congrArg (wt χ) (Path.Homotopic.Quotient.eq.mpr
    (Path.Homotopic.map_trans_evalAt H p))
  rw [mk_trans, mk_trans, wt_trans, wt_trans] at h
  dsimp only
  rw [hd p, mul_assoc, h, mul_assoc]

variable {W : Type} [TopologicalSpace W] {U V : Set W} [PathConnectedSpace ↥U]

/-- The part of U lying inside the union of the tubes. -/
abbrev punctured (U V : Set W) := (Subtype.val : U → W) ⁻¹' V

theorem overlap_coordinates [PathConnectedSpace Z]
    (m : C(Z,↥U)) (o : Z) (hm : IsCoveringMap (rangeFactorization m))
    (r : C(↥(punctured U V), ↥(range m)))
    (H : ((incl (range m)).comp r).Homotopic (incl (punctured U V)))
    (χ : FundamentalGroup ↥U (m o) →* Deck)
    (hχ : ∀ γ ∈ tests m o, χ γ = 1) : Nonempty (Coordinates χ V) := by
  classical
  obtain ⟨d,hd⟩ := coordinate m o hm χ hχ
  obtain ⟨e,he⟩ := move χ H.some (d ∘ r) (fun p => hd (p.map r.continuous))
  let off (x : U) := if hx : x ∈ punctured U V then e ⟨x,hx⟩ else 1
  refine ⟨off, ?_⟩
  intro x y p hp
  have hx : x ∈ punctured U V := by simpa [punctured] using hp 0
  have hy : y ∈ punctured U V := by simpa [punctured] using hp 1
  let q : Path (⟨x,hx⟩ : ↥(punctured U V)) ⟨y,hy⟩ :=
    { toFun := fun t => ⟨p t,hp t⟩
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }
  simp only [off, dite_eq_left hx, dite_eq_left hy]
  exact he q

theorem detect_local [SimplyConnectedSpace W] [PathConnectedSpace Z]
    [LocallyPathConnectedSpace ↥U] (hu : IsOpen U) (hv : IsOpen V)
    (cover : ∀ w, w ∈ U ∨ w ∈ V) (charts : LocalCharts ↥U)
    (m : C(Z,↥U)) (o : Z) (hm : IsCoveringMap (rangeFactorization m))
    (r : C(↥(punctured U V), ↥(range m)))
    (H : ((incl (range m)).comp r).Homotopic (incl (punctured U V))) :
    Detects m o := by
  intro χ hχ γ
  obtain ⟨c⟩ := overlap_coordinates m o hm r H χ hχ
  have hker := c.ker (c.isCovering hu hv cover (covering χ charts))
  exact hker (show γ ∈ (FundamentalGroup.map (incl U) (m o)).ker from
    (Subsingleton.elim _ _ : FundamentalGroup.map (incl U) (m o) γ = 1))

end DetectBoundary
