-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Law.Compare
public import ChiralBand.Law.Top
public import ChiralBand.Joint.JointIndex

@[expose] public section

/-! The signature law for the intersection forms gives the signature law for the
number `signature u` of a rational four-class `u`, defined in
`Joint/LinkSignature.lean`. -/

noncomputable section

open CategoryTheory MonoidalCategory Module Topology QuadraticForm

namespace Chiral.Carrier

open Chiral.Relative Chiral.Links Chiral.Joint

/-- The index of a four-class is the signature of its cup pairing. -/
theorem index_eq (B : Type) [TopologicalSpace B] (u : H4 B) :
    signature u =
      Level.total ((TopCat.of B).singularCupPairing ℚ (p := 2) (q := 2) (n := 4) rfl u) := by
  let e := (TopCat.of B).singularCohomologyDualEquiv (k := ℚ) 2
  have h : QuadraticMap.Equivalent (LinearMap.BilinMap.toQuadraticMap
      ((TopCat.of B).singularCupPairing ℚ (p := 2) (q := 2) (n := 4) rfl u)) (formOf u) := by
    refine ⟨⟨e, fun α ↦ ?_⟩⟩
    have k : e α = ((TopCat.of B).singularKronecker ℚ 2 α).hom :=
      (TopCat.of B).singularCohomologyDualEquiv_apply (k := ℚ) 2 α
    exact (congrArg (formOf u) k).trans (form_eq B u α)
  rw [signature, Level.total, h.sigPos_eq, h.sigNeg_eq]

variable {X Y E : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E X]
  [ChartedSpace E Y] [FiniteDimensional ℚ (H2 X)] [FiniteDimensional ℚ (H2 Y)]

/-- From the law for intersection forms to the law for indices. -/
theorem index_law (hn : finrank ℝ E = 4) (π : C(Y, X)) (hπ : IsLocalHomeomorph π)
    (x : X) (s : Fin 3 → Y) (hs : Function.Injective s) (h : π ⁻¹' {x} = Set.range s)
    (law : ∀ o : TauCeti.HomologicalOrientation X E 4,
      Level.total (inter (raise hπ o) hn (show 2 + 2 = 4 from rfl)) =
        3 * Level.total (inter o hn (show 2 + 2 = 4 from rfl)))
    {u : H4 X} {v : H4 Y} (hu : u ≠ 0) (push : push4 π v = (3 : ℚ) • u) :
    signature v = 3 * signature u := by
  obtain ⟨o, c, c0, rfl⟩ := oriented (E := E) hn (u := u) hu
  obtain ⟨d, rfl⟩ := multiple hn (raise hπ o) v
  have p := triple_push hn π hπ o x s hs h
  have q : (d * 3 - 3 * c) • o.fundamentalClassOver hn ℚ = 0 := by
    rw [sub_smul, sub_eq_zero, mul_smul, mul_smul]
    refine Eq.trans ?_ push
    exact (congrArg (d • ·) p.symm).trans (map_smul (push4 π) d _).symm
  have dc : d = c := by
    have := (smul_eq_zero.1 q).resolve_right (o.fundamentalClassOver_ne_zero hn ℚ)
    linarith
  rw [dc]
  refine (signature_positive _ c0).trans (Eq.trans ?_ (congrArg (3 * ·)
    (signature_positive _ c0).symm))
  exact (index_eq Y _).trans ((law o).trans (congrArg (3 * ·) (index_eq X _).symm))

end Chiral.Carrier
