-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.ShellModel
public import ChiralBand.Joint.ShellIrrep

@[expose] public section

/-! Determine the representation on the singular homology of the coned shell. -/
noncomputable section
namespace Chiral.ShellRep
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CapHomology hiding Deck
open Pinch FreePlug LensTower Relative DoubleCyl LocalForm Calibration

theorem generator : ∃ h : H, h ≠ 1 := by
  by_contra! e
  exact label.injective.ne (by decide : (0:Fin 3) ≠ 1) ((e _).trans (e _).symm)

theorem action {h : H} (ne : h ≠ 1) :
    Module.finrank ℚ (H2 ShellCone) = 2 ∧
    ∀ y : H2 ShellCone, y + induced (spinCone h) y +
      induced (spinCone h) (induced (spinCone h) y) = 0 := by
  have := A2.shellBound.finite
  have := Module.Finite.equiv shellIso
  apply cyclotomic (FundamentalPair.push (spinCone h))
    (shellIso.finrank_eq.symm.trans_le A2.shellBound.rank) _ (A2.cone_moves ne)
  intro x
  change induced (spinCone h) (induced (spinCone h) (induced (spinCone h) x)) = _
  rw [induced_comp,induced_comp]
  have e : ((spinCone h).comp (spinCone h)).comp (spinCone h) = ContinuousMap.id ShellCone :=
    ContinuousMap.ext (spinCone_cube h)
  rw [e]
  have eq : TopCat.ofHom (ContinuousMap.id ShellCone) = 𝟙 _ := rfl
  unfold induced
  rw [eq,singular.map_id,homologyMap_id]
  rfl

theorem orbit_zero {h : H} (ne : h ≠ 1) (a : Dual ShellCone) :
    a + spinDual h a + spinDual h (spinDual h a) = 0 := by
  apply LinearMap.ext
  intro x
  change a x + a (induced (spinCone h) x) +
    a (induced (spinCone h) (induced (spinCone h) x)) = 0
  simpa only [map_add,map_zero] using congrArg a ((action ne).2 x)

end Chiral.ShellRep
