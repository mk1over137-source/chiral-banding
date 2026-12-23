-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.ShellOrbit
public import ChiralBand.Joint.ShellSlice
public import ChiralBand.Joint.ShellScale
public import ChiralBand.Joint.GlobalRotation
public import ChiralBand.Joint.PinchSplit

@[expose] public section

/-! Equivariance for rotation on the compact shell and after coning the ends. -/
noncomputable section
namespace FreePlug.A2
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology
open Chiral Chiral.Calibration Chiral.Pinch DoubleCyl LensTower

def compactify : C(X,Shell) :=
  bareSection.comp (injectLower.comp (normalize.comp (injectTall.comp start)))

theorem retain : Function.Injective (induced compactify) := by
  intro x y e
  unfold compactify at e
  simp only [← induced_comp] at e
  exact start_inj (tall_inj (homology_inj normalize _ normalize_homotopy (lower_inj (section_inj e))))

theorem commute (h : H) : compactify.comp (turn h) = (sheet h).comp compactify := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change cbrt 1 * (root h * z x) / cbrt (total (start x).val) =
    root h * (cbrt 1 * z x / cbrt (total (start x).val))
  ring

theorem cone_moves {h : H} (ne : h ≠ 1) :
    ∃ y : H2 ShellCone, induced (spinCone h) y ≠ y := by
  obtain ⟨x,hx⟩ := turn_moves ne
  refine ⟨shellIso (induced compactify x),fun k => hx (retain (shellIso.injective ?_))⟩
  have e (z : H2 Shell) : shellIso z = induced sheetIn z :=
    induced_comp (includeCap (seams inner)) (includeCap shellOuter) z
  rw [e,induced_comp (turn h) compactify,commute,← induced_comp compactify (sheet h),
    induced_comp (sheet h) sheetIn]
  rw [e,induced_comp sheetIn (spinCone h)] at k
  rw [e,show sheetIn.comp (sheet h) = (spinCone h).comp sheetIn from
    ContinuousMap.ext fun x => (spin_sheet h x).symm]
  exact k

end FreePlug.A2
