-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.AxesOverlap

@[expose] public section

noncomputable section
namespace Chiral.Axes
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology
open FreePlug FreePlug.A2 Pinch

theorem kerX (X : Type) [TopologicalSpace X] (n : ℕ)
    (h : Module.finrank ℚ ((chains (TopCat.of X)).homology (n+1)) = 1) :
    AtMost (ModuleCat.of ℚ (LinearMap.ker ((exactX X).δ (n+1) n rfl).hom)) 1 := by
  let p := exactX X
  have w : homologyMap (seq X).f (n+1) ≫ homologyMap (seq X).g (n+1) = 0 := by
    rw [← homologyMap_comp,ShortComplex.zero,homologyMap_zero]
  exact save w (p.comp_δ (n+1) n rfl) (p.homology_exact₃ (n+1) n rfl)
    (both X _ h) (neX X _ h)

theorem collect (X : Type) [TopologicalSpace X] (m n : ℕ)
    (h : AtMost ((seq X).X₃.homology n) m) :
    AtMost ((chains (TopCat.of (X × P))).homology n) m := by
  have := OpenCover.quasi_comparison (win X false) (win X true) ((Proj.left_open false).preimage continuous_snd)
    ((Proj.left_open true).preimage continuous_snd) (cover X)
  exact h.transport (isoOfQuasiIsoAt (OpenCover.comparison (win X false) (win X true)) n).symm

theorem dimOP : AtMost ((chains (TopCat.of (O × P))).homology 1) 1 := by
  apply collect
  have h := kerX O 0 dimO
  erw [deltaZero,ModuleCat.hom_zero,LinearMap.ker_zero] at h
  exact h.transport (LinearEquiv.ofTop (⊤ : Submodule ℚ ((seq O).X₃.homology 1)) rfl).symm.toModuleIso

theorem dimPP : AtMost (H2 (P × P)) 2 := by
  apply collect
  apply finalRank _ (kerX P 1 Proj.line_rank)
  exact dimOP.transport (homologyIso ((interX P).trans (Homeomorph.prodComm P O)).toHomotopyEquiv 1)

end Chiral.Axes
