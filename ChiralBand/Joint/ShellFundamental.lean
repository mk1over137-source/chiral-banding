-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.ShellMono
public import ChiralBand.Joint.ShellVanish
public import ChiralBand.Joint.ShellIrrep

@[expose] public section

/-! Rotation fixes every top class. We need no choice of a fundamental class. -/
noncomputable section
namespace Chiral.ShellRep
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CapHomology hiding Deck
open Pinch FreePlug LensTower Relative DoubleCyl LocalForm Calibration

theorem inner_four : IsZero (H4 (Cone (seams inner))) := by
  obtain ⟨d,hd,e⟩ := boundary_mono (seams inner) A2.shell_four
  have : Mono (homologyMap (singular.map (TopCat.ofHom (seams inner))) 3) := Detect.inner_mono
  exact IsZero.of_mono_eq_zero d (zero_of_comp_mono _ e)

theorem coneFour : AtMost (H4 ShellCone) 1 := by
  obtain ⟨d,hd,_⟩ := boundary_mono shellOuter inner_four
  have := Orient.lens_three.finite
  have hin := (ModuleCat.mono_iff_injective d).mp hd
  exact ⟨Module.Finite.of_injective d.hom hin,
    (LinearMap.finrank_le_finrank_of_injective hin).trans Orient.lens_three.rank⟩

theorem fixed (h : H) (x : H4 ShellCone) : push4 (spinCone h) x = x := by
  by_contra ne
  have hc (y : H4 ShellCone) :
      push4 (spinCone h) (push4 (spinCone h) (push4 (spinCone h) y)) = y := by
    rw [push4_comp,push4_comp]
    have e : ((spinCone h).comp (spinCone h)).comp (spinCone h) = ContinuousMap.id ShellCone :=
      ContinuousMap.ext (spinCone_cube h)
    rw [e]
    have eq : TopCat.ofHom (ContinuousMap.id ShellCone) = 𝟙 _ := rfl
    unfold push4 inc
    rw [eq,singular.map_id,homologyMap_id]
    rfl
  have := coneFour.finite
  have k := (cyclotomic (push4 (spinCone h)) (coneFour.rank.trans (by decide)) hc ⟨x,ne⟩).1
  exact absurd (k ▸ coneFour.rank : 2 ≤ 1) (by decide)

end Chiral.ShellRep
