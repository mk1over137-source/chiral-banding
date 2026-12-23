-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.ProjAffine
public import ChiralBand.Joint.ProjRetract
public import ChiralBand.Joint.ShellPair
public import ChiralBand.Joint.GlobalSquare

@[expose] public section

/-! The overlap of the two affine charts of the projective line is the punctured
complex plane (`overlap`), and each chart has vanishing H₁ and H₂
(`left_vanishing`). By Mayer–Vietoris the second rational homology of the line
has rank one (`line_rank`). -/
noncomputable section
namespace Chiral.Pinch.Proj
open FreePlug PlanePatch CapHomology DoubleCyl
open CategoryTheory HomologicalComplex

theorem overlap_test (z : ℂ) :
    z ≠ 0 ↔ (affine false z).val ∈ left true := by
  change z ≠ 0 ↔ (put false z).val ∈ left true
  unfold put
  rw [window]
  change z ≠ 0 ↔ (affineFrame false z).val (side (!false)) ≠ 0
  rw [secondary,mul_ne_zero_iff]
  exact (and_iff_right (Complex.ofReal_ne_zero.mpr (scale_pos _).ne')).symm

def overlap : A2.U ≃ₜ ↥(left false ∩ left true) :=
  ((affine false).subtype (p := fun z => z ∈ ({(0 : ℂ)}ᶜ : Set ℂ))
    (q := fun x : ↥(left false) => x.val ∈ left true) (fun z => overlap_test z)).trans
    ⟨⟨fun x => ⟨x.val.val,x.val.prop,x.prop⟩,
      fun x => ⟨⟨x.val,x.prop.1⟩,x.prop.2⟩,fun _ => rfl,fun _ => rfl⟩,
      by fun_prop,by fun_prop⟩

theorem left_vanishing (b : Bool) : EndVanishing (chains (TopCat.of ↥(left b))) :=
  HandleCover.ofEquiv (affine b).symm.toHomotopyEquiv
    ⟨contractibleHomology ℂ 1 one_ne_zero,contractibleHomology ℂ 2 (by decide)⟩

theorem line_rank : Module.finrank ℚ (H2 ↥line) = 1 := by
  rw [A2.pair_rank (left_open false) (left_open true) windows
    (left_vanishing false) (left_vanishing true)]
  obtain ⟨a,_⟩ := Mesh.smallSpheres_proved
  let e := overlap.symm.toHomotopyEquiv.trans
    (A2.punctureC.toHomotopyEquiv.trans (A2.sphereP _))
  exact (homologyIso e 1).toLinearEquiv.finrank_eq.trans (A2.circle_rank a)

end Chiral.Pinch.Proj
