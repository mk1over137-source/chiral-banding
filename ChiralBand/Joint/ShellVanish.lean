-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.ShellVanishDomination
public import ChiralBand.Joint.OrientSphere

@[expose] public section

/-! Fourth rational homology vanishes for the compact affine shell.
Each punctured chart has the homotopy type of the three-sphere.
All pairwise overlaps are the same space of circle type. -/
noncomputable section
namespace FreePlug.A2
open CategoryTheory.Limits CapHomology Chiral.Orient

private theorem common_three : IsZero ((chains (TopCat.of ↥common)).homology 3) := by
  let e := ((commonHomeo.toHomotopyEquiv.trans (contractRight _ _)).trans
    punctureC.toHomotopyEquiv).trans (sphereP _)
  exact (circle_high 2 (by decide)).of_iso (homologyIso e 3)

private theorem panel_four (r : LensTower.H) :
    IsZero ((chains (TopCat.of ↥(panel r))).homology 4) :=
  sphere_four.of_iso (homologyIso ((chart r).toHomotopyEquiv.trans (sphereP _)) 4)

theorem affine_four : IsZero ((chains (TopCat.of X)).homology 4) := by
  have i01 := intersection (label.injective.ne (by decide : (0 : Fin 3) ≠ 1))
  have i02 := intersection (label.injective.ne (by decide : (0 : Fin 3) ≠ 2))
  have i12 := intersection (label.injective.ne (by decide : (1 : Fin 3) ≠ 2))
  have a := zero_union _ _ (panel_open (label 0)) (panel_open (label 1)) 3
    (panel_four _) (panel_four _) (by rw [i01]; exact common_three)
  exact zero_open_cover _ _ ((panel_open _).union (panel_open _)) (panel_open _)
    panels_cover 3 a (panel_four _)
    (by rw [Set.union_inter_distrib_right,i02,i12,Set.union_self]; exact common_three)

theorem shell_four : IsZero ((chains (TopCat.of Shell)).homology 4) :=
  shell_zero_of_affine 4 affine_four

end FreePlug.A2
