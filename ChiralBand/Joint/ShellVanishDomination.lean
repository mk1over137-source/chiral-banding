-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.ShellVanishOpen

@[expose] public section

/-! The shear, radial normalization and collar homotopies transfer vanishing
from the affine model to the compact shell. We reuse the maps of
FreePlugShellCone, FreePlugShellTall, FreePlugShellHomology,
FreePlugShellPush and FreePlugShellBare at arbitrary homology degree. -/
noncomputable section
namespace FreePlug.A2
open CategoryTheory CategoryTheory.Limits CapHomology
open scoped unitInterval

private theorem cone_zero (n : ℕ) (a : IsZero ((chains (TopCat.of X)).homology n)) :
    IsZero ((chains (TopCat.of Cone)).homology n) := by
  have : ContractibleSpace Pos :=
    (convex_Ioi (0 : ℝ)).contractibleSpace ⟨1, by simp⟩
  have z := a.of_iso (homologyIso (tallHomeo.toHomotopyEquiv.trans (contractRight _ _)) n)
  let f : C(Cone,Tall) := ⟨fun x => ⟨shear 1 x,shear_pos x⟩, Continuous.subtype_mk
    (shear_cont.comp (continuous_const.prodMk continuous_id)) _⟩
  let g : C(Tall,Cone) := ⟨Subtype.val,continuous_subtypeVal⟩
  refine zero_dominated f g (ContinuousMap.Homotopic.symm ⟨?_⟩) n z
  exact { toFun := fun x => shear x.1 x.2
          continuous_toFun := shear_cont
          map_zero_left := shear_zero
          map_one_left := fun _ => rfl }

private theorem lower_zero (n : ℕ) (a : IsZero ((chains (TopCat.of Cone)).homology n)) :
    IsZero ((chains (TopCat.of Lower)).homology n) := by
  refine zero_dominated ⟨liftPoint,lift_cont⟩ ⟨radial,radial_cont⟩ ?_ n a
  have e : (⟨radial,radial_cont⟩ : C(Cone,Lower)).comp ⟨liftPoint,lift_cont⟩ =
      ContinuousMap.id Lower := ContinuousMap.ext radial_lift
  rw [e]

private theorem bare_zero (n : ℕ) (a : IsZero ((chains (TopCat.of Lower)).homology n)) :
    IsZero ((chains (TopCat.of Bare)).homology n) := by
  have h (p : Bare) : 0 < (raiseP 1 p).val.2.1.val :=
    lt_of_lt_of_le (show 0 < (1:ℝ)/4 by norm_num) (le_max_right _ _)
  let f : C(Bare,Lower) := ⟨fun p => ⟨raiseP 1 p,h p⟩,
    Continuous.subtype_mk (raise_cont.comp (continuous_const.prodMk continuous_id)) _⟩
  let g : C(Lower,Bare) := ⟨Subtype.val,continuous_subtypeVal⟩
  refine zero_dominated f g (ContinuousMap.Homotopic.symm ⟨?_⟩) n a
  exact { toFun := fun x => raiseP x.1 x.2
          continuous_toFun := raise_cont
          map_zero_left := raise_zero
          map_one_left := fun _ => rfl }

theorem shell_zero_of_affine (n : ℕ) (a : IsZero ((chains (TopCat.of X)).homology n)) :
    IsZero ((chains (TopCat.of Shell)).homology n) := by
  have z := bare_zero n (lower_zero n (cone_zero n a))
  refine zero_dominated bareMap bareSection (ContinuousMap.Homotopic.symm ⟨?_⟩) n z
  exact { toFun := fun x => slide x.2 (shrinkTime x.1 (height x.2)) (cutoff_shrink _ _)
          continuous_toFun := by unfold slide shrinkTime; fun_prop
          map_zero_left := fun x => by
            refine Subtype.ext (Prod.ext rfl (Prod.ext (Subtype.ext ?_) rfl))
            change (1-(0:ℝ))*(height x).val + 0*_ = (height x).val
            ring
          map_one_left := fun x => by
            refine Subtype.ext (Prod.ext rfl (Prod.ext (Subtype.ext ?_) rfl))
            change (1-(1:ℝ))*(height x).val + 1*((cutoff (height x)+1)/3) = (cutoff (height x)+1)/3
            ring }

end FreePlug.A2
