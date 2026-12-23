-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.LowerRank

@[expose] public section

/-! Retain the quantitative bound through the same domination maps
as ShellVanishDomination. Use surjectivity of the retract on homology. -/
noncomputable section
namespace FreePlug.A2
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology
open scoped unitInterval

private theorem three_dominated {B D : Type} [TopologicalSpace B] [TopologicalSpace D]
    (f : C(B,D)) (g : C(D,B)) (h : (g.comp f).Homotopic (ContinuousMap.id B))
    (n : ℕ) (a : rankAt D 3 n) : rankAt B 3 n := by
  have := epi_of_epi_fac (homology_comp f g h 3)
  exact a.quotient (homologyMap (singular.map (TopCat.ofHom g)) 3)

private theorem cone_bound_three (n : ℕ) (a : rankAt X 3 n) :
    rankAt Cone 3 n := by
  have : ContractibleSpace Pos :=
    (convex_Ioi (0 : ℝ)).contractibleSpace ⟨1, by simp⟩
  have z := a.transport (homologyIso (tallHomeo.toHomotopyEquiv.trans (contractRight _ _)) 3)
  let f : C(Cone,Tall) := ⟨fun x => ⟨shear 1 x,shear_pos x⟩, Continuous.subtype_mk
    (shear_cont.comp (continuous_const.prodMk continuous_id)) _⟩
  let g : C(Tall,Cone) := ⟨Subtype.val,continuous_subtypeVal⟩
  refine three_dominated f g (ContinuousMap.Homotopic.symm ⟨?_⟩) n z
  exact { toFun := fun x => shear x.1 x.2
          continuous_toFun := shear_cont
          map_zero_left := shear_zero
          map_one_left := fun _ => rfl }

private theorem lower_bound_three (n : ℕ) (a : rankAt Cone 3 n) :
    rankAt Lower 3 n := by
  refine three_dominated ⟨liftPoint,lift_cont⟩ ⟨radial,radial_cont⟩ ?_ n a
  have e : (⟨radial,radial_cont⟩ : C(Cone,Lower)).comp ⟨liftPoint,lift_cont⟩ =
      ContinuousMap.id Lower := ContinuousMap.ext radial_lift
  rw [e]

private theorem bare_bound_three (n : ℕ) (a : rankAt Lower 3 n) :
    rankAt Bare 3 n := by
  have h (p : Bare) : 0 < (raiseP 1 p).val.2.1.val :=
    lt_of_lt_of_le (show 0 < (1:ℝ)/4 by norm_num) (le_max_right _ _)
  let f : C(Bare,Lower) := ⟨fun p => ⟨raiseP 1 p,h p⟩,
    Continuous.subtype_mk (raise_cont.comp (continuous_const.prodMk continuous_id)) _⟩
  let g : C(Lower,Bare) := ⟨Subtype.val,continuous_subtypeVal⟩
  refine three_dominated f g (ContinuousMap.Homotopic.symm ⟨?_⟩) n a
  exact { toFun := fun x => raiseP x.1 x.2
          continuous_toFun := raise_cont
          map_zero_left := raise_zero
          map_one_left := fun _ => rfl }

theorem shell_bound_three_of_affine (n : ℕ) (a : rankAt X 3 n) :
    rankAt Shell 3 n := by
  have z := bare_bound_three n (lower_bound_three n (cone_bound_three n a))
  refine three_dominated bareMap bareSection (ContinuousMap.Homotopic.symm ⟨?_⟩) n z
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
