-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.ShellTurn

@[expose] public section

/-! Move the affine chart into the compact model. The shear preserves
strict positivity on the open face and so does the inner collar motion. -/
noncomputable section
namespace FreePlug.A2
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology
open Chiral Chiral.Calibration DoubleCyl LensTower

open scoped unitInterval

theorem homology_inj {B D : Type} [TopologicalSpace B] [TopologicalSpace D]
    (f : C(B,D)) (g : C(D,B)) (h : (g.comp f).Homotopic (ContinuousMap.id B)) :
    Function.Injective (induced f) := by
  have inv : Function.LeftInverse (induced g) (induced f) :=
    fun x => ConcreteCategory.congr_hom (homology_comp f g h 2) x
  exact inv.injective

def start : C(X,Tall) :=
  ⟨fun x => tallHomeo.symm (x,⟨1,show (0:ℝ) < 1 from zero_lt_one⟩),
    tallHomeo.symm.continuous.comp (continuous_id.prodMk continuous_const)⟩

theorem start_inj : Function.Injective (induced start) := by
  let g : C(Tall,X) := ⟨fun y => (tallHomeo y).1,by fun_prop⟩
  have e : g.comp start = ContinuousMap.id X := by
    apply ContinuousMap.ext
    intro x
    change (tallHomeo (tallHomeo.symm (x,_))).1 = x
    rw [tallHomeo.apply_symm_apply]
  apply homology_inj start g
  rw [e]

def injectTall : C(Tall,FreePlug.A2.Cone) := ⟨Subtype.val,continuous_subtypeVal⟩

theorem tall_inj : Function.Injective (induced injectTall) := by
  let g : C(FreePlug.A2.Cone,Tall) := ⟨fun x => ⟨shear 1 x,shear_pos x⟩,
    Continuous.subtype_mk (shear_cont.comp (continuous_const.prodMk continuous_id)) _⟩
  refine homology_inj _ g (ContinuousMap.Homotopic.symm ⟨?_⟩)
  exact { toFun := fun z => ⟨shear z.1 z.2.val,add_pos_of_pos_of_nonneg z.2.prop
            (mul_nonneg z.1.prop.1 (by positivity))⟩
          continuous_toFun := Continuous.subtype_mk
            (shear_cont.comp (continuous_fst.prodMk continuous_snd.subtypeVal)) _
          map_zero_left := fun z => Subtype.ext (shear_zero z.val)
          map_one_left := fun _ => rfl }

def injectLower : C(Lower,Bare) := ⟨Subtype.val,continuous_subtypeVal⟩

theorem lower_inj : Function.Injective (induced injectLower) := by
  have h (p : Bare) : 0 < (raiseP 1 p).val.2.1.val :=
    lt_of_lt_of_le (show 0 < (1:ℝ)/4 by norm_num) (le_max_right _ _)
  let g : C(Bare,Lower) := ⟨fun p => ⟨raiseP 1 p,h p⟩,
    Continuous.subtype_mk (raise_cont.comp (continuous_const.prodMk continuous_id)) _⟩
  refine homology_inj _ g (ContinuousMap.Homotopic.symm ⟨?_⟩)
  exact { toFun := fun z => ⟨raiseP z.1 z.2.val,lt_of_lt_of_le z.2.prop (le_max_left _ _)⟩
          continuous_toFun := Continuous.subtype_mk
            (raise_cont.comp (continuous_fst.prodMk continuous_snd.subtypeVal)) _
          map_zero_left := fun z => Subtype.ext (raise_zero z.val)
          map_one_left := fun _ => rfl }

theorem section_inj : Function.Injective (induced bareSection) := by
  have e : bareMap.comp bareSection = ContinuousMap.id Bare :=
    ContinuousMap.ext fun p => Subtype.ext
      (Prod.ext rfl (Prod.ext (Subtype.ext (section_cutoff p.val.2.1)) rfl))
  apply homology_inj bareSection bareMap
  rw [e]

end FreePlug.A2
