-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.HeegaardRetraction
public import ChiralBand.Joint.ExteriorCoreCircle
public import ChiralBand.Joint.PunctureMV

@[expose] public section

/-! The slit changes the overlap by a map monic on first homology.
Both open pieces of the source have zero second homology. -/
noncomputable section
namespace Heegaard
open LensTower Set
open CategoryTheory CategoryTheory.Limits HomologicalComplex ModHom ModHom.OpenCover
open CapHomology (S1)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem mono_comp_right (f : C(X,Y)) (g : C(Y,X))
    (h : (ContinuousMap.id X).Homotopic (g.comp f)) (n : ℕ) :
    Mono (homologyMap (singular.map (TopCat.ofHom f)) n) := by
  refine @mono_of_mono _ _ _ _ _ _ (homologyMap (singular.map (TopCat.ofHom g)) n) ?_
  rw [homology_comp _ _ h.symm n]
  infer_instance

theorem factor_zero (h : ∃ f : C(X,S1), ∃ g : C(S1,X),
    (ContinuousMap.id _).Homotopic (g.comp f)) :
    IsZero ((chains (TopCat.of X)).homology 2) := by
  obtain ⟨f,g,hg⟩ := h
  have := mono_comp_right f g hg 2
  exact IsZero.of_mono (homologyMap (singular.map (TopCat.ofHom f)) 2) circleZero

abbrev Hole := ↥({pole}ᶜ : Set L9)
def incl : C(Hole,L9) := ⟨Subtype.val,continuous_subtypeVal⟩

def unnest {A : Set L9} (h : A ⊆ {pole}ᶜ) : ↥(incl ⁻¹' A) ≃ₜ ↥A where
  toFun x := ⟨x.val.val,x.prop⟩
  invFun y := ⟨⟨y.val,h y.prop⟩,y.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtypeVal.subtypeVal.subtype_mk _
  continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _

theorem sub_solid : solid 0 ⊆ {pole}ᶜ := by rw [← union_slit]; exact subset_union_left
theorem sub_slit : slit ⊆ {pole}ᶜ := by rw [← union_slit]; exact subset_union_right

abbrev U := incl ⁻¹' solid 0
abbrev W := incl ⁻¹' slit

theorem open_cover : U ∪ W = univ := by
  rw [U,W, ← preimage_union,union_slit]
  exact eq_univ_of_forall (fun x => x.prop)

theorem zero_U : IsZero ((chains (TopCat.of ↥U)).homology 2) :=
  factor_zero (pull_factor (unnest sub_solid) factor_solid)

theorem zero_W : IsZero ((chains (TopCat.of ↥W)).homology 2) :=
  factor_zero (pull_factor (unnest sub_slit) factor_slit)

theorem map_U : MapsTo incl U (solid 0) := fun _ h => h
theorem map_W : MapsTo incl W (solid 1) := fun _ h => slit_sub h

def forget : ↥(U ∩ W) ≃ₜ ↥Narrow :=
  unnest (inter_subset_left.trans sub_solid : Narrow ⊆ {pole}ᶜ)

theorem mono_overlap : Mono (homologyMap
    (singular.map (TopCat.ofHom (Puncture.restrict incl (map_U.inter_inter map_W)))) 1) := by
  obtain ⟨g,hg⟩ := overlap
  let h := (⟨forget.symm,forget.symm.continuous⟩ : C(↥Narrow,↥(U ∩ W))).comp g
  refine mono_comp_right _ h ?_ 1
  exact pull forget _ _ hg (fun x => forget.apply_symm_apply (g (narrowIn (forget x))))

theorem mono_pole (h : Mono (homologyMap (comparison (solid 0) (solid 1)) 2)) :
    Mono (homologyMap (singular.map (into ({pole}ᶜ : Set L9))) 2) :=
  Puncture.mv U W (solid 0) (solid 1) incl map_U map_W zero_U zero_W
    (OpenCover.epi U W ((solid_open 0).preimage incl.continuous)
      (slit_open.preimage incl.continuous) open_cover) h mono_overlap

end Heegaard
