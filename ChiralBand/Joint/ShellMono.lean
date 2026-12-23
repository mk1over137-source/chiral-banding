-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.ShellRead
public import ChiralBand.Joint.ShellBoundary
public import ChiralBand.Joint.CapMeshComponents

@[expose] public section

/-! The three detectors give a left inverse to the inner sphere maps
on homology. Reassembling the three components proves injectivity. -/
noncomputable section
namespace FreePlug.Detect
open LensTower
open scoped ComplexConjugate unitInterval

open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology
open Chiral.Relative

def back : C(A2.P,S3) :=
  ⟨fun y => ⟨‖y.val‖⁻¹ • y.val,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,norm_inv,Real.norm_eq_abs,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr y.prop)])⟩,
   Continuous.subtype_mk ((continuous_subtypeVal.norm.inv₀
    (fun y : A2.P => norm_ne_zero_iff.mpr y.prop)).smul continuous_subtypeVal) _⟩

theorem back_own (i : Fin 3) :
    (back.comp (read (label i))).comp (inner i) = ContinuousMap.id S3 := by
  rw [ContinuousMap.comp_assoc,own]
  apply ContinuousMap.ext
  intro x
  exact Subtype.ext (show ‖x.val‖⁻¹ • x.val = x.val by
    rw [mem_sphere_zero_iff_norm.mp x.prop,inv_one,one_smul])

abbrev run (i : Fin 3) := homologyMap
  (singular.map (TopCat.ofHom (back.comp (read (label i))))) 3

theorem pick (i j : Fin 3) :
    homologyMap (singular.map (TopCat.ofHom (inner j))) 3 ≫ run i =
      if j = i then 𝟙 _ else 0 := by
  unfold run
  rw [← homologyMap_comp,← singular.map_comp]
  change homologyMap (singular.map (TopCat.ofHom
    ((back.comp (read (label i))).comp (inner j)))) 3 = _
  split_ifs with h
  · subst j
    rw [back_own,show TopCat.ofHom (ContinuousMap.id S3) = 𝟙 _ from rfl,
      singular.map_id,homologyMap_id]
  rw [ContinuousMap.comp_assoc,other h]
  let b := line (root (label j) - root (label i)) (sub_ne_zero.mpr (root_inj.ne (label.injective.ne h)))
  change homologyMap (singular.map (TopCat.ofHom coord ≫ TopCat.ofHom (back.comp b))) 3 = _
  rw [singular.map_comp,homologyMap_comp,(contractibleHomology ℂ 3 (by decide)).eq_of_tgt
    (homologyMap (singular.map (TopCat.ofHom coord)) 3) 0,Limits.zero_comp]

abbrev joint : Components.space 3 S3 ⟶ TopCat.of Shell := TopCat.ofHom (seams inner)
abbrev jointMap := homologyMap (singular.map joint) 3

theorem read_component (i : Fin 3) :
    jointMap ≫ run i = homologyMap (Components.take S3 i) 3 := by
  have e := Components.homology_reassemble 3 S3 3
  have k (j : Fin 3) :
      homologyMap (singular.map (Components.incl S3 j)) 3 ≫ jointMap =
        homologyMap (singular.map (TopCat.ofHom (inner j))) 3 := by
    rw [jointMap,← homologyMap_comp,← singular.map_comp]
    rfl
  rw [← Category.id_comp (jointMap ≫ run i)]
  change ∑ i : Fin 3, homologyMap (Components.take S3 i) 3 ≫
    homologyMap (singular.map (Components.incl S3 i)) 3 =
    𝟙 ((singular.obj (Components.space 3 S3)).homology 3) at e
  rw [← e,Preadditive.sum_comp]
  have f (j : Fin 3) : homologyMap (singular.map (Components.incl S3 j)) 3 ≫ jointMap ≫ run i =
      if j = i then 𝟙 _ else 0 := by rw [← Category.assoc,k,pick]
  rw [Finset.sum_eq_single i]
  · rw [Category.assoc,f,ite_eq_left rfl,Category.comp_id]
  · intro j _ h
    rw [Category.assoc,f,ite_eq_right h,Limits.comp_zero]
  · simp

theorem inner_mono : Mono jointMap := by
  apply (ModuleCat.mono_iff_injective _).mpr
  intro x y e
  have he (i : Fin 3) : homologyMap (Components.take S3 i) 3 x =
      homologyMap (Components.take S3 i) 3 y := by
    rw [← read_component]
    exact congrArg (run i).hom e
  have eq := Components.homology_reassemble 3 S3 3
  have h := ConcreteCategory.congr_hom eq x
  have h' := ConcreteCategory.congr_hom eq y
  let q := fun i : Fin 3 => homologyMap (Components.take S3 i) 3 ≫
    homologyMap (singular.map (Components.incl S3 i)) 3
  change (∑ i, q i).hom x = x at h
  change (∑ i, q i).hom y = y at h'
  rw [ModuleCat.hom_sum,LinearMap.sum_apply] at h h'
  refine h.symm.trans (Eq.trans ?_ h')
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (homologyMap (singular.map (Components.incl S3 i)) 3).hom (he i)

end FreePlug.Detect
