-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.HeegaardCover

@[expose] public section

/-! Restricting the second affine chart to angular and ratio conditions. -/
noncomputable section
namespace Heegaard
open LensTower DiskCaps Topology Metric Set NormedSpace
open scoped unitInterval

abbrev Cut := ({1}ᶜ : Set Circle)
abbrev Tilt := ({0}ᶜ : Set ℂ)
abbrev Narrow := solid 0 ∩ slit
abbrev Wide := solid 0 ∩ solid 1

def northChart := coordinates (by decide : (1 : Fin 2) ≠ 0)

def rectangular (S : Set L9) (T : Set Circle) (D : Set ℂ)
    (sub : S ⊆ solid 1) (hr : ∀ x : ↥(solid 1),
      x.val ∈ S ↔ (chart 1 0 x).1 ∈ T ∧ (chart 1 0 x).2 ∈ D) :
    ↥S ≃ₜ ↥T × ↥D := by
  let a : ↥S ≃ₜ {x : ↥(solid 1) // x.val ∈ S} :=
    { toFun x := ⟨⟨x.val,sub x.prop⟩,x.prop⟩
      invFun x := ⟨x.val.val,x.prop⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _
      continuous_invFun := continuous_subtypeVal.subtypeVal.subtype_mk _ }
  let b : {x : ↥(solid 1) // x.val ∈ S} ≃ₜ ↥(T ×ˢ D) := northChart.subtype hr
  exact (a.trans b).trans (Homeomorph.Set.prod T D)

def slitChart : ↥slit ≃ₜ ↥Cut × ↥(univ : Set ℂ) :=
  rectangular _ _ _ slit_sub (fun x => by rw [mem_slit]; exact (and_iff_left trivial).symm)

def narrowChart : ↥Narrow ≃ₜ ↥Cut × ↥Tilt :=
  rectangular _ _ _ (inter_subset_right.trans slit_sub) (fun x => by
    rw [mem_inter_iff,mem_first,mem_slit]; exact and_comm)

def wideChart : ↥Wide ≃ₜ ↥(univ : Set Circle) × ↥Tilt :=
  rectangular _ _ _ inter_subset_right (fun x => by
    rw [mem_inter_iff,mem_first,and_iff_left x.prop]
    exact (and_iff_right trivial).symm)

def narrowIn : C(↥Narrow,↥Wide) :=
  ⟨inclusion (inter_subset_inter_right _ slit_sub), continuous_inclusion _⟩

end Heegaard
