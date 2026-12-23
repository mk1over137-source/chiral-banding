-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.OrientSphere
public import ChiralBand.Joint.PlaneBound
public import ChiralBand.Joint.PlugFaces

@[expose] public section

/-! A direct sum decomposition at degree three for the punctured plane. -/
noncomputable section
namespace FreePlug.Projective
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology
open PlanePatch LensTower Chiral.Orient

abbrev part (b : Bool) := chains (TopCat.of ↥(patch b))

def joinMap : part false ⊞ part true ⟶ chains (TopCat.of Plane) :=
  biprod.desc (singular.map (OpenCover.into (patch false)))
    (singular.map (OpenCover.into (patch true)))

theorem join_iso : IsIso (homologyMap joinMap 3) := by
  let U := patch false
  let W := patch true
  have mi : Mono (OpenCover.left U W) :=
    (TopCat.mono_iff_injective _).mpr fun _ _ e =>
      Subtype.ext (congrArg (fun z : ↥U => z.val) e)
  let i := singular.map (OpenCover.left U W)
  let j := singular.map (OpenCover.right U W)
  let G := biprod.desc (pushout.inl i j) (pushout.inr i j)
  have s := glueExact i j
  have z₂ := (circle_high 1 one_ne_zero).of_iso (homologyIso PlanePatch.overlapEquiv 2)
  have z₃ := (circle_high 2 (by decide)).of_iso (homologyIso PlanePatch.overlapEquiv 3)
  have : Mono (homologyMap G 3) := (s.homology_exact₂ 3).mono_g (z₃.eq_of_src _ _)
  have : Epi (homologyMap G 3) := (s.homology_exact₃ 3 2 rfl).epi_f (z₂.eq_of_tgt _ _)
  have := isIso_of_mono_of_epi (homologyMap G 3)
  have := OpenCover.quasi_comparison U W (patch_open _) (patch_open _) patch_cover
  have : IsIso (homologyMap (OpenCover.comparison U W) 3) :=
    (isoOfQuasiIsoAt _ 3).isIso_hom
  have h : G ≫ OpenCover.comparison U W = joinMap := by
    apply biprod.hom_ext'
    · unfold G joinMap
      rw [← Category.assoc,biprod.inl_desc,biprod.inl_desc]
      exact pushout.inl_desc _ _ _
    · unfold G joinMap
      rw [← Category.assoc,biprod.inr_desc,biprod.inr_desc]
      exact pushout.inr_desc _ _ _
  rw [← h,homologyMap_comp]
  infer_instance

theorem rank_bound : AtMost (H3 Plane) 2 := by
  have := preservesBinaryBiproducts_of_preservesBiproducts (homologyFunctor CapHomology.V (.down ℕ) 3)
  let e := (homologyFunctor CapHomology.V (.down ℕ) 3).mapBiprod (part false) (part true)
  have a (i) := sphere_three.transport (homologyIso (patchEquiv i) 3)
  have := join_iso
  exact (((a false).sum (a true)).transport e).transport (asIso (homologyMap joinMap 3)).symm

end FreePlug.Projective
