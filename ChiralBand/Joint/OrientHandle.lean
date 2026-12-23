-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.OrientCircle

@[expose] public section

/-! The inclusion of the incoming end of a handle attachment to L(9,1) is an isomorphism on
third homology (`incoming_iso`). This applies to both ends of the marked handle trace.
Their relative sign is computed in OrientFixed.lean and BranchSigned.lean. -/
noncomputable section
namespace Chiral.Orient
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CapHomology LensTower Relative
open CapHomology.RealHandle

theorem first_iso (B C : Chain) (z : IsZero (C.homology 3)) :
    IsIso (homologyMap (biprod.inl : B ⟶ B ⊞ C) 3) := by
  refine ⟨homologyMap biprod.fst 3,?_,?_⟩
  · rw [← homologyMap_comp,biprod.inl_fst,homologyMap_id]
  · have h := congrArg (fun f : B ⊞ C ⟶ B ⊞ C => homologyMap f 3) biprod.total
    have e : homologyMap (biprod.inr : C ⟶ B ⊞ C) 3 = 0 := z.eq_of_src _ _
    rw [homologyMap_add,homologyMap_comp,homologyMap_comp,e,Limits.comp_zero,add_zero,
      homologyMap_id] at h
    exact h

theorem pushout_first {A B C : Chain} (i : A ⟶ B) (j : A ⟶ C) [Mono i]
    (z₂ : IsZero (A.homology 2)) (z₃ : IsZero (A.homology 3)) (z : IsZero (C.homology 3)) :
    IsIso (homologyMap (pushout.inl i j) 3) := by
  let G := biprod.desc (pushout.inl i j) (pushout.inr i j)
  have s := glueExact i j
  have : Mono (homologyMap G 3) := (s.homology_exact₂ 3).mono_g (z₃.eq_of_src _ _)
  have : Epi (homologyMap G 3) := (s.homology_exact₃ 3 2 rfl).epi_f (z₂.eq_of_tgt _ _)
  have := isIso_of_mono_of_epi (homologyMap G 3)
  have := first_iso B C z
  have h : (biprod.inl : B ⟶ B ⊞ C) ≫ G = pushout.inl i j := biprod.inl_desc _ _
  rw [← h,homologyMap_comp]
  infer_instance

variable {W : Type} [TopologicalSpace W] (A : Adjunction W L9 1)

theorem open_side_iso : IsIso (homologyMap (singular.map (OpenCover.into A.U)) 3) := by
  have m : Mono (OpenCover.left A.U A.V) :=
    (TopCat.mono_iff_injective _).mpr fun _ _ h => Subtype.ext (congrArg (fun z : ↥A.U => z.val) h)
  let i := singular.map (OpenCover.left A.U A.V)
  let j := singular.map (OpenCover.right A.U A.V)
  have := A.contractV
  have := pushout_first i j ((circle_high 1 one_ne_zero).of_iso (homologyIso A.oneOverlap 2))
    ((circle_high 2 (by decide)).of_iso (homologyIso A.oneOverlap 3))
    (contractibleHomology A.V 3 (by decide))
  have := OpenCover.quasi_comparison A.U A.V A.openU A.openV A.union
  have : IsIso (homologyMap (OpenCover.comparison A.U A.V) 3) :=
    (isoOfQuasiIsoAt _ 3).isIso_hom
  have h : pushout.inl i j ≫ OpenCover.comparison A.U A.V = singular.map (OpenCover.into A.U) :=
    pushout.inl_desc _ _ _
  rw [← h,homologyMap_comp]
  infer_instance

theorem incoming_iso : IsIso (homologyMap (inc A.incoming) 3) := by
  have : IsIso (homologyMap (inc A.spine) 3) := (homologyIso A.ontoEnd 3).isIso_inv
  have := open_side_iso A
  change IsIso (homologyMap (singular.map (TopCat.ofHom A.spine ≫ OpenCover.into A.U)) 3)
  rw [singular.map_comp,homologyMap_comp]
  infer_instance

end Chiral.Orient
