-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.LowerShell
public import ChiralBand.Joint.ShellMono

@[expose] public section

/-! The three inner inclusions span third homology. Detector coordinates
give an explicit inverse on every class. -/
noncomputable section
namespace FreePlug.Detect
open LensTower CategoryTheory CategoryTheory.Limits HomologicalComplex
open CapHomology Chiral.Orient Chiral.Relative

abbrev pushThree {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A,B)) : H3 A →ₗ[ℚ] H3 B := (homologyMap (inc f) 3).hom

theorem push_comp {A B C' : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C'] (f : C(A,B)) (g : C(B,C')) (x : H3 A) :
    pushThree g (pushThree f x) = pushThree (g.comp f) x := by
  change (homologyMap (singular.map (TopCat.ofHom f)) 3 ≫
    homologyMap (singular.map (TopCat.ofHom g)) 3).hom x = _
  rw [← homologyMap_comp,← singular.map_comp]
  rfl

def combine : (Fin 3 → H3 S3) →ₗ[ℚ] H3 Shell :=
  ∑ i, (pushThree (inner i)).comp (LinearMap.proj i)

theorem combine_apply (x : Fin 3 → H3 S3) : combine x = ∑ i, pushThree (inner i) (x i) := by
  rw [combine,LinearMap.sum_apply]
  rfl

theorem recover (x : Fin 3 → H3 S3) (i : Fin 3) : (run i).hom (combine x) = x i := by
  rw [combine_apply,map_sum,Finset.sum_eq_single i]
  · exact (ConcreteCategory.congr_hom ((pick i i).trans (ite_eq_left rfl)) (x i))
  · intro j _ h
    exact ConcreteCategory.congr_hom ((pick i j).trans (ite_eq_right h)) (x j)
  · simp

theorem combine_onto : Function.Surjective combine := by
  have hi : Function.Injective combine := fun x y h => funext fun i =>
    (recover x i).symm.trans ((congrArg (run i).hom h).trans (recover y i))
  have s := A2.shell_bound_three_of_affine _ A2.affine_three
  have := s.finite
  have := sphere_three.finite
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mp hi
  refine le_antisymm (LinearMap.finrank_le_finrank_of_injective hi) ?_
  rw [Module.finrank_pi_fintype]
  simp only [Fin.sum_univ_three]
  exact s.rank

theorem resolution (x : H3 Shell) : x = ∑ i, pushThree (inner i) ((run i).hom x) := by
  obtain ⟨y,rfl⟩ := combine_onto x
  simp only [recover]
  exact combine_apply y

end FreePlug.Detect
