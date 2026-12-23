-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.BranchMove

@[expose] public section

/-! The quotient fibers, including the branch points, and a concrete
ordinary point with eighteen distinct lifts. -/
noncomputable section
namespace Chiral.Branch
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open SphereBand LensTower Relative Orient
open CapHomology hiding Deck
open Topology Set
open LensBranch TorusChart Metric

def quotient : C(S3,L9) := ⟨q9,covering9.toIsQuotientMap.continuous⟩

def upstairs := Orient.projection.comp quotient

theorem upstairs_quotient : IsQuotientMap upstairs :=
  (quotient_transport (chart exactAdjust)).comp covering9.toIsQuotientMap

theorem fiber (x y : S3) : upstairs x = upstairs y ↔ ∃ i, move i y = x := by
  change (chart exactAdjust).symm (sphereHomeo (branchMap (q9 x))) =
    (chart exactAdjust).symm (sphereHomeo (branchMap (q9 y))) ↔ _
  rw [(chart exactAdjust).symm.injective.eq_iff,sphereHomeo.injective.eq_iff,branchMap_q9 y]
  change q9 x ∈ branchMap ⁻¹' {onSphere y} ↔ _
  rw [branch_fiber]
  change q9 x = q9 y ∨ q9 x = q9 (exchange y) ↔ _
  constructor
  · rintro (e|e)
    · obtain ⟨g,hg⟩ := covering9.apply_eq_iff_mem_orbit.mp e
      exact ⟨(false,g),hg⟩
    · obtain ⟨g,hg⟩ := covering9.apply_eq_iff_mem_orbit.mp e
      exact ⟨(true,g),hg⟩
  · rintro ⟨⟨b,g⟩,rfl⟩
    cases b
    · exact Or.inl (show q9 (g • y) = q9 y from covering9.map_smul g)
    · exact Or.inr (show q9 (g • exchange y) = q9 (exchange y) from covering9.map_smul g)

def pole : S3 := ⟨!₂[(1:ℂ),0],by
  rw [mem_sphere_zero_iff_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]⟩

theorem no_double (g h : G) (x : S3) (a : g • x = pole) (b : h • exchange x = pole) :
    False := by
  have a' := congrArg (fun y : S3 => y.val 1) a
  change (g.val : ℂ) * x.val 1 = 0 at a'
  have h₁ : x.val 1 = 0 := (mul_eq_zero.mp a').resolve_left g.val.ne_zero
  have b' := congrArg (fun y : S3 => y.val 0) b
  change (h.val : ℂ) * right x.val = 1 at b'
  simp [right,h₁] at b'

theorem ordinary (i j : Index) (x : S3) (a : move i x = pole) (b : move j x = pole) :
    i = j := by
  rcases i with ⟨u,g⟩
  rcases j with ⟨v,h⟩
  cases u <;> cases v
  · exact Prod.ext rfl (IsCancelSMul.right_cancel g h x (a.trans b.symm))
  · exact (no_double g h x a b).elim
  · exact (no_double h g x b a).elim
  · exact Prod.ext rfl (IsCancelSMul.right_cancel g h (exchange x) (a.trans b.symm))

end Chiral.Branch
