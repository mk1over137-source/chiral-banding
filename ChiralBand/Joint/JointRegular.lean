-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.JointPlug
public import ChiralBand.Joint.LinkShell

@[expose] public section

/-! Off the branch locus the open projection is locally injective. -/
noncomputable section
namespace Chiral.Joint
open Topology Set DoubleCyl LensTower FreePlug Links
open scoped unitInterval

theorem cube_patch (z : ℂ) (hz : z ≠ 0) :
    ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ InjOn (fun w => w ^ 3) U := by
  have ho : IsOpen {p : ℂ × ℂ | p.1^2 + p.1*p.2 + p.2^2 ≠ 0} :=
    isOpen_ne_fun (by fun_prop) continuous_const
  have h : z^2 + z*z + z^2 ≠ 0 := by
    rw [show z^2 + z*z + z^2 = 3*z^2 by ring]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hz)
  obtain ⟨u,v,hu,hv,a,b,sub⟩ := isOpen_prod_iff.mp ho z z h
  refine ⟨u ∩ v,hu.inter hv,⟨a,b⟩,?_⟩
  intro x hx y hy eq
  have hn : x^2 + x*y + y^2 ≠ 0 := sub (show (x,y) ∈ u ×ˢ v from ⟨hx.1,hy.2⟩)
  apply sub_eq_zero.mp
  apply Or.resolve_right (mul_eq_zero.mp (show (x-y)*(x^2+x*y+y^2) = 0 by
    rw [show (x-y)*(x^2+x*y+y^2) = x^3 - y^3 by ring,sub_eq_zero.mpr eq]))
  exact hn

theorem regular_chart (x : Shell) (ht : 0 < height x) (hu : height x < 1)
    (hz : x.val.2.2 ≠ 0) : HasChart x := by
  obtain ⟨U,ho,hx,inj⟩ := cube_patch _ hz
  let S := {p : Shell | p.val.2.2 ∈ U}
  have hS : IsOpen S := ho.preimage (by fun_prop : Continuous fun p : Shell => p.val.2.2)
  have hb : IsOpenEmbedding (forgetRoot ∘ (Subtype.val : ↥S → Shell)) := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (root_cont.comp continuous_subtypeVal) ?_ (root_open.comp hS.isOpenMap_subtypeVal)
    intro p q e
    have a : p.val.val.1 = q.val.val.1 := congrArg (fun a : S3 × I => a.1) e
    have b : p.val.val.2.1 = q.val.val.2.1 := congrArg (fun a : S3 × I => a.2) e
    refine Subtype.ext (Subtype.ext (Prod.ext a (Prod.ext b (inj p.prop q.prop ?_))))
    change p.val.val.2.2^3 = q.val.val.2.2^3
    rw [p.val.prop,q.val.prop,a,b]
  obtain ⟨s⟩ := sphereCharts
  have j : IsOpenEmbedding (Subtype.val : J → I) := isOpen_Ioo.isOpenEmbedding_subtypeVal
  apply chart_down hS.isOpenEmbedding_subtypeVal.isLocalHomeomorph (w := ⟨x,hx⟩)
  apply chart_up hb
  exact chart_down ((IsOpenEmbedding.id (X := S3)).prodMap j).isLocalHomeomorph
    (product_charts time_open (x.val.1,⟨height x,ht,hu⟩))

end Chiral.Joint
