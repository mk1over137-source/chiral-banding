-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.GlueCoverLocal
public import ChiralBand.Joint.GlueCoverMap

@[expose] public section

/-! Each square formed by retracting an open side of the cylinder is cartesian. -/
noncomputable section
namespace GlueCover
open Topology DoubleCyl

variable {L W L' W' : Type} [TopologicalSpace L] [TopologicalSpace W]
    [TopologicalSpace L'] [TopologicalSpace W']
variable {A A' : Type} [TopologicalSpace A] [TopologicalSpace A']
    {f' : C(L',W')} {f : C(L,W)} {q : C(L',L)} {p : C(W',W)}
    {g' : C(L',A')} {g : C(L,A)} {r : C(A',A)}
    (h : Cartesian f' f q p) (k : Cartesian g' g q r)

theorem retractU (z : ↥(U f' g')) (hz : project h k z.val ∈ U f g) :
    rU f g ⟨_,hz⟩ = p (rU f' g' z) := by
  rcases z with ⟨z,hu⟩
  revert hu
  apply DoubleCyl.cases f' g' z
  · intro w _ _; rfl
  · exact fun a ha => (right_not_mem f' g' a ha).elim
  · intro l t _ _
    simp only [project_center]
    exact h.comm l

theorem retractV (z : ↥(V f' g')) (hz : project h k z.val ∈ V f g) :
    rV f g ⟨_,hz⟩ = r (rV f' g' z) := by
  rcases z with ⟨z,hv⟩
  revert hv
  apply DoubleCyl.cases f' g' z
  · exact fun w hw => (left_not_mem f' g' w hw).elim
  · intro a _ _; rfl
  · intro l t _ _
    simp only [project_center]
    exact k.comm l

theorem cartU :
    Cartesian (along (preU h k) (rU f' g')) (rU f g) (cut (project h k) (U f g)) p := by
  refine cartOn (preU h k) (retractU h k) ?_
  intro x
  apply DoubleCyl.cases f g x
  · intro w hx y e
    change w = p y at e
    refine ⟨⟨left f' g' y,left_mem _ _ _⟩,⟨?_,rfl⟩,?_⟩
    · exact congrArg (left f g) e.symm
    · rintro ⟨z,hz⟩ ⟨ez,ey⟩
      obtain ⟨u,rfl,_⟩ := over_left h k z w ez
      exact Subtype.ext (congrArg (left f' g') (show u = y from ey))
  · exact fun a ha => (right_not_mem f g a ha).elim
  · intro l t hx y e
    obtain ⟨b,⟨eb,ey⟩,hb⟩ := h.fiber l y e
    refine ⟨⟨center f' g' b t,t.prop.2.ne⟩,⟨?_,ey⟩,?_⟩
    · simp only [project_center,eb]
    · rintro ⟨z,hz⟩ ⟨ez,eu⟩
      obtain ⟨u,rfl,hu⟩ := over_center h k z l t ez
      exact Subtype.ext (congrArg (fun v => center f' g' v t) (hb u ⟨hu,eu⟩))

theorem cartV :
    Cartesian (along (preV h k) (rV f' g')) (rV f g) (cut (project h k) (V f g)) r := by
  refine cartOn (preV h k) (retractV h k) ?_
  intro x
  apply DoubleCyl.cases f g x
  · exact fun w hw => (left_not_mem f g w hw).elim
  · intro a hx y e
    change a = r y at e
    refine ⟨⟨right f' g' y,right_mem _ _ _⟩,⟨?_,rfl⟩,?_⟩
    · exact congrArg (right f g) e.symm
    · rintro ⟨z,hz⟩ ⟨ez,ey⟩
      obtain ⟨u,rfl,_⟩ := over_right h k z a ez
      exact Subtype.ext (congrArg (right f' g') (show u = y from ey))
  · intro l t hx y e
    obtain ⟨b,⟨eb,ey⟩,hb⟩ := k.fiber l y e
    refine ⟨⟨center f' g' b t,t.prop.1.ne'⟩,⟨?_,ey⟩,?_⟩
    · simp only [project_center,eb]
    · rintro ⟨z,hz⟩ ⟨ez,eu⟩
      obtain ⟨u,rfl,hu⟩ := over_center h k z l t ez
      exact Subtype.ext (congrArg (fun v => center f' g' v t) (hb u ⟨hu,eu⟩))

end GlueCover
