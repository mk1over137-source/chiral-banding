-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.DualBackward
public import ChiralBand.Joint.DualForward
public import ChiralBand.Joint.DualReverse

@[expose] public section

/-! The opposite end is the old exterior at time one together with the
side of the attached handle. Both miss the collar at time zero. -/

noncomputable section
namespace Dual
open CapHomology CapHomology.RealHandle LensTower Topology
open unitInterval

theorem rev_edge (a : I) : rev (a,1) = (1, lo a) := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · change max 1 (min a.val (2*1)) = (1 : ℝ)
    exact max_eq_left ((min_le_left _ _).trans a.property.2)
  · change min a.val (max (a.val/2) (3*a.val/2-1)) = a.val/2
    rw [max_eq_left (by linarith [a.property.2] : 3*a.val/2-1 ≤ a.val/2),
      min_eq_right (by linarith [a.property.1] : a.val/2 ≤ a.val)]

variable {X W : Type} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace W]
  [T2Space W] {D : Polar} {j : C(S1 × S1,X)} (F : Filling D j)
  (G : Filling D (swap j)) (A : Adjunction W L9 1) (ha : A.attach = F.a)

theorem opposite_exterior (x : X) :
    (Backward.adjunction G (Forward.block F A ha).reverse).incoming (G.i x) =
    A.collar (F.i x,1) := by
  change (Backward.adjunction G (Forward.block F A ha).reverse).collar (G.i x,0) = _
  rw [Backward.collar_exterior]
  change (Forward.block F A ha).p (x,σ 0) = _
  rw [symm_zero,Forward.block_p]

theorem opposite_torus (s t : S1) (a : I) :
    (Backward.adjunction G (Forward.block F A ha).reverse).incoming
      (G.a ((0,D.q (s,a)),t)) = A.handle (((0,D.q (t,1)),s),a) := by
  change (Backward.adjunction G (Forward.block F A ha).reverse).collar
    (G.a ((0,D.q (s,a)),t),0) = _
  rw [Backward.collar_torus]
  change (Forward.block F A ha).h (t,s,rev (a,hi 0)) = _
  rw [hi,lo_zero,symm_zero,rev_edge,Forward.block_lo]

theorem separate : Disjoint (Set.range A.incoming)
    (Set.range (Backward.adjunction G (Forward.block F A ha).reverse).incoming) := by
  rw [Set.disjoint_left]
  rintro _ ⟨y,rfl⟩ ⟨z,h⟩
  change _ = A.collar (y,0) at h
  rcases G.cover z with ⟨x,rfl⟩ | ⟨v,rfl⟩
  · rw [opposite_exterior] at h
    exact one_ne_zero (congrArg Prod.snd (A.embedded h))
  · obtain ⟨s,t,a,rfl⟩ := Forward.faceOnto D v
    rw [opposite_torus] at h
    exact zero_ne_one (congrArg Prod.snd ((A.seam _ _ _).mp h.symm).1)

end Dual
