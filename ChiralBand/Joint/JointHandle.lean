-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.JointCore
public import ChiralBand.Joint.JointLens

@[expose] public section

/-! All points of the actual surgery trace away from the two marked ends are charted. -/
noncomputable section
namespace Chiral.Joint
open Topology Set CapHomology CapHomology.RealHandle LensTower DoubleCyl GlueCover Cap
open scoped unitInterval

theorem time_open : IsOpenEmbedding (fun t : J => t.val.val) := by
  refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal,?_⟩
  rw [show range (fun t : J => t.val.val) = Ioo (0 : ℝ) 1 by
    ext t
    exact ⟨fun ⟨x,h⟩ => h ▸ (show x.val.val ∈ Ioo (0 : ℝ) 1 from x.prop),
      fun h => ⟨⟨⟨t,h.1.le,h.2.le⟩,h⟩,rfl⟩⟩]
  exact isOpen_Ioo

variable {W : Type} [TopologicalSpace W] [T2Space W] (B : Adjunction W L9 1)

theorem collar_chart (l : L9) (t : I) (ht : 0 < t) (hu : t < 1) :
    HasChart (B.collar (l,t)) := by
  obtain ⟨c⟩ := lens9Charts
  let j : L9 × J → W := fun z => B.collar (z.1,z.2.val)
  have he : IsOpenEmbedding j := by
    refine ⟨(B.collar.continuous.isClosedEmbedding B.embedded).isEmbedding.comp
      (IsEmbedding.id.prodMap IsEmbedding.subtypeVal),?_⟩
    have h : range j = B.collar '' {z | z.2 < 1} \ range B.incoming := by
      ext w
      constructor
      · rintro ⟨⟨u,s⟩,rfl⟩
        refine ⟨⟨(u,s.val),s.prop.2,rfl⟩,?_⟩
        rintro ⟨v,hv⟩
        exact s.prop.1.ne (congrArg Prod.snd (B.embedded hv))
      · rintro ⟨⟨⟨u,s⟩,hs,rfl⟩,h⟩
        have hp : s ≠ 0 := by
          rintro rfl
          exact h ⟨u,rfl⟩
        exact ⟨(u,⟨s,lt_of_le_of_ne unitInterval.nonneg' hp.symm,hs⟩),rfl⟩
    rw [h]
    exact (end_open B 1).sdiff (isCompact_range B.incoming.continuous).isClosed
  exact chart_down he.isLocalHomeomorph (product_charts time_open (l,⟨t,ht,hu⟩))

variable (M : Dual.Pair)

theorem at_collar (y : L9) (u : I) (h : u < 1)
    (hw : M.first.collar (y,u) ∈ away (both (bottom M.trace))) :
    HasChart (M.first.collar (y,u)) := by
  have hp : u ≠ 0 := by
    rintro rfl
    exact hw ⟨(0,y),rfl⟩
  exact collar_chart M.first y u (lt_of_le_of_ne unitInterval.nonneg' hp.symm) h

theorem at_handle (s t : S1) (a b : I)
    (hw : M.common.h (s,t,a,b) ∈ away (both (bottom M.trace))) :
    HasChart (M.common.h (s,t,a,b)) := by
  have hb : b ≠ 1 := by
    rintro rfl
    exact hw ⟨(0,_),(Dual.Forward.block_torus M.F M.first rfl s t a).symm⟩
  by_cases ha : a = 1
  · subst a
    rcases Dual.splitRad b with ⟨r,rfl⟩|⟨u,rfl⟩
    · exact (hw ⟨(1,M.G.a ((0,Dual.standard.q (t,r)),s)),
        (Dual.opposite_torus M.F M.G M.first rfl t s r).trans
          (Dual.Forward.block_lo M.F M.first rfl s t 1 r).symm⟩).elim
    · have eq := Dual.Forward.block_hi M.F M.first rfl s t 1 u
      change M.common.h (s,t,1,Dual.hi u) = _ at eq
      rw [eq] at hw ⊢
      have hu : u ≠ 1 := by
        rintro rfl
        have ex := M.F.seam (M.j (s,t)) s t 1
        rw [← ex.mpr ⟨rfl,rfl⟩] at hw
        exact hw ⟨(1,M.G.i (M.j (s,t))),
          Dual.opposite_exterior M.F M.G M.first rfl (M.j (s,t))⟩
      exact at_collar M _ _ (lt_of_le_of_ne unitInterval.le_one' hu) hw
  exact block_chart M.common (s,t,a,b) ⟨lt_of_le_of_ne unitInterval.le_one' ha,
    lt_of_le_of_ne unitInterval.le_one' hb⟩

theorem traceChart (w : M.W) (hw : w ∈ away (both (bottom M.trace))) :
    HasChart w := by
  rcases M.common.cover w with ⟨⟨x,u⟩,rfl⟩|⟨⟨s,t,a,b⟩,rfl⟩
  · have hu : u ≠ 1 := by
      rintro rfl
      exact hw ⟨(1,M.G.i x),Dual.opposite_exterior M.F M.G M.first rfl x⟩
    exact at_collar M (M.F.i x) u (lt_of_le_of_ne unitInterval.le_one' hu) hw
  · exact at_handle M s t a b hw

end Chiral.Joint
