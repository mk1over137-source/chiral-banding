-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.OrientCap
public import ChiralBand.Joint.OrientCompatibility

@[expose] public section

/-! Two copies of the same relative cap class and one signed trace class
determine a global class whose two prescribed pinches have the same image. -/
noncomputable section
namespace Chiral.Orient
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CapHomology Pinch Relative DoubleCyl GlueCover
open scoped unitInterval

variable {L W A : Type} [TopologicalSpace L] [TopologicalSpace W] [TopologicalSpace A]
  (f : Fin 2 → C(L,W)) (g : C(L,A))

theorem selected (i : Fin 2) (z : Cn L 3) (a : Cn A 4) :
    send (pinch (both f) g i) (attached f g i z a) =
      sector g z a + send (ContinuousMap.const (Joined f g) (vertex g)) (attached f g i z a) := by
  have h₁ : (pinch (both f) g i).comp (patch f g i) = includeCap g :=
    ContinuousMap.ext fun x => (pinch_right (both f) g i i x).trans (ite_eq_left rfl)
  have h₂ : (pinch (both f) g i).comp (bridge f g i) = radial g :=
    ContinuousMap.ext fun x => (pinch_mid (both f) g i i x.1 x.2).trans (ite_eq_left rfl)
  simp only [attached,send_add,send_comp,h₁,h₂,sector,ContinuousMap.const_comp]
  abel

theorem collapsed {i j : Fin 2} (h : j ≠ i) (z : Cn L 3) (a : Cn A 4) :
    send (pinch (both f) g i) (attached f g j z a) =
      send (ContinuousMap.const (Joined f g) (vertex g)) (attached f g j z a) := by
  have h₁ : (pinch (both f) g i).comp (patch f g j) = ContinuousMap.const A (vertex g) :=
    ContinuousMap.ext fun x => (pinch_right (both f) g i j x).trans (ite_eq_right h)
  have h₂ : (pinch (both f) g i).comp (bridge f g j) =
      ContinuousMap.const (L × I) (vertex g) :=
    ContinuousMap.ext fun x => (pinch_mid (both f) g i j x.1 x.2).trans (ite_eq_right h)
  simp only [attached,send_add,send_comp,h₁,h₂,ContinuousMap.const_comp]

def assembled (z : Cn L 3) (a : Cn A 4) (w : Cn W 4) : Cn (Joined f g) 4 :=
  attached f g 0 z a + attached f g 1 z a - send (body f g) w

theorem assembled_pinch (z : Cn L 3) (a : Cn A 4) (w : Cn W 4) (i : Fin 2) :
    send (pinch (both f) g i) (assembled f g z a w) =
      sector g z a + send (ContinuousMap.const (Joined f g) (vertex g)) (assembled f g z a w) := by
  have hb : send (pinch (both f) g i) (send (body f g) w) =
      send (ContinuousMap.const (Joined f g) (vertex g)) (send (body f g) w) := by
    rw [send_comp,send_comp]
    rfl
  simp only [assembled,send_sub,send_add,hb]
  rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
  · rw [selected,collapsed f g (show (1 : Fin 2) ≠ 0 by decide)]
    abel
  · rw [selected,collapsed f g (show (0 : Fin 2) ≠ 1 by decide)]
    abel

theorem assembled_cycle (z : Cn L 3) (hz : bd z = 0) (a : Cn A 4) (ha : bd a = send g z)
    (w : Cn W 4) (hw : bd w = endSum f z) :
    bd (assembled f g z a w) = 0 := by
  rw [assembled,bd_sub,bd_add,bd_attached f g 0 z hz a ha,bd_attached f g 1 z hz a ha,
    bd_send,hw,endSum,send_add,sub_self]

theorem glued (z : Cn L 3) (hz : bd z = 0) (a : Cn A 4) (ha : bd a = send g z)
    (h : Opposite f z hz) :
    ∃ u : H4 (Joined f g), ∀ i, push4 (pinch (both f) g i) u = closedSector g z hz a ha := by
  obtain ⟨w,hw⟩ := (trace_chain_iff f z hz).mpr h
  let t := assembled f g z a w
  have ht : t ≫ (chains (TopCat.of (Joined f g))).d 4 3 = 0 :=
    assembled_cycle f g z hz a ha w hw
  refine ⟨class4 t ht,fun i => ?_⟩
  let k := ContinuousMap.const (Joined f g) (vertex g)
  have e : t ≫ (inc (pinch (both f) g i)).f 4 = sector g z a + t ≫ (inc k).f 4 :=
    assembled_pinch f g z a w i
  have h₁ : sector g z a ≫ (chains (TopCat.of (Cone g))).d 4 3 = 0 := bd_sector g z hz a ha
  have h₂ := push_cycle t ht k
  have zero : class4 (t ≫ (inc k).f 4) h₂ = 0 :=
    (push4_class4 t ht k).symm.trans (push4_const _ _)
  have he : class4 (t ≫ (inc (pinch (both f) g i)).f 4) (push_cycle t ht _) =
      class4 (sector g z a + t ≫ (inc k).f 4) (add_cycle _ h₁ _ h₂) := by
    congr 1
  rw [push4_class4,he,class4_add _ h₁ _ h₂,zero,add_zero]
  rfl

end Chiral.Orient
