-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.SlitMatch

@[expose] public section

/-! The two identifications glue. This avoids presentation calculations
for the fundamental group of the twice-punctured disk. -/
noncomputable section
namespace Slit
open Topology Set
open scoped Classical unitInterval
variable {B X Y : Type} [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]

variable {p : X → B} {q : Y → B} {A : Atlas B}
variable (P : Labels A p) (Q : Labels A q)

theorem Labels.other (L : Labels A p) (two : ∀ b, Nat.card (p ⁻¹' {b}) = 2)
    (z : B) (h : z ∈ A.U false ∩ A.U true)
    (ne : (L.a.piece false).s z ≠ (L.a.piece true).s z) :
    (L.a.piece false).s z = (L.b.piece true).s z ∧
    (L.b.piece false).s z = (L.a.piece true).s z := by
  have a := (L.a.piece false).pr _ h.1
  have b := (L.b.piece false).pr _ h.1
  have c := (L.a.piece true).pr _ h.2
  have d := (L.b.piece true).pr _ h.2
  exact ⟨(dichotomy two (c.trans a.symm) (d.trans a.symm) (L.apart true _ h.2)).resolve_left ne,
    ((dichotomy two (a.trans c.symm) (b.trans c.symm) (L.apart false _ h.1)).resolve_left ne.symm).symm⟩

theorem coherent (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (two : ∀ b, Nat.card (p ⁻¹' {b}) = 2) (two' : ∀ b, Nat.card (q ⁻¹' {b}) = 2)
    (ht : Twists A p) (ht' : Twists A q) (x : X) (h : p x ∈ A.U false ∩ A.U true) :
    send P Q false x = send P Q true x := by
  have ep := P.a.overlap hp ht _ h
  have eq := Q.a.overlap hq ht' _ h
  unfold send
  by_cases hc : p x ∈ A.core
  · rw [ep.mpr hc,eq.mpr hc,(Q.b.overlap hq ht' _ h).mpr hc]
  obtain ⟨_,hb⟩ := P.other two _ h (mt ep.mp hc)
  obtain ⟨u,v⟩ := Q.other two' _ h (mt eq.mp hc)
  rw [u,v]
  rcases dichotomy two ((P.a.piece false).pr _ h.1) ((P.b.piece false).pr _ h.1)
      (P.apart false _ h.1) with e|e
  · rw [ite_eq_left e,ite_eq_right (show x ≠ _ from fun he ↦ hc (ep.mp (e.symm.trans he)))]
  · rw [ite_eq_right (show x ≠ _ from fun he ↦ hc (ep.mp (he.symm.trans (e.trans hb)))),
      ite_eq_left (e.trans hb)]

def glue (x : X) : Y := if p x ∈ A.U false then send P Q false x else send P Q true x

theorem glue_proj (x : X) : q (glue P Q x) = p x := by
  unfold glue
  split
  · exact send_proj P Q _ _ (by assumption)
  · exact send_proj P Q _ _ ((A.both _).resolve_left (by assumption))

theorem glue_home (two : ∀ b, Nat.card (p ⁻¹' {b}) = 2) (x : X) :
    glue Q P (glue P Q x) = x := by
  rw [glue,glue_proj P Q,glue]
  split
  · exact home P Q two _ _ (by assumption)
  · exact home P Q two _ _ ((A.both _).resolve_left (by assumption))

theorem glue_continuous (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (two : ∀ b, Nat.card (p ⁻¹' {b}) = 2) (two' : ∀ b, Nat.card (q ⁻¹' {b}) = 2)
    (ht : Twists A p) (ht' : Twists A q) : Continuous (glue P Q) := by
  have hu : ContinuousOn (glue P Q) (p ⁻¹' A.U false) :=
    (continuous_send P Q hp false).congr (fun _ h ↦ ite_eq_left h)
  have hv : ContinuousOn (glue P Q) (p ⁻¹' A.U true) := by
    refine (continuous_send P Q hp true).congr ?_
    intro x h
    unfold glue
    split
    · exact coherent P Q hp hq two two' ht ht' _ ⟨by assumption,h⟩
    · rfl
  exact continuousOn_univ.mp ((hu.union_of_isOpen hv ((A.op _).preimage hp.continuous)
    ((A.op _).preimage hp.continuous)).mono fun x _ ↦ A.both (p x))

theorem matching [LocallyPathConnectedSpace B] (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (two : ∀ b, Nat.card (p ⁻¹' {b}) = 2) (two' : ∀ b, Nat.card (q ⁻¹' {b}) = 2)
    (ht : Twists A p) (ht' : Twists A q) :
    ∃ E : X ≃ₜ Y, ∀ x, q (E x) = p x := by
  obtain ⟨L⟩ := labels A hp two
  obtain ⟨K⟩ := labels A hq two'
  exact ⟨⟨⟨glue L K,glue K L,glue_home L K two,glue_home K L two'⟩,
    glue_continuous L K hp hq two two' ht ht',glue_continuous K L hq hp two' two ht' ht⟩,
    glue_proj L K⟩
end Slit
