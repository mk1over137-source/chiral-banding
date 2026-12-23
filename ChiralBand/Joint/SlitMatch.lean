-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.SlitSections
public import ChiralBand.Joint.DoubleRestrict

@[expose] public section

/-! Label the two sheets over each slit, independently in the two covers
(`labels`). Over each slit the labels identify the two covers (`send`).
Joint/SlitGlue.lean shows that the two identifications agree on the overlap. -/
noncomputable section
namespace Slit
open Topology Set
open scoped Classical unitInterval
variable {B X Y : Type} [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]

variable {p : X → B} {q : Y → B} {A : Atlas B}

structure Labels (A : Atlas B) (p : X → B) where
  a : Pair A p
  b : Pair A p
  apart : ∀ i x, x ∈ A.U i → (a.piece i).s x ≠ (b.piece i).s x

theorem labels [LocallyPathConnectedSpace B] (A : Atlas B) (hp : IsCoveringMap p)
    (two : ∀ b, Nat.card (p ⁻¹' {b}) = 2) : Nonempty (Labels A p) := by
  have := (Nat.card_pos_iff.mp (show 0 < Nat.card (p ⁻¹' {A.o}) by rw [two]; decide)).1
  let x : p ⁻¹' {A.o} := Classical.arbitrary _
  obtain ⟨y,hy,_⟩ := (Nat.card_eq_two_iff' x).mp (two _)
  have hm (i : Bool) : A.o ∈ A.U i := by
    cases i
    · exact (A.inside A.middle).1
    · exact (A.inside A.middle).2
  choose f hf using fun i ↦ sectionExists hp (A.op i) (A.contract i) (hm i) x
  choose g hg using fun i ↦ sectionExists hp (A.op i) (A.contract i) (hm i) y
  refine ⟨⟨⟨f,(hf _).trans (hf _).symm⟩,⟨g,(hg _).trans (hg _).symm⟩,?_⟩⟩
  intro i b hb h
  have := A.contract i
  have hi : IsPreconnected (A.U i) := isPreconnected_iff_preconnectedSpace.mpr inferInstance
  have eq := (f i).extend hp (g i) hi (subset_inter (Subset.refl _) (Subset.refl _)) hb h (hm i)
  exact hy (Subtype.ext ((hg i).symm.trans (eq.symm.trans (hf i))))

omit [TopologicalSpace B] [TopologicalSpace X] in
theorem dichotomy (two : ∀ b, Nat.card (p ⁻¹' {b}) = 2) {x y z : X}
    (h : p y = p x) (h' : p z = p x) (ne : y ≠ z) : x = y ∨ x = z := by
  by_cases e : x = y
  · exact Or.inl e
  let a : p ⁻¹' {p x} := ⟨y,h⟩
  have b : (⟨x,rfl⟩ : p ⁻¹' {p x}) ≠ a := fun t ↦ e (congrArg Subtype.val t)
  have c : (⟨z,h'⟩ : p ⁻¹' {p x}) ≠ a := fun t ↦ ne (congrArg Subtype.val t.symm)
  exact Or.inr (congrArg Subtype.val (((Nat.card_eq_two_iff' a).mp (two _)).unique b c))

variable (P : Labels A p) (Q : Labels A q)
def send (i : Bool) (x : X) : Y :=
  if x = (P.a.piece i).s (p x) then (Q.a.piece i).s (p x) else (Q.b.piece i).s (p x)

theorem send_proj (i : Bool) (x : X) (hx : p x ∈ A.U i) :
    q (send P Q i x) = p x := by
  unfold send
  split
  · exact (Q.a.piece i).pr _ hx
  · exact (Q.b.piece i).pr _ hx

theorem home (two : ∀ b, Nat.card (p ⁻¹' {b}) = 2) (i : Bool) (x : X) (hx : p x ∈ A.U i) :
    send Q P i (send P Q i x) = x := by
  have ha := (P.a.piece i).pr _ hx
  have hb := (P.b.piece i).pr _ hx
  rw [send]
  rw [send_proj P Q i x hx]
  by_cases e : x = (P.a.piece i).s (p x)
  · rw [show send P Q i x = (Q.a.piece i).s (p x) from ite_eq_left e, ite_eq_left rfl]
    exact e.symm
  · rw [show send P Q i x = (Q.b.piece i).s (p x) from ite_eq_right e, ite_eq_right (Q.apart i _ hx).symm]
    exact ((dichotomy two ha hb (P.apart i _ hx)).resolve_left e).symm

theorem continuous_send (hp : IsCoveringMap p) (i : Bool) :
    ContinuousOn (send P Q i) (p ⁻¹' A.U i) := by
  let U := p ⁻¹' A.U i
  let r : ↥U → B := fun x ↦ p x.val
  have hc : Continuous r := hp.continuous.comp continuous_subtypeVal
  have hr : ∀ x : U, r x ∈ A.U i := fun x ↦ x.property
  have hl := (P.a.piece i).c.comp_continuous hc hr
  have he : p ∘ (Subtype.val : U → X) = p ∘ ((P.a.piece i).s ∘ r) :=
    funext fun x ↦ ((P.a.piece i).pr _ (hr x)).symm
  have hop := hp.isLocalHomeomorph.isLocallyInjective.isOpen_eqLocus continuous_subtypeVal hl he
  have hcl := hp.isSeparatedMap.isClosed_eqLocus continuous_subtypeVal hl he
  have ha := (Q.a.piece i).c.comp_continuous hc hr
  have hb := (Q.b.piece i).c.comp_continuous hc hr
  rw [continuousOn_iff_continuous_domRestrict]
  let D : Set ↥U := {z | z.val = (P.a.piece i).s (r z)}
  have h₁ : ContinuousOn (U.domRestrict (send P Q i)) D := ha.continuousOn.congr
    (fun _ hx ↦ ite_eq_left hx)
  have h₂ : ContinuousOn (U.domRestrict (send P Q i)) Dᶜ := hb.continuousOn.congr
    (fun _ hx ↦ ite_eq_right hx)
  have h := h₁.union_of_isOpen h₂ hop hcl.isOpen_compl
  rwa [union_compl_self,continuousOn_univ] at h

end Slit
