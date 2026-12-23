-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.GlueCoverRestriction
public import ChiralBand.Joint.CylinderHaus

@[expose] public section

/-! Gluing finite covers on two compatible ends of a double mapping cylinder. -/
noncomputable section
namespace GlueCover
open Topology DoubleCyl

variable {L W L' W' : Type} [TopologicalSpace L] [TopologicalSpace W]
    [TopologicalSpace L'] [TopologicalSpace W']
variable {A A' : Type} [TopologicalSpace A] [TopologicalSpace A']
    {f' : C(L',W')} {f : C(L,W)} {q : C(L',L)} {p : C(W',W)}
    {g' : C(L',A')} {g : C(L,A)} {r : C(A',A)}
    (h : Cartesian f' f q p) (k : Cartesian g' g q r)

theorem cover [CompactSpace L'] [CompactSpace W'] [CompactSpace A'] [T2Space W']
    [T2Space A'] [T2Space L] [T2Space W] [T2Space A]
    (hp : IsCoveringMap p) (hr : IsCoveringMap r) : IsCoveringMap (project h k) := by
  intro x
  have hx : x ∈ U f g ∪ V f g := by rw [DoubleCyl.union]; exact Set.mem_univ _
  rcases hx with hx|hx
  · exact coverOn (cartU h k) (openU f g) hp x hx
  · exact coverOn (cartV h k) (openV f g) hr x hx

theorem degree_general (n : ℕ) (dp : ∀ y, Nat.card (p ⁻¹' {y}) = n)
    (dr : ∀ y, Nat.card (r ⁻¹' {y}) = n) (x : D f g) :
    Nat.card (project h k ⁻¹' {x}) = n := by
  have hx : x ∈ U f g ∪ V f g := by rw [DoubleCyl.union]; exact Set.mem_univ _
  rcases hx with hx|hx
  · exact degreeOn (cartU h k) n dp x hx
  · exact degreeOn (cartV h k) n dr x hx

theorem degree (dp : ∀ y, Nat.card (p ⁻¹' {y}) = 3)
    (dr : ∀ y, Nat.card (r ⁻¹' {y}) = 3) (x : D f g) :
    Nat.card (project h k ⁻¹' {x}) = 3 := degree_general h k 3 dp dr x

end GlueCover
