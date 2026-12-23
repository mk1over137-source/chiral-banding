-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.CylinderOpen

@[expose] public section

noncomputable section
namespace DoubleCyl
open Topology Set
open scoped unitInterval
variable {L W A : Type} [TopologicalSpace L] [TopologicalSpace W] [TopologicalSpace A]
    (f : C(L,W)) (g : C(L,A))

def rawU (x : ↥(U f g)) : W := by
  rcases x with ⟨x,h⟩
  change W ⊕ A ⊕ (L × J) at x
  rcases x with w|a|⟨l,t⟩
  · exact w
  · exact False.elim (right_not_mem f g a h)
  · exact f l

theorem rawU_mid (z : L × I) (h : mid f g z ∈ U f g) :
    rawU f g ⟨mid f g z,h⟩ = f z.1 := by
  rcases z with ⟨l,t⟩
  by_cases h₀ : t = 0
  · subst t
    simp only [mid_zero]
    rfl
  have h₁ : t ≠ 1 := (mid_mem_U f g _).mp h
  simp only [mid, dite_eq_right h₀, dite_eq_right h₁]
  rfl

def rU : C(↥(U f g),W) := ⟨rawU f g,by
  apply continuous_part f g (openU f g)
  · exact continuous_subtypeVal
  · have : IsEmpty (↥(right f g ⁻¹' U f g)) := ⟨fun x => right_not_mem f g x.val x.prop⟩
    exact continuous_of_const fun x => isEmptyElim x
  · refine (f.continuous.comp (continuous_fst.comp continuous_subtypeVal)).congr ?_
    intro z
    exact (rawU_mid f g z.val z.prop).symm⟩

@[simp] theorem rU_left (x : W) (h : left f g x ∈ U f g) :
    rU f g ⟨left f g x,h⟩ = x := rfl
@[simp] theorem rU_mid (z : L × I) (h : mid f g z ∈ U f g) :
    rU f g ⟨mid f g z,h⟩ = f z.1 := rawU_mid f g z h

def sectionU : C(W,↥(U f g)) :=
  ⟨fun x => ⟨left f g x,left_mem f g x⟩,(left_cont f g).subtype_mk _⟩

def rawV (x : ↥(V f g)) : A := by
  rcases x with ⟨x,h⟩
  change W ⊕ A ⊕ (L × J) at x
  rcases x with w|a|⟨l,t⟩
  · exact False.elim (left_not_mem f g w h)
  · exact a
  · exact g l

theorem rawV_mid (z : L × I) (h : mid f g z ∈ V f g) :
    rawV f g ⟨mid f g z,h⟩ = g z.1 := by
  rcases z with ⟨l,t⟩
  by_cases h₀ : t = 1
  · subst t
    simp only [mid_one]
    rfl
  have h₁ : t ≠ 0 := (mid_mem_V f g _).mp h
  simp only [mid, dite_eq_right h₀, dite_eq_right h₁]
  rfl

def rV : C(↥(V f g),A) := ⟨rawV f g,by
  apply continuous_part f g (openV f g)
  · have : IsEmpty (↥(left f g ⁻¹' V f g)) := ⟨fun x => left_not_mem f g x.val x.prop⟩
    exact continuous_of_const fun x => isEmptyElim x
  · exact continuous_subtypeVal
  · refine (g.continuous.comp (continuous_fst.comp continuous_subtypeVal)).congr ?_
    intro z
    exact (rawV_mid f g z.val z.prop).symm⟩

@[simp] theorem rV_right (x : A) (h : right f g x ∈ V f g) :
    rV f g ⟨right f g x,h⟩ = x := rfl
@[simp] theorem rV_mid (z : L × I) (h : mid f g z ∈ V f g) :
    rV f g ⟨mid f g z,h⟩ = g z.1 := rawV_mid f g z h

def sectionV : C(A,↥(V f g)) :=
  ⟨fun x => ⟨right f g x,right_mem f g x⟩,(right_cont f g).subtype_mk _⟩

end DoubleCyl
