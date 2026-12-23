-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.CylinderLift
public import ChiralBand.Joint.PillowArcs

@[expose] public section

/-! For a double cover of the marked ball, a lift on the regular transverse
annulus is enough. Slide along the interval, then extend at the singleton
fibres. The assumption on the annulus is only injectivity, continuity and
the projection identity, with no homeomorphism or gluing supplied. -/
noncomputable section
namespace Pillow
open Topology Set MatchBoundary
open scoped unitInterval

abbrev OpenSolid := ↥(proj ⁻¹' branchᶜ)
abbrev OpenAnnulus := ↥{z : J × Circle | (middle,fold z) ∉ branch}

def cross : C(OpenSolid,OpenAnnulus) :=
  ⟨fun x ↦ ⟨(axes x.val).2,x.property⟩,
    (axes.continuous.comp continuous_subtypeVal).snd.subtype_mk _⟩

def slide (u : I) (v : J) : J :=
  ⟨u.val * v.val,by
    have h := abs_le.mpr v.property
    rw [Set.mem_Icc,← abs_le,abs_mul,abs_of_nonneg u.property.1]
    exact mul_le_one₀ u.property.2 (abs_nonneg _) h⟩

def motion : C(I × OpenSolid, ↥(branchᶜ : Set Ball)) :=
  ⟨fun z ↦ ⟨(slide z.1 (proj z.2.val).1,(proj z.2.val).2),z.2.property⟩,by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact (continuous_subtypeVal.comp continuous_fst).mul
        (continuous_subtypeVal.comp
          (proj.continuous.comp (continuous_subtypeVal.comp continuous_snd)).fst)
    · exact (proj.continuous.comp (continuous_subtypeVal.comp continuous_snd)).snd⟩

theorem motion_start (x : OpenSolid) :
    (motion (0,x)).val = (middle,fold (cross x).val) :=
  Prod.ext (Subtype.ext (zero_mul _)) rfl

theorem motion_end (x : OpenSolid) : motion (1,x) = MatchBoundary.cut proj branchᶜ x :=
  Subtype.ext (Prod.ext (Subtype.ext (one_mul _)) rfl)

variable {Y : Type} [TopologicalSpace Y] (q : C(Y,Ball))

def Slice : Prop :=
  ∃ l : C(OpenAnnulus,Y), Function.Injective l ∧
    ∀ z, q (l z) = (middle,fold z.val)

theorem extendSlice [CompactSpace Y] [T2Space Y] (hs : Slice q)
    (onto' : Function.Surjective q)
    (one : ∀ b ∉ branchᶜ, ∀ a a', q a = b → q a' = b → a = a')
    (cov : IsCoveringMap (MatchBoundary.cut q branchᶜ))
    (two : ∀ b, Nat.card (MatchBoundary.cut q branchᶜ ⁻¹' {b}) = 2) :
    ∃ E : Solid ≃ₜ Y, ∀ x, q (E x) = proj x := by
  obtain ⟨l,hi,hl⟩ := hs
  have hm (x : OpenSolid) : q (l (cross x)) ∈ branchᶜ := by
    rw [hl]
    exact (cross x).property
  let f : C(OpenSolid, ↥(q ⁻¹' branchᶜ)) := ⟨fun x ↦ ⟨l (cross x),hm x⟩,
    (l.continuous.comp cross.continuous).subtype_mk _⟩
  have h₀ (x : OpenSolid) : motion (0,x) = MatchBoundary.cut q branchᶜ (f x) :=
    Subtype.ext ((motion_start x).trans (hl (cross x)).symm)
  have he (x y : OpenSolid) (h : MatchBoundary.cut proj branchᶜ x = MatchBoundary.cut proj branchᶜ y) :
      ∀ t, motion (t,x) = motion (t,y) := by
    intro t
    exact Subtype.ext (congrArg (fun w : Ball ↦ (slide t w.1,w.2))
      (show proj x.val = proj y.val from congrArg Subtype.val h))
  have sep (x y : OpenSolid) (h : MatchBoundary.cut proj branchᶜ x = MatchBoundary.cut proj branchᶜ y)
      (hf : f x = f y) : x = y := by
    have hb : proj x.val = proj y.val := congrArg Subtype.val h
    have hc : cross x = cross y := hi (congrArg Subtype.val hf)
    exact Subtype.ext (axes.injective (Prod.ext (congrArg (Prod.fst : Ball → J) hb) (congrArg Subtype.val hc)))
  obtain ⟨e,ee⟩ := CylinderLift.iso _ _ double.sheets cov double.two two f motion h₀ motion_end he sep
  obtain ⟨E,hE,_⟩ := BranchExtend.extend proj q branchᶜ branch_closed.isOpen_compl onto onto'
    double.branch one e (fun x ↦ congrArg Subtype.val (ee x))
  exact ⟨E,hE⟩

end Pillow
