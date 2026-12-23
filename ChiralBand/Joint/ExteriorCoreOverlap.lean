-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.ExteriorCoreRetract

@[expose] public section

/-! The overlap of the two open pieces is the product of the meridian,
a punctured longitude and an open radial interval. The latter two factors
are contractible. -/

noncomputable section
namespace Dual.Filling
open CapHomology (S1)
open CapHomology.RealHandle LensTower Topology
open CapHomology.Cuts
open scoped unitInterval

variable {X : Type} [TopologicalSpace X] {D : Polar} {j : C(S1 × S1,X)} (F : Filling D j)

open CapHomology.RealHandle.Adjunction (Middle contractMiddle)

abbrev CutAnnulus := (S1 × puncture point) × Middle

def qM : C(CutAnnulus,↥(F.U ∩ F.V)) := by
  refine ⟨fun z => ⟨(F.away ((F.solid_off z.1.1 z.1.2 z.2).mpr z.2.property.1)).val,
    (F.solid_off z.1.1 z.1.2 z.2).mpr z.2.property.1,
    (F.solid_inner z.1.1 z.1.2 z.2).mpr ⟨z.2.property.2,z.1.2.property⟩⟩,?_⟩
  exact ((F.solid.continuous.comp
    ((continuous_fst.fst.prodMk continuous_fst.snd.subtypeVal).prodMk
      continuous_snd.subtypeVal)).subtype_mk _).subtype_mk _

theorem quotientM [CompactSpace X] : IsQuotientMap F.qM := by
  refine partQuotient F.quotientGlue (intoLens (F.U ∩ F.V))
    (intoLens_inj (F.U ∩ F.V)) F.qM.continuous
    (Sum.inr ∘ Prod.map (Prod.map id Subtype.val) Subtype.val)
    (isOpenMap_inr.comp ((IsOpenMap.id.prodMap
      isClosed_singleton.isOpen_compl.isOpenMap_subtypeVal).prodMap
      isOpen_Ioo.isOpenMap_subtypeVal)) (fun _ => rfl) ?_
  rintro (x|⟨⟨s,t⟩,r⟩) y he
  · exact (y.property.2.1 ⟨x,he⟩).elim
  · change F.solid ((s,t),r) = y.val.val at he
    have hu : y.val.val ∉ Set.range F.core := y.property.1
    have hv : y.val.val ∈ ((Set.range F.i)ᶜ ∩ (Set.range F.slice)ᶜ) := y.property.2
    rw [← he,F.solid_off] at hu
    rw [← he,F.solid_inner] at hv
    exact ⟨((s,⟨t,hv.2⟩),⟨r,hu,hv.1⟩),rfl⟩

theorem injectiveM : Function.Injective F.qM := by
  rintro ⟨⟨s,t⟩,r⟩ ⟨⟨a,b⟩,u⟩ h
  obtain ⟨⟨hr,hs⟩,ht⟩ := (F.solid_eq s t a b r u).mp
    (congrArg (intoLens (F.U ∩ F.V)) h)
  exact Prod.ext (Prod.ext (hs.resolve_left (ne_of_gt r.property.1)) (Subtype.ext ht))
    (Subtype.ext hr)

variable [CompactSpace X]

def annulus : CutAnnulus ≃ₜ ↥(F.U ∩ F.V) :=
  (Equiv.ofBijective F.qM ⟨F.injectiveM,F.quotientM.surjective⟩).toHomeomorphOfContinuousOpen
    F.qM.continuous (F.quotientM.isCoinducing.isOpenMap_of_injective F.injectiveM)

def overlapEquiv : ContinuousMap.HomotopyEquiv ↥(F.U ∩ F.V) S1 := by
  letI : Fact (Module.finrank ℝ (CapHomology.SphereCuts.R 2) = 1 + 1) :=
    ⟨by simp [CapHomology.SphereCuts.R]⟩
  letI := (CapHomology.SphereCuts.chart 1 point).contractibleSpace
  letI := contractMiddle
  exact (F.annulus.symm.toHomotopyEquiv.trans forget).trans forget

end Dual.Filling
