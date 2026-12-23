-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.ExteriorCore

@[expose] public section

/-! Retract the core complement onto the exterior by sending every positive
radius to the seam. Work directly over the punctured lens space. -/

noncomputable section
namespace Dual.Filling
open CapHomology (S1)
open CapHomology.RealHandle LensTower Topology
open CapHomology.Cuts
open scoped unitInterval

variable {X : Type} [TopologicalSpace X] {D : Polar} {j : C(S1 × S1,X)} (F : Filling D j)

/-- Restrict a quotient presentation to a continuously injected subspace
whose full inverse image has an open parametrization. -/
theorem partQuotient {A B C' T : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C'] [TopologicalSpace T] {f : A → B} (hf : IsQuotientMap f)
    (i : C(T,B)) (hi : Function.Injective i) {q : C' → T} (hc : Continuous q)
    (k : C' → A) (hk : IsOpenMap k) (comm : ∀ z, f (k z) = i (q z))
    (full : ∀ x y, f x = i y → ∃ z, k z = x) : IsQuotientMap q := by
  constructor
  · refine .of_isOpen_preimage_iff_isOpen fun s => ⟨fun hs => ?_, fun hs => hs.preimage hc⟩
    have eq : f ⁻¹' (i '' s) = k '' (q ⁻¹' s) := by
      ext x
      constructor
      · rintro ⟨y,hy,he⟩
        obtain ⟨z,rfl⟩ := full x y he.symm
        have h : q z = y := hi ((comm z).symm.trans he.symm)
        exact ⟨z,show q z ∈ s from h.symm ▸ hy, rfl⟩
      · rintro ⟨z,hz,rfl⟩
        exact ⟨q z,hz,(comm z).symm⟩
    have ho := hf.isCoinducing.isOpen_preimage.mp (eq.symm ▸ hk _ hs :
      IsOpen (f ⁻¹' (i '' s)))
    simpa only [Set.preimage_image_eq _ hi] using ho.preimage i.continuous
  · intro y
    obtain ⟨x,hx⟩ := hf.surjective (i y)
    obtain ⟨z,rfl⟩ := full x y hx
    exact ⟨z,hi ((comm z).symm.trans hx)⟩

def intoLens {p : L9} (S : Set (puncture p)) : C(↥S,L9) :=
  ⟨fun z => z.val.val, continuous_subtypeVal.comp continuous_subtypeVal⟩

theorem intoLens_inj {p : L9} (S : Set (puncture p)) : Function.Injective (intoLens S) :=
  fun _ _ h => Subtype.ext (Subtype.ext h)

def away {x : L9} (h : x ∉ Set.range F.core) : ↥F.U :=
  ⟨⟨x,fun he => h ⟨point,Eq.symm he⟩⟩,h⟩

def base : C(X,↥F.U) :=
  ⟨fun x => F.away (F.exterior_off x), (F.i.continuous.subtype_mk _).subtype_mk _⟩

open CapHomology.RealHandle.Adjunction (Pos)

def shell : C((S1 × S1) × Pos,↥F.U) :=
  ⟨fun z => F.away ((F.solid_off z.1.1 z.1.2 z.2).mpr z.2.property),
    ((F.solid.continuous.comp
      (continuous_fst.prodMk continuous_snd.subtypeVal)).subtype_mk _).subtype_mk _⟩

def qU : C(X ⊕ ((S1 × S1) × Pos),↥F.U) :=
  ⟨_,F.base.continuous.sumElim F.shell.continuous⟩

theorem quotientU [CompactSpace X] : IsQuotientMap F.qU := by
  refine partQuotient F.quotientGlue (intoLens F.U) (intoLens_inj F.U) F.qU.continuous
    (Sum.map id (Prod.map id Subtype.val))
    (IsOpenMap.id.sumMap (IsOpenMap.id.prodMap isOpen_Ioi.isOpenMap_subtypeVal))
    (by rintro (x|x) <;> rfl) ?_
  rintro (x|⟨⟨s,t⟩,r⟩) y he
  · exact ⟨.inl x,rfl⟩
  · have h : F.solid ((s,t),r) ∉ Set.range F.core := by
      change F.glue (.inr ((s,t),r)) ∉ Set.range F.core
      rw [he]
      exact y.property
    exact ⟨.inr ((s,t),⟨r,(F.solid_off s t r).mp h⟩),rfl⟩

def preBack (j : C(S1 × S1,X)) : C(X ⊕ ((S1 × S1) × Pos),X) :=
  ⟨_,continuous_id.sumElim (j.continuous.comp continuous_fst)⟩

theorem factors : Function.FactorsThrough (preBack j) F.qU := by
  rintro (x|⟨⟨s,t⟩,r⟩) (y|⟨⟨a,b⟩,u⟩) h
  · exact F.inj (congrArg (intoLens F.U) h)
  · exact ((F.seam x a b u).mp (congrArg (intoLens F.U) h)).1
  · exact ((F.seam y s t r).mp (congrArg (intoLens F.U) h.symm)).1.symm
  · obtain ⟨⟨_,hs⟩,ht⟩ := (F.solid_eq s t a b r u).mp (congrArg (intoLens F.U) h)
    exact congrArg j (Prod.ext (hs.resolve_left (ne_of_gt r.property)) ht)

variable [CompactSpace X]

def back : C(↥F.U,X) := F.quotientU.lift (preBack j) F.factors

theorem back_base (x : X) : F.back (F.base x) = x :=
  lift_apply F.quotientU (preBack j) F.factors (.inl x)

theorem back_shell (z : S1 × S1) (r : Pos) : F.back (F.shell (z,r)) = j z :=
  lift_apply F.quotientU (preBack j) F.factors (.inr (z,r))

end Dual.Filling
