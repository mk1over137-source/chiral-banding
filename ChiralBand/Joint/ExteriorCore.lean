-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.DualData

@[expose] public section

/-! Removing one core point from a marked filling. The first open set omits
the entire core. The second is the interior of the filling torus cut along
the meridional disk through that point. -/

noncomputable section
namespace Dual.Filling
open CapHomology (S1)
open CapHomology.RealHandle LensTower Topology
open CapHomology.Cuts
open scoped unitInterval

variable {X : Type} [TopologicalSpace X] {D : Polar} {j : C(S1 × S1,X)} (F : Filling D j)

def solid : C((S1 × S1) × I,L9) :=
  ⟨fun z => F.a ((0,D.q (z.1.1,z.2)),z.1.2),by fun_prop⟩

theorem solid_eq (s t s' t' : S1) (r r' : I) :
    F.solid ((s,t),r) = F.solid ((s',t'),r') ↔
    (r = r' ∧ (r = 0 ∨ s = s')) ∧ t = t' := by
  change F.a ((0,D.q (s,r)),t) = F.a ((0,D.q (s',r')),t') ↔ _
  rw [F.emb.injective.eq_iff]
  simp only [Prod.mk.injEq,true_and,D.eq]

def glue : C(X ⊕ ((S1 × S1) × I),L9) :=
  ⟨_, F.i.continuous.sumElim F.solid.continuous⟩

theorem quotientGlue [CompactSpace X] : IsQuotientMap F.glue := by
  apply F.glue.continuous.isClosedMap.isQuotientMap F.glue.continuous
  intro y
  rcases F.cover y with ⟨x,rfl⟩ | ⟨⟨⟨k,d⟩,t⟩,rfl⟩
  · exact ⟨.inl x,rfl⟩
  · obtain ⟨⟨s,r⟩,rfl⟩ := D.onto d
    rw [show k = 0 from Subsingleton.elim _ _]
    exact ⟨.inr ((s,t),r),rfl⟩

def core : C(S1,L9) := ⟨fun t => F.solid ((point,t),0),by fun_prop⟩

def slice : C(Disk,L9) := ⟨fun d => F.a ((0,d),point),by fun_prop⟩

def p : L9 := F.core point

def U : Set (puncture F.p) := Subtype.val ⁻¹' (Set.range F.core)ᶜ
def V : Set (puncture F.p) := Subtype.val ⁻¹' ((Set.range F.i)ᶜ ∩ (Set.range F.slice)ᶜ)

theorem openU : IsOpen F.U :=
  (isCompact_range F.core.continuous).isClosed.isOpen_compl.preimage continuous_subtypeVal

theorem openV [CompactSpace X] : IsOpen F.V :=
  ((isCompact_range F.i.continuous).isClosed.isOpen_compl.inter
    (isCompact_range F.slice.continuous).isClosed.isOpen_compl).preimage continuous_subtypeVal

theorem exterior_off (x : X) : F.i x ∉ Set.range F.core := by
  rintro ⟨t,h⟩
  exact zero_ne_one ((F.seam x point t 0).mp h.symm).2

theorem solid_off (s t : S1) (r : I) :
    F.solid ((s,t),r) ∉ Set.range F.core ↔ 0 < r := by
  constructor
  · intro h
    apply lt_of_le_of_ne (show (0 : I) ≤ r from unitInterval.nonneg r)
    intro hr
    exact h ⟨t,(F.solid_eq point t s t 0 r).mpr ⟨⟨hr,Or.inl rfl⟩,rfl⟩⟩
  · rintro hr ⟨u,h⟩
    exact hr.ne ((F.solid_eq point u s t 0 r).mp h).1.1

theorem solid_inner (s t : S1) (r : I) :
    F.solid ((s,t),r) ∈ ((Set.range F.i)ᶜ ∩ (Set.range F.slice)ᶜ) ↔
    r < 1 ∧ t ≠ point := by
  constructor
  · rintro ⟨h,k⟩
    constructor
    · apply lt_of_le_of_ne (show r ≤ (1 : I) from unitInterval.le_one r)
      intro hr
      exact h ⟨j (s,t),(F.seam _ s t r).mpr ⟨rfl,hr⟩⟩
    · rintro rfl
      exact k ⟨D.q (s,r),rfl⟩
  · rintro ⟨hr,ht⟩
    constructor
    · rintro ⟨x,h⟩
      exact hr.ne ((F.seam x s t r).mp h).2
    · rintro ⟨d,h⟩
      exact ht (congrArg Prod.snd (F.emb.injective h.symm))

theorem union : F.U ∪ F.V = Set.univ := by
  ext y
  refine iff_true_intro ?_
  by_cases h : y.val ∈ Set.range F.core
  · obtain ⟨t,he⟩ := h
    right
    change y.val ∈ ((Set.range F.i)ᶜ ∩ (Set.range F.slice)ᶜ)
    rw [← he]
    exact (F.solid_inner point t 0).mpr ⟨zero_lt_one,fun ht =>
      y.property (he.symm.trans (congrArg F.core ht))⟩
  · exact Or.inl h

end Dual.Filling
