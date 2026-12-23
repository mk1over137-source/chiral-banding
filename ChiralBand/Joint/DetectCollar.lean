-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.DetectCollarLift
public import ChiralBand.Joint.DetectRim

@[expose] public section

/-! A collar of the box rim respecting the outside arcs lifts to a
collar of the marked torus. Each open slice is saturated because the
two lifts of a regular point remain distinct for the whole interval. -/
noncomputable section
namespace DetectBoundary
open Set Topology MatchBoundary
open scoped unitInterval

variable {X D Z : Type} [TopologicalSpace X] [TopologicalSpace D] [TopologicalSpace Z]
  [CompactSpace X] [T2Space D] [T2Space X] [CompactSpace Z]

def Collar (U K : Set D) : Prop :=
  ∃ c : C(↥K × I,D), IsEmbedding c ∧ (∀ z, c (z,0) = z.val) ∧
    (∀ z t, c (z,t) ∈ U ↔ z.val ∈ U) ∧ IsOpen (c '' {z | z.2 < 1})

theorem collar_lift {U K : Set D} {f : C(X,D)} (hu : IsOpen U) (hf : Double f U)
    (j : C(Z,X)) (hj : Function.Injective j) (hm : range (f.comp j) = K)
    (pair : ∀ z, ∃ w ≠ z, cut (f.comp j) U w = cut (f.comp j) U z) (hc : Collar U K) :
    ∃ A : C(Z × I,X), IsEmbedding A ∧ (∀ z, A (z,0) = j z) ∧
      IsOpen (A '' {z | z.2 < 1}) := by
  subst K
  obtain ⟨c,hc,h0,reg,ho⟩ := hc
  let m : C(Z,↥(range (f.comp j))) :=
    ⟨rangeFactorization (f.comp j),(f.comp j).continuous.subtype_mk _⟩
  let a : C(Z × I,D) := ⟨fun p => c (m p.1,p.2),by fun_prop⟩
  obtain ⟨A,hA,hj0⟩ := branched_lift hu hf j a (fun z => h0 (m z)) (fun z => reg (m z))
  have proj (z t) : f (A (z,t)) = c (m z,t) := hA (z,t)
  have inj : Function.Injective A := by
    rintro ⟨z,t⟩ ⟨w,s⟩ h
    have he := hc.injective ((proj z t).symm.trans ((congrArg f h).trans (proj w s)))
    have he' : m z = m w := congrArg Prod.fst he
    have ht : t = s := congrArg Prod.snd he
    subst s
    have hl := separate_lifts hf (⟨fun u => A (z,u),by fun_prop⟩ : C(I,X))
      (⟨fun u => A (w,u),by fun_prop⟩ : C(I,X)) (fun u => by
        change f (A (z,u)) = f (A (w,u))
        rw [proj,proj,he']) (fun u => by
        change f (A (z,u)) ∈ U ↔ f (A (z,0)) ∈ U
        rw [proj,proj,reg,reg]) t h
    change A (z,0) = A (w,0) at hl
    rw [hj0,hj0] at hl
    exact Prod.ext (hj hl) rfl
  refine ⟨A,(A.continuous.isClosedEmbedding inj).isEmbedding,hj0,?_⟩
  have eq : A '' {z | z.2 < 1} = f ⁻¹' (c '' {z | z.2 < 1}) := by
    ext x
    constructor
    · rintro ⟨⟨z,t⟩,ht,rfl⟩
      exact ⟨(m z,t),ht,(proj z t).symm⟩
    · rintro ⟨⟨⟨_,z,rfl⟩,t⟩,ht,hx⟩
      change c (m z,t) = f x at hx
      have hzx := (proj z t).trans hx
      by_cases hr : f x ∈ U
      · have hz : (f.comp j) z ∈ U := (reg (m z) t).mp (hx.symm ▸ hr)
        obtain ⟨w,hw,hwz⟩ := pair ⟨z,hz⟩
        have hm : m w.val = m z := Subtype.ext (congrArg (Subtype.val : ↥U → D) hwz)
        have hwx : f (A (w.val,t)) = f x := by rw [proj,hm,hx]
        let b : f ⁻¹' {f x} := ⟨A (z,t),hzx⟩
        let d : f ⁻¹' {f x} := ⟨A (w.val,t),hwx⟩
        let y : f ⁻¹' {f x} := ⟨x,rfl⟩
        have two : Nat.card (f ⁻¹' {f x}) = 2 :=
          (Nat.card_congr (fibres f U ⟨f x,hr⟩)).symm.trans (hf.two _)
        have hdb : d ≠ b := fun e =>
          hw (Subtype.ext (congrArg Prod.fst (inj (congrArg Subtype.val e))))
        by_cases hy : y = b
        · exact ⟨(z,t),ht,congrArg Subtype.val hy.symm⟩
        · have e := ((Nat.card_eq_two_iff' b).mp two).unique hdb hy
          exact ⟨(w.val,t),ht,congrArg Subtype.val e⟩
      · exact ⟨(z,t),ht,hf.branch _ hr _ _ hzx rfl⟩
  rw [eq]
  exact ho.preimage f.continuous

end DetectBoundary

namespace Chiral.SmoothData
open SphereBand Set Topology MatchBoundary DetectBoundary
open CapHomology (S1)
open scoped unitInterval LensTower

theorem collar_of_base (R : SmoothData)
    (paths : PathConnectedSpace ↥(cut R.left R.exterior ⁻¹' R.regular))
    (localPaths : LocallyPathConnectedSpace ↥(cut R.left R.exterior ⁻¹' R.regular))
    {j : C(S1 × S1, ↥(R.left ⁻¹' R.exterior))}
    (F : Dual.Filling Dual.standard j) (hF : ∀ x, F.i x = x.val)
    (hc : Collar R.regular ((Subtype.val : R.exterior → Space) ⁻¹' R.ball)) :
    ∃ c : C((S1 × S1) × I, ↥(R.left ⁻¹' R.exterior)), IsEmbedding c ∧
      (∀ z, c (z,0) = j z) ∧ IsOpen (c '' {z | z.2 < 1}) := by
  have : CompactSpace ↥(R.left ⁻¹' R.exterior) := isCompact_iff_compactSpace.mp
    (R.closedExterior.preimage R.left.continuous).isCompact
  have hf := restrictDouble R.left _ R.before _ _ R.regularLeft paths localPaths
  refine collar_lift R.openRegular hf j (Dual.torus_injective F) ?_
    (pair_filling _ _ F hF R.before.2.1 _ hf _ rfl) hc
  refine Subset.antisymm ?_ (R.rim_marked F hF _ rfl)
  have hs : R.ballᶜ ⊆ R.exterior := fun x hx =>
    ((show x ∈ R.ball ∪ R.exterior by rw [R.covers]; exact mem_univ _)).resolve_left hx
  rintro _ ⟨z,rfl⟩
  by_contra hn
  exact (outside_interior _ _ F hF z) (interior_maximal hs R.closedBall.isOpen_compl hn)

end Chiral.SmoothData
