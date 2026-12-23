-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.OrientPrism

@[expose] public section

/-! Equality with the opposite end class in H₃ of the trace is precisely
the condition for a signed trace chain. Neither a chart nor a geometric
orientation on the trace is assumed. -/
noncomputable section
namespace Chiral.Orient
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CapHomology Pinch Relative DoubleCyl GlueCover
open scoped unitInterval

abbrev H3 (X : Type) [TopologicalSpace X] := (chains (TopCat.of X)).homology 3

variable {L W : Type} [TopologicalSpace L] [TopologicalSpace W]

def seamClass (z : Cn L 3) (hz : bd z = 0) : Q ⟶ H3 L :=
  (chains (TopCat.of L)).liftCycles z 2 (ChainComplex.next_nat_succ 2) hz ≫
    (chains (TopCat.of L)).homologyπ 3

theorem bounds_iff (u : Cn W 3) (hu : bd u = 0) :
    (∃ w : Cn W 4, bd w = u) ↔ seamClass u hu = 0 := by
  let K := chains (TopCat.of W)
  let l := K.liftCycles u 2 (ChainComplex.next_nat_succ 2) hu
  constructor
  · rintro ⟨w,hw⟩
    have h : l = w ≫ K.toCycles 4 3 := by
      unfold l
      erw [← cancel_mono (K.iCycles 3),liftCycles_i,Category.assoc,toCycles_i]
      exact hw.symm
    change l ≫ K.homologyπ 3 = 0
    rw [h,Category.assoc,toCycles_comp_homologyπ,Limits.comp_zero]
  · intro h
    obtain ⟨A,π,hπ,w,hw⟩ :=
      (K.comp_homologyπ_eq_zero_iff_up_to_refinements 4 3 (ChainComplex.prev ℕ 3) l).mp h
    refine ⟨Projective.factorThru (𝟙 Q) π ≫ w,?_⟩
    change (_ ≫ w) ≫ K.d 4 3 = u
    rw [Category.assoc,← toCycles_i,← Category.assoc w,← hw,← Category.assoc,
      ← Category.assoc,Projective.factorThru_comp,Category.id_comp]
    exact liftCycles_i _ _ _ _ _

variable (f : Fin 2 → C(L,W)) (z : Cn L 3) (hz : bd z = 0)

def endSum := send (f 0) z + send (f 1) z

include hz in
theorem endSum_cycle : bd (endSum f z) = 0 := by
  rw [endSum,bd_add,bd_send,bd_send,hz]
  simp [send]

def Opposite : Prop :=
  seamClass z hz ≫ homologyMap (inc (f 0)) 3 =
    -(seamClass z hz ≫ homologyMap (inc (f 1)) 3)

theorem trace_chain_iff : (∃ w : Cn W 4, bd w = endSum f z) ↔ Opposite f z hz := by
  let K := chains (TopCat.of W)
  let l := (chains (TopCat.of L)).liftCycles z 2 (ChainComplex.next_nat_succ 2) hz
  have he : K.liftCycles (endSum f z) 2 (ChainComplex.next_nat_succ 2) (endSum_cycle f z hz) =
      l ≫ cyclesMap (inc (f 0)) 3 + l ≫ cyclesMap (inc (f 1)) 3 := by
    unfold l
    erw [← cancel_mono (K.iCycles 3),liftCycles_i,Preadditive.add_comp,Category.assoc,
      cyclesMap_i,← Category.assoc,liftCycles_i,Category.assoc,cyclesMap_i,← Category.assoc,
      liftCycles_i]
    rfl
  rw [bounds_iff _ (endSum_cycle f z hz),Opposite]
  unfold seamClass
  rw [he,Preadditive.add_comp,Category.assoc,← homologyπ_naturality,← Category.assoc,
    Category.assoc l (cyclesMap (inc (f 1)) 3),← homologyπ_naturality,← Category.assoc,
    add_eq_zero_iff_eq_neg]

theorem push4_const (p : W) (u : H4 L) : push4 (ContinuousMap.const L p) u = 0 := by
  let a := TopCat.ofHom (ContinuousMap.const L ())
  let b := TopCat.ofHom (ContinuousMap.const Unit p)
  have h : IsZero (H4 Unit) :=
    AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      CapHomology.V 4 Q (TopCat.of Unit) (by decide)
  have e : homologyMap (singular.map a) 4 = 0 := h.eq_of_tgt _ _
  change (homologyMap (singular.map (a ≫ b)) 4).hom u = _
  rw [singular.map_comp,homologyMap_comp,e,Limits.zero_comp]
  rfl

end Chiral.Orient
