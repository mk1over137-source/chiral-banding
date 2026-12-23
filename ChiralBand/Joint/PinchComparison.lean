-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PinchMono

@[expose] public section

/-! The chain pushout for a two-set open cover computes ordinary
rational singular homology in every degree. -/
noncomputable section
namespace CapHomology.OpenCover
open CategoryTheory CategoryTheory.Limits HomologicalComplex Mesh.Radial

variable {X : Type} [TopologicalSpace X] (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
  (cov : U ∪ V = Set.univ)

include hU hV cov in
theorem epi_all (n : ℕ) : Epi (homologyMap (comparison U V) n) := by
  let A := small U V
  let B := chains (TopCat.of X)
  let f := comparison U V
  have hn : (ComplexShape.down ℕ).next n = n-1 := by
    cases n with
    | zero => exact ChainComplex.next_nat_zero
    | succ k => exact ChainComplex.next_nat_succ k
  apply (ModuleCat.epi_iff_surjective _).mpr
  intro a
  let e : Q ⟶ B.homology n := ModuleCat.ofHom ((LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight a)
  let z := Projective.factorThru e (B.homologyπ n)
  have ze : z ≫ B.homologyπ n = e := Projective.factorThru_comp e _
  have hz : (z ≫ B.iCycles n) ≫ B.d n (n-1) = 0 := by
    rw [Category.assoc,iCycles_d,Limits.comp_zero]
  obtain ⟨u,v,p,hp⟩ := Mesh.Radial.split U V n hU hV cov (z ≫ B.iCycles n) hz
  let i := singular.map (left U V)
  let j := singular.map (right U V)
  let x := u ≫ (pushout.inl i j).f n + v ≫ (pushout.inr i j).f n
  have hx : x ≫ f.f n = p ≫ B.d (n+1) n + z ≫ B.iCycles n := by
    unfold x f
    rw [Preadditive.add_comp,Category.assoc,Category.assoc,← comp_f,← comp_f,
      comparison,pushout.inl_desc,pushout.inr_desc]
    exact sub_eq_iff_eq_add.mp hp
  have sx : x ≫ A.d n (n-1) = 0 := by
    have : Mono (f.f (n-1)) := mono_comparison _ _ _
    rw [← cancel_mono (f.f (n-1)),Category.assoc,← f.comm,← Category.assoc,hx,
      Preadditive.add_comp,hz,Category.assoc,d_comp_d,Limits.comp_zero,Limits.zero_comp,add_zero]
  let y := A.liftCycles x (n-1) hn sx
  have ey : y ≫ cyclesMap f n = p ≫ B.toCycles (n+1) n + z := by
    unfold y
    rw [← cancel_mono (B.iCycles n),Category.assoc,cyclesMap_i,← Category.assoc,liftCycles_i,
      hx,Preadditive.add_comp,Category.assoc,toCycles_i]
  have hy : (y ≫ A.homologyπ n) ≫ homologyMap f n = e := by
    rw [Category.assoc,homologyπ_naturality,← Category.assoc,ey,Preadditive.add_comp,
      Category.assoc,toCycles_comp_homologyπ,Limits.comp_zero,zero_add,ze]
  refine ⟨(y ≫ A.homologyπ n) (1 : ℚ),?_⟩
  exact (ConcreteCategory.congr_hom hy (1 : ℚ)).trans (one_smul _ a)

include hU hV cov in
theorem quasi_comparison : QuasiIso (comparison U V) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have := mono_all U V n hU hV cov
  have := epi_all U V hU hV cov n
  exact isIso_of_mono_of_epi _

end CapHomology.OpenCover
