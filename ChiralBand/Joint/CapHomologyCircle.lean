-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.CapHomologyExcision
public import ChiralBand.Joint.CapCore

@[expose] public section

noncomputable section
namespace CapHomology
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology
open Cuts SphereCuts

theorem euler {A B C D : V} (u : A ⟶ B) (v : B ⟶ C) (w : C ⟶ D)
    [Mono u] [Epi w] [Module.Finite ℚ B] [Module.Finite ℚ C]
    (h : u ≫ v = 0) (k : v ≫ w = 0)
    (ex : (ShortComplex.mk _ _ h).Exact) (ex' : (ShortComplex.mk _ _ k).Exact) :
    Module.finrank ℚ A + Module.finrank ℚ C =
      Module.finrank ℚ B + Module.finrank ℚ D := by
  have e : LinearMap.range u.hom = LinearMap.ker v.hom :=
    (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp ex
  have e' : LinearMap.range v.hom = LinearMap.ker w.hom :=
    (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp ex'
  have a := (LinearEquiv.ofInjective u.hom ((ModuleCat.mono_iff_injective _).mp
    (inferInstanceAs (Mono u)))).finrank_eq
  rw [e] at a
  have b := v.hom.finrank_range_add_finrank_ker
  have c := w.hom.finrank_range_add_finrank_ker
  rw [e'] at b
  rw [LinearMap.range_eq_top.mpr ((ModuleCat.epi_iff_surjective _).mp (inferInstanceAs (Epi w))),
    finrank_top] at c
  omega

def zeroIso (A : TopCat.{0}) [PathConnectedSpace A] : (chains A).homology 0 ≅ Q :=
  by
    let e := asIso (A.singularHomology₀ε Q)
    exact e

def zeroSum (A B : TopCat.{0}) [PathConnectedSpace A] [PathConnectedSpace B] :
    (chains A ⊞ chains B).homology 0 ≅ ModuleCat.of ℚ (ℚ × ℚ) := by
  have := preservesBinaryBiproducts_of_preservesBiproducts (homologyFunctor V (.down ℕ) 0)
  exact (homologyFunctor V (.down ℕ) 0).mapBiprod (chains A) (chains B) ≪≫
    biprod.mapIso (zeroIso A) (zeroIso B) ≪≫ ModuleCat.biprodIsoProd _ _

theorem euler_one {S : ShortComplex Chain} (s : S.ShortExact)
    (z : IsZero (S.X₂.homology 1))
    (b : S.X₁.homology 0 ≅ ModuleCat.of ℚ (ℚ × ℚ))
    (c : S.X₂.homology 0 ≅ ModuleCat.of ℚ (ℚ × ℚ))
    (d : S.X₃.homology 0 ≅ Q) :
    Module.finrank ℚ (S.X₃.homology 1) = 1 := by
  have := s.epi_g
  have := s.mono_δ 1 0 rfl z
  have := epi_homologyMap_of_epi_of_not_rel S.g 0 (by intro j; simp)
  have := Module.Finite.equiv b.toLinearEquiv.symm
  have := Module.Finite.equiv c.toLinearEquiv.symm
  have eq := euler (s.δ 1 0 rfl) (homologyMap S.f 0) (homologyMap S.g 0)
    (s.δ_comp 1 0 rfl) _ (s.homology_exact₁ 1 0 rfl) (s.homology_exact₂ 0)
  rw [b.toLinearEquiv.finrank_eq, c.toLinearEquiv.finrank_eq, d.toLinearEquiv.finrank_eq] at eq
  have : Module.finrank ℚ Q = 1 := Module.finrank_self ℚ
  omega

abbrev ZeroSphere := SphereCuts.unit ℝ

theorem card_two : Nat.card ZeroSphere = 2 := by
  change Set.ncard (Metric.sphere (0 : ℝ) 1) = 2
  rw [Real.sphere_eq_pair _ (by norm_num)]
  exact Set.ncard_pair (by norm_num)

def zeroSphereIso : (chains (TopCat.of ZeroSphere)).homology 0 ≅ ModuleCat.of ℚ (ℚ × ℚ) := by
  have : Finite ZeroSphere := Nat.finite_of_card_ne_zero (by rw [card_two]; decide)
  let := Fintype.ofFinite ZeroSphere
  have hcard : Fintype.card ZeroSphere = 2 := (Nat.card_eq_fintype_card.symm.trans card_two)
  have : TotallyDisconnectedSpace (TopCat.of ZeroSphere) :=
    inferInstanceAs (TotallyDisconnectedSpace ZeroSphere)
  let e := singularHomologyFunctorZeroOfTotallyDisconnectedSpace V Q (TopCat.of ZeroSphere)
  let f := biproduct.isoCoproduct (fun _ : ZeroSphere => Q)
  let g := ModuleCat.biproductIsoPi (fun _ : ZeroSphere => Q)
  let h := LinearEquiv.ofFinrankEq (R := ℚ) (ZeroSphere → ℚ) (ℚ × ℚ)
    (by simp [Module.finrank_prod, hcard])
  exact e ≪≫ f.symm ≪≫ g ≪≫ h.toModuleIso

def punctureReal : puncture (0 : R 1) ≃ₜ puncture (0 : ℝ) := by
  let e : R 1 ≃ₜ ℝ := (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans
    (Homeomorph.funUnique (Fin 1) ℝ)
  exact e.subtype (fun x => by
    change x ≠ 0 ↔ e x ≠ 0
    exact (e.injective.ne_iff (x := x) (y := 0)).symm)

def punctureToZeroSphere : ContinuousMap.HomotopyEquiv (puncture (0 : R 1)) ZeroSphere := by
  have : ContractibleSpace (Set.Ioi (0 : ℝ)) :=
    (convex_Ioi (0 : ℝ)).contractibleSpace ⟨1, by simp⟩
  exact (punctureReal.trans (homeomorphUnitSphereProd _)).toHomotopyEquiv.trans
    (((ContinuousMap.HomotopyEquiv.refl _).prodCongr
      (ContractibleSpace.hequiv_unit (Set.Ioi (0 : ℝ))).some).trans
      (Homeomorph.prodUnique _ Unit).toHomotopyEquiv)

abbrev S1 := SphereCuts.unit (R 2)
abbrev S2 := SphereCuts.unit (R 3)

/-- Identify the actual homology of a disk cap with that of the round sphere.
This part uses the strong deformation retraction and the core homeomorphism,
and needs no excision. -/
def capSphereIso (n k : ℕ) :
    (chains (TopCat.of (DiskCaps.Cap n))).homology k ≅ (chains (TopCat.of S2)).homology k :=
  homologyIso ((retraction n).trans (DiskCaps.coreSphere n).symm.toHomotopyEquiv) k

end CapHomology
