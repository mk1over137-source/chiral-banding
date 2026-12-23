-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.FreePlugShellAffine
public import ChiralBand.Joint.CapMeshCoverBounds

@[expose] public section

/-! Homology input for the affine smoothing, using actual pairs of open sets. -/
noncomputable section
namespace FreePlug
open Topology Metric LensTower
open scoped ComplexConjugate
open scoped unitInterval
namespace A2
open Filter

open CapHomology CategoryTheory CategoryTheory.Limits

def makeCommon (p : U × ℂ) : ↥common :=
  ⟨⟨(!₂[p.1.val,(p.2^3 - 1)/p.1.val],p.2),
    fun h => p.1.prop (congrArg (fun f : LensTower.V => f 0) h),
    mul_div_cancel₀ _ (show p.1.val ≠ 0 from p.1.prop)⟩, p.1.prop⟩

theorem makeCommon_cont : Continuous makeCommon := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_subtypeVal.comp continuous_fst
    · change Continuous (fun p : U × ℂ => (p.2^3 - 1) / p.1.val)
      exact Continuous.div (by fun_prop) (by fun_prop) (fun p => p.1.prop)
  · exact continuous_snd

def commonHomeo : ↥common ≃ₜ U × ℂ where
  toFun x := (⟨u x.val,x.prop⟩,z x.val)
  invFun := makeCommon
  continuous_toFun := by unfold u z; fun_prop
  continuous_invFun := makeCommon_cont
  left_inv x := by
    refine Subtype.ext (xeq rfl ?_ rfl)
    change (z x.val ^ 3 - 1) / u x.val = v x.val
    rw [div_eq_iff (show u x.val ≠ 0 from x.prop),mul_comm]
    exact x.val.prop.2.symm
  right_inv _ := rfl

def contractRight (B D : Type) [TopologicalSpace B] [TopologicalSpace D] [ContractibleSpace D] :
    ContinuousMap.HomotopyEquiv (B × D) B :=
  ((ContinuousMap.HomotopyEquiv.refl _).prodCongr
      (ContractibleSpace.hequiv_unit D).some).trans
      (Homeomorph.prodUnique _ Unit).toHomotopyEquiv

def sphereP (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ContinuousMap.HomotopyEquiv (Cuts.puncture (0:E)) (SphereCuts.unit E) := by
  have : ContractibleSpace (Set.Ioi (0 : ℝ)) :=
    (convex_Ioi (0 : ℝ)).contractibleSpace ⟨1, by simp⟩
  exact (homeomorphUnitSphereProd _).toHomotopyEquiv.trans (contractRight _ _)

def punctureC : U ≃ₜ Cuts.puncture (0 : SphereCuts.R 2) := by
  let e := Complex.orthonormalBasisOneI.repr
  exact e.toHomeomorph.subtype (fun x => by
    change x ≠ 0 ↔ e x ≠ 0
    rw [← e.map_zero, e.injective.ne_iff])

theorem commonBound : AtMost ((chains (TopCat.of (↥common))).homology 1) 1 := by
  obtain ⟨a,_,_,h,_⟩ := Mesh.smallSpheres_proved
  let e := ((commonHomeo.toHomotopyEquiv.trans (contractRight _ _)).trans
    punctureC.toHomotopyEquiv).trans (sphereP _)
  exact (circleBound a h).transport (homologyIso e 1)

theorem panelVanishing (r : H) : EndVanishing (chains (TopCat.of (↥(panel r)))) := by
  obtain ⟨_,b,c,_,hb,_,hc,hc'⟩ := Mesh.smallSpheres_proved
  have : Fact (Module.finrank ℝ LensTower.V = 3 + 1) := ⟨LensTower.dimV⟩
  have : Fact (Module.finrank ℝ (SphereCuts.R 3) = 2 + 1) := ⟨by simp [SphereCuts.R]⟩
  have ie := lowEpi 3 c hc'
  have h : EndVanishing (chains (TopCat.of LensTower.S3)) :=
    ⟨smallFirst 3 c (by decide) hc,
      IsZero.of_epi (lowShift 3 c) (smallFirst 2 b (by decide) hb)⟩
  exact HandleCover.ofEquiv ((chart r).toHomotopyEquiv.trans (sphereP _)) h

theorem panels_cover : (panel (label 0) ∪ panel (label 1)) ∪ panel (label 2) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  simp only [Set.mem_union, mem_panel]
  by_cases e : u x = 0
  · have h : z x ^ 3 = 1 := sub_eq_zero.mp (x.prop.2.symm.trans
      (show u x * v x = 0 by rw [e,zero_mul]))
    obtain ⟨r,hr⟩ := cube_lift _ h
    obtain ⟨i,rfl⟩ := label.surjective r
    fin_cases i
    · exact .inl (.inl (.inr hr.symm))
    · exact .inl (.inr (.inr hr.symm))
    · exact .inr (.inr hr.symm)
  · exact .inr (.inl e)

end A2
end FreePlug
