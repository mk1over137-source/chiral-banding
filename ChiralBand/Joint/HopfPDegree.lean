-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.HopfPCone
public import ChiralBand.Joint.LowerChain
public import ChiralBand.Joint.ShellVanishOpen

@[expose] public section

/-! The retraction picks just the third seam in degree three.
The Hopf map into the line thus gives the same signed attachment for
a diagonal sum of the original sphere classes. -/
noncomputable section
namespace Chiral.Pinch.Hopf
open FreePlug FreePlug.Surfaces LensTower Proj
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology
open Relative Orient Detect

def leg (i : Fin 3) : C(S3,Seams) :=
  ⟨fun x => (i,x),continuous_const.prodMk continuous_id⟩

def axis : C(ℂ,A2.P) :=
  ⟨fun z => ⟨!₂[2,z],fun h =>
    (by norm_num : (2 : ℂ) ≠ 0) (congrArg (fun v : LensTower.V => v 0) h)⟩,by
    apply Continuous.subtype_mk
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop⟩

theorem leg_zero (x : H3 S3) (j : Fin 3) (ne : j ≠ 2) :
    pushThree bound (pushThree (leg j) x) = 0 := by
  have fact : ∃ (u : C(S3,ℂ)) (v : C(ℂ,A2.P)), bound.comp (leg j) =
      Detect.back.comp (v.comp u) := by
    fin_cases j
    · refine ⟨Detect.coord,axis,ContinuousMap.ext fun t => ?_⟩
      exact congrArg Detect.back (show facePair 0 t = axis (Detect.coord t)
        from Subtype.ext (A2.veq rfl rfl))
    · refine ⟨⟨fun y => y.val 1,by fun_prop⟩,Detect.line 2 (by norm_num),
        ContinuousMap.ext fun t => ?_⟩
      exact congrArg Detect.back (show facePair 1 t = Detect.line 2 (by norm_num) (t.val 1)
        from Subtype.ext (A2.veq rfl rfl))
    · exact (ne rfl).elim
  obtain ⟨u,v,h⟩ := fact
  rw [push_comp,h,← push_comp,← push_comp]
  have e : pushThree u x = 0 := by
    have h : homologyMap (inc u) 3 = 0 := (contractibleHomology ℂ 3 (by decide)).eq_of_tgt _ _
    rw [pushThree,h]
    rfl
  rw [e,map_zero,map_zero]

theorem sum_degree (x : H3 S3) :
    pushThree bound (∑ i, pushThree (leg i) x) = x := by
  rw [map_sum,Finset.sum_eq_single 2]
  · rw [push_comp,show bound.comp (leg 2) = ContinuousMap.id S3 from
      ContinuousMap.ext bound_two]
    have e : TopCat.ofHom (ContinuousMap.id S3) = 𝟙 _ := rfl
    unfold pushThree inc
    rw [e,singular.map_id,homologyMap_id]
    rfl
  · exact fun j _ ne => leg_zero x j ne
  · simp

theorem line_high (n : ℕ) (hn : n ≠ 0) :
    IsZero ((chains (TopCat.of ↥Proj.line)).homology (n+2)) := by
  have a (b : Bool) : IsZero ((chains (TopCat.of ↥(Proj.left b))).homology (n+2)) :=
    (contractibleHomology ℂ (n+2) (by omega)).of_iso
      (homologyIso (affine b).symm.toHomotopyEquiv _)
  let e := Proj.overlap.symm.toHomotopyEquiv.trans
    (A2.punctureC.toHomotopyEquiv.trans (A2.sphereP _))
  exact A2.zero_open_cover _ _ (left_open false) (left_open true) windows (n+1)
    (a false) (a true) ((circle_high n hn).of_iso (homologyIso e (n+1)))

theorem line_three : IsZero (H3 ↥Proj.line) := line_high 1 one_ne_zero
theorem line_four : IsZero (H4 ↥Proj.line) := line_high 2 (by decide)

theorem hopf_chain (z : Cn S3 3) (hz : bd z = 0) :
    ∃ t : Cn ↥Proj.line 4, bd t = send hopf z := by
  have he : bd (send hopf z) = 0 := by rw [bd_send,hz]; simp [send]
  exact (bounds_iff _ he).mpr (line_three.eq_of_tgt _ _)

end Chiral.Pinch.Hopf
