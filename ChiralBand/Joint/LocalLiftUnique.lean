-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.LocalLiftExact

@[expose] public section

/-! A seam class determines the closed sector linearly when the cap
has vanishing fourth homology. All operations here use rational chains. -/
noncomputable section
namespace Chiral.LocalLift
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CapHomology Pinch Relative Orient DoubleCyl
open scoped unitInterval

variable {L A : Type} [TopologicalSpace L] [TopologicalSpace A] (g : C(L,A))
  (z : Cn L 3) (hz : bd z = 0) (t : Cn A 4) (ht : bd t = send g z)
  (z' : Cn L 3) (hz' : bd z' = 0) (t' : Cn A 4) (ht' : bd t' = send g z')

theorem seam_sub (h : bd (z-z') = 0) :
    seamClass (z-z') h = seamClass z hz - seamClass z' hz' := by
  let K := chains (TopCat.of L)
  let l (v : Cn L 3) (hv : bd v = 0) := K.liftCycles v 2 (ChainComplex.next_nat_succ 2) hv
  have e : l (z-z') h = l z hz - l z' hz' := by
    unfold l
    erw [← cancel_mono (K.iCycles 3),Preadditive.sub_comp,liftCycles_i,liftCycles_i,liftCycles_i]
  change l (z-z') h ≫ _ = _
  rw [e,Preadditive.sub_comp]
  rfl

theorem sector_sub : sector g (z-z') (t-t') = sector g z t - sector g z' t' := by
  have e : collar (z-z') = collar z - collar z' := Preadditive.sub_comp _ _ _
  simp only [sector,e,send_sub]
  abel

theorem sector_eq (a : IsZero (H4 A)) (e : seamClass z hz = seamClass z' hz') :
    closedSector g z hz t ht = closedSector g z' hz' t' ht' := by
  have h : bd (z-z') = 0 := by rw [bd_sub,hz,hz',sub_self]
  have k : bd (t-t') = send g (z-z') := by rw [bd_sub,ht,ht',send_sub]
  have v := ev_zero g (z-z') h (t-t') k a (by rw [seam_sub z hz z' hz' h,e,sub_self])
  rw [sector_sub,map_sub,ev_cycle _ (bd_sector g z hz t ht),ev_cycle _ (bd_sector g z' hz' t' ht'),
    sub_eq_zero] at v
  exact v

theorem seam_scale (r : ℚ) (h : bd (r • z) = 0) :
    seamClass (r • z) h = r • seamClass z hz := by
  let K := chains (TopCat.of L)
  let l (v : Cn L 3) (hv : bd v = 0) := K.liftCycles v 2 (ChainComplex.next_nat_succ 2) hv
  have e : l (r • z) h = r • l z hz := by
    unfold l
    erw [← cancel_mono (K.iCycles 3),Linear.smul_comp,liftCycles_i,liftCycles_i]
  change l (r • z) h ≫ _ = _
  rw [e,Linear.smul_comp]
  rfl

theorem sector_scale (r : ℚ) (h : bd (r • z) = 0)
    (k : bd (r • t) = send g (r • z)) :
    closedSector g (r • z) h (r • t) k = r • closedSector g z hz t ht := by
  have e : sector g (r • z) (r • t) = r • sector g z t := by
    simp only [sector,collar,send,Linear.smul_comp,smul_add,smul_sub]
  unfold closedSector
  erw [← class4_smul]
  congr 1

theorem sector_eq_smul (a : IsZero (H4 A)) (r : ℚ)
    (e : seamClass z hz = r • seamClass z' hz') :
    closedSector g z hz t ht = r • closedSector g z' hz' t' ht' := by
  have h : bd (r • z') = 0 := by simp only [bd,Linear.smul_comp]; rw [show z' ≫ _ = 0 from hz',smul_zero]
  have k : bd (r • t') = send g (r • z') := by
    unfold bd send
    rw [Linear.smul_comp,Linear.smul_comp]
    exact congrArg (r • ·) ht'
  rw [← sector_scale g z' hz' t' ht' r h k]
  exact sector_eq g z hz t ht _ h _ k a ((seam_scale z' hz' r h).symm ▸ e)
end Chiral.LocalLift
