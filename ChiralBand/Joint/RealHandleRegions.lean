-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.RealHandleCollar

@[expose] public section

/-!
# The interiors and the open annular part of a handle adjunction

The quotient of the radius-less-than-one region remembers the handle and
transverse coordinates even at the cone points. On the open annulus all
coordinates are unique.
-/
noncomputable section
open Topology unitInterval
namespace CapHomology.RealHandle

def forget {X T : Type} [TopologicalSpace X] [TopologicalSpace T] [ContractibleSpace T] :
    ContinuousMap.HomotopyEquiv (X × T) X :=
  ((ContinuousMap.HomotopyEquiv.refl X).prodCongr
    (ContractibleSpace.hequiv_unit T).some).trans (Homeomorph.prodUnique _ Unit).toHomotopyEquiv

theorem contractDisk : ContractibleSpace Disk := by
  let : ContractibleSpace I :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0,le_rfl,zero_le_one⟩
  infer_instance

def point : S1 := Classical.choice
  (NormedSpace.sphere_nonempty (x := (0 : SphereCuts.R 2)) |>.mpr zero_le_one).coe_sort

namespace Adjunction
variable {W L : Type} [TopologicalSpace W] [TopologicalSpace L] {k : ℕ} (A : Adjunction W L k)

abbrev Inner := Set.Iio (1 : I)
abbrev Middle := Set.Ioo (0 : I) 1

def middleReal : Middle ≃ₜ Set.Ioo (0 : ℝ) 1 where
  toFun x := ⟨x.val.val,x.property.1,x.property.2⟩
  invFun x := ⟨⟨x.val,x.property.1.le,x.property.2.le⟩,x.property.1,x.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem contractMiddle : ContractibleSpace Middle := by
  let : ContractibleSpace (Set.Ioo (0 : ℝ) 1) :=
    (convex_Ioo (0 : ℝ) 1).contractibleSpace (Set.nonempty_Ioo.mpr zero_lt_one)
  exact middleReal.toHomotopyEquiv.contractibleSpace

def qV : C(Face k × Inner,A.V) := by
  refine ⟨fun p => ⟨A.handle (p.1,p.2),?_⟩,?_⟩
  · change A.radius (A.handle (p.1,p.2)) < 1
    rw [radius_handle]
    exact p.2.property
  · exact (A.handle.continuous.comp
      (continuous_fst.prodMk continuous_snd.subtypeVal)).subtype_mk _

theorem quotientV : IsQuotientMap A.qV := by
  refine restrictQuotient A.quotientGlue A.qV.continuous (Sum.inr ∘ Prod.map id Subtype.val)
    (isOpenMap_inr.comp (IsOpenMap.id.prodMap isOpen_Iio.isOpenMap_subtypeVal))
    (fun _ => rfl) ?_
  rintro (x|⟨z,r⟩) h
  · change A.radius (A.collar x) < 1 at h
    simp at h
  · change A.radius (A.handle (z,r)) < 1 at h
    rw [radius_handle] at h
    exact ⟨(z,⟨r,h⟩),rfl⟩

def zero : Inner := ⟨0,show (0:I) < 1 from zero_lt_one⟩

def preCenter (k : ℕ) : C(Face k × Inner,Fin k × Disk) :=
  ⟨fun p => p.1.1,continuous_fst.fst⟩

theorem factorsCenter : Function.FactorsThrough (preCenter k) A.qV := by
  rintro ⟨z,r⟩ ⟨w,s⟩ h
  exact ((A.polar z r w s).mp (congrArg Subtype.val h)).2.1

def center : C(A.V,Fin k × Disk) := A.quotientV.lift _ A.factorsCenter

def sectionV : C(Fin k × Disk,A.V) :=
  ⟨fun x => A.qV ((x,point),zero),
    A.qV.continuous.comp ((continuous_id.prodMk continuous_const).prodMk continuous_const)⟩

@[simp] theorem center_qV (z : Face k) (r : Inner) :
    A.center (A.qV (z,r)) = z.1 := lift_apply A.quotientV _ A.factorsCenter (z,r)

def shrink (p : Inner × I) : Inner :=
  ⟨p.2 * p.1.val,show p.2 * p.1.val < (1:I) from
    lt_of_le_of_lt unitInterval.mul_le_right p.1.property⟩

def radial : C(Face k × Inner,C(I,A.V)) := by
  let F : C((Face k × Inner) × I,A.V) :=
    ⟨fun p => A.qV (p.1.1,shrink (p.1.2,p.2)), by unfold shrink; fun_prop⟩
  exact F.curry

theorem retractV : (A.sectionV.comp A.center).Homotopic (ContinuousMap.id A.V) := by
  have h : Function.FactorsThrough A.radial A.qV := by
    rintro ⟨z,r⟩ ⟨w,s⟩ he
    obtain ⟨hrs,hzw,hθ⟩ := (A.polar z r w s).mp (congrArg Subtype.val he)
    rw [show r = s from Subtype.ext hrs]
    ext1 t
    apply Subtype.ext
    apply (A.polar z (shrink (s,t)) w (shrink (s,t))).mpr
    refine ⟨rfl,hzw,hθ.imp_left (fun hr => ?_)⟩
    change t * s.val = 0
    rw [← hrs,hr,mul_zero]
  have a : ∀ x, A.radial x 0 = A.sectionV (A.center (A.qV x)) := by
    rintro ⟨z,r⟩
    rw [center_qV]
    exact Subtype.ext ((A.polar z (shrink (r,0)) (z.1,point) zero).mpr
      ⟨zero_mul _,rfl,Or.inl (zero_mul _)⟩)
  have b : ∀ x, A.radial x 1 = A.qV x := by
    rintro ⟨z,r⟩
    change A.qV (z,shrink (r,1)) = A.qV (z,r)
    rw [show shrink (r,1) = r from Subtype.ext (one_mul _)]
  obtain ⟨H,_⟩ := deform A.quotientV (A.sectionV.comp A.center) (.id _) A.radial h a b
  exact ⟨H⟩

def interiorEquiv : ContinuousMap.HomotopyEquiv A.V (Fin k) := by
  let e : ContinuousMap.HomotopyEquiv A.V (Fin k × Disk) :=
    ⟨A.center,A.sectionV,A.retractV,by
      have h : A.center.comp A.sectionV = ContinuousMap.id _ := by
        ext1 x
        exact A.center_qV (x,point) zero
      rw [h]⟩
  letI := contractDisk
  exact e.trans forget

def qM : C(Face k × Middle,↥(A.U ∩ A.V : Set W)) := by
  refine ⟨fun p => ⟨A.handle (p.1,p.2),?_⟩,?_⟩
  · change 0 < A.radius (A.handle (p.1,p.2)) ∧ A.radius (A.handle (p.1,p.2)) < 1
    rw [radius_handle]
    exact p.2.property
  · exact (A.handle.continuous.comp
      (continuous_fst.prodMk continuous_snd.subtypeVal)).subtype_mk _

theorem quotientM : IsQuotientMap A.qM := by
  refine restrictQuotient A.quotientGlue A.qM.continuous (Sum.inr ∘ Prod.map id Subtype.val)
    (isOpenMap_inr.comp (IsOpenMap.id.prodMap isOpen_Ioo.isOpenMap_subtypeVal))
    (fun _ => rfl) ?_
  rintro (x|⟨z,r⟩) h
  · have hh : A.radius (A.collar x) < 1 := h.2
    simp at hh
  · change 0 < A.radius (A.handle (z,r)) ∧ A.radius (A.handle (z,r)) < 1 at h
    rw [radius_handle] at h
    exact ⟨(z,⟨r,h⟩),rfl⟩

theorem injectiveM : Function.Injective A.qM := by
  rintro ⟨z,r⟩ ⟨w,s⟩ h
  obtain ⟨hrs,hzw,hθ⟩ := (A.polar z r w s).mp (congrArg Subtype.val h)
  exact Prod.ext (Prod.ext hzw (hθ.resolve_left (ne_of_gt r.property.1))) (Subtype.ext hrs)

def annulus : Face k × Middle ≃ₜ ↥(A.U ∩ A.V : Set W) :=
  (Equiv.ofBijective A.qM ⟨A.injectiveM,A.quotientM.surjective⟩).toHomeomorphOfContinuousOpen
    A.qM.continuous (A.quotientM.isCoinducing.isOpenMap_of_injective A.injectiveM)

def overlapEquiv : ContinuousMap.HomotopyEquiv ↥(A.U ∩ A.V : Set W) (Fin k × S1) := by
  letI := contractMiddle
  letI := contractDisk
  exact (A.annulus.symm.toHomotopyEquiv.trans forget).trans
    (forget.prodCongr (ContinuousMap.HomotopyEquiv.refl S1))

end Adjunction
end CapHomology.RealHandle
