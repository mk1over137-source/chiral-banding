-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.CylinderProjection

@[expose] public section

/-! The overlap is the ordinary open cylinder. This also separates all
interior points, leaving only the two ends to check for Hausdorffness. -/
noncomputable section
namespace DoubleCyl
open Topology Set
open scoped unitInterval
variable {L W A : Type} [TopologicalSpace L] [TopologicalSpace W] [TopologicalSpace A]
    (f : C(L,W)) (g : C(L,A))

def rawO (x : ↥(U f g ∩ V f g)) : L := by
  rcases x with ⟨x,h⟩
  change W ⊕ A ⊕ (L × J) at x
  rcases x with w|a|⟨l,t⟩
  · exact False.elim (left_not_mem f g w h.2)
  · exact False.elim (right_not_mem f g a h.1)
  · exact l

theorem rawO_mid (z : L × I) (h : mid f g z ∈ U f g ∩ V f g) :
    rawO f g ⟨mid f g z,h⟩ = z.1 := by
  have h₀ : z.2 ≠ 0 := (mid_mem_V f g _).mp h.2
  have h₁ : z.2 ≠ 1 := (mid_mem_U f g _).mp h.1
  simp only [mid, dite_eq_right h₀, dite_eq_right h₁]
  rfl

def rO : C(↥(U f g ∩ V f g),L) := ⟨rawO f g,by
  apply continuous_part f g ((openU f g).inter (openV f g))
  · have : IsEmpty (↥(left f g ⁻¹' (U f g ∩ V f g))) :=
      ⟨fun x => left_not_mem f g x.val x.prop.2⟩
    exact continuous_of_const fun x => isEmptyElim x
  · have : IsEmpty (↥(right f g ⁻¹' (U f g ∩ V f g))) :=
      ⟨fun x => right_not_mem f g x.val x.prop.1⟩
    exact continuous_of_const fun x => isEmptyElim x
  · refine (continuous_fst.comp continuous_subtypeVal).congr ?_
    intro z
    exact (rawO_mid f g z.val z.prop).symm⟩

@[simp] theorem rO_mid (z : L × I) (h : mid f g z ∈ U f g ∩ V f g) :
    rO f g ⟨mid f g z,h⟩ = z.1 := rawO_mid f g z h

def band : ↥(U f g ∩ V f g) ≃ₜ (L × J) where
  toFun x := (rO f g x,⟨level f g x.val, lt_of_le_of_ne unitInterval.nonneg' (Ne.symm x.prop.2),
      lt_of_le_of_ne unitInterval.le_one' x.prop.1⟩)
  invFun z := ⟨center f g z.1 z.2,z.2.prop.2.ne,z.2.prop.1.ne'⟩
  left_inv := by
    rintro ⟨x,h⟩
    change W ⊕ A ⊕ (L × J) at x
    rcases x with w|a|⟨l,t⟩
    · exact False.elim (left_not_mem f g w h.2)
    · exact False.elim (right_not_mem f g a h.1)
    · rfl
  right_inv _ := rfl
  continuous_toFun := (rO f g).continuous.prodMk
    (((level_cont f g).comp continuous_subtypeVal).subtype_mk _)
  continuous_invFun := (center_cont f g).subtype_mk _

def interval : J ≃ₜ ↥(Ioo (0 : ℝ) 1) where
  toFun t := ⟨t.val.val,t.prop⟩
  invFun t := ⟨⟨t.val,t.prop.1.le,t.prop.2.le⟩,t.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _

def overlap : ContinuousMap.HomotopyEquiv ↥(U f g ∩ V f g) L := by
  have : ContractibleSpace ↥(Ioo (0 : ℝ) 1) :=
    (convex_Ioo _ _).contractibleSpace (nonempty_Ioo.mpr zero_lt_one)
  have : ContractibleSpace J := interval.contractibleSpace
  exact (band f g).toHomotopyEquiv.trans
    (((ContinuousMap.HomotopyEquiv.refl L).prodCongr (ContractibleSpace.hequiv_unit J).some).trans
      (Homeomorph.prodUnique L Unit).toHomotopyEquiv)

private def sep {X : Type} [TopologicalSpace X] (x y : X) : Prop :=
  ∃ u v, IsOpen u ∧ IsOpen v ∧ x ∈ u ∧ y ∈ v ∧ Disjoint u v

private theorem separate {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {x y : X} {a : X → Y} (h : Continuous a) (hne : a x ≠ a y) : sep x y := by
  obtain ⟨u,v,hu,hv,hx,hy,hd⟩ := t2_separation hne
  exact ⟨a ⁻¹' u,a ⁻¹' v,hu.preimage h,hv.preimage h,hx,hy,
    Set.disjoint_left.mpr (fun _ ha hb => Set.disjoint_left.mp hd ha hb)⟩

private theorem separatePart {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {x y : X} {S : Set X} (hs : IsOpen S) (hx : x ∈ S) (hy : y ∈ S) (a : C(↥S,Y))
    (hne : a ⟨x,hx⟩ ≠ a ⟨y,hy⟩) : sep x y := by
  obtain ⟨u,v,hu,hv,hxu,hyv,hd⟩ := separate a.continuous hne
  exact ⟨_,_,hs.isOpenMap_subtypeVal _ hu,hs.isOpenMap_subtypeVal _ hv,
    ⟨_,hxu,rfl⟩,⟨_,hyv,rfl⟩,disjoint_image_of_injective Subtype.val_injective hd⟩

instance hausdorff [T2Space W] [T2Space L] [T2Space A] : T2Space (D f g) := by
  apply (t2Space_iff _).mpr
  intro x y hne
  by_cases eq : level f g x = level f g y
  · revert hne eq
    apply cases f g x
    · intro w
      apply cases f g y
      · intro w' h _
        exact separatePart (openU f g) (left_mem f g w) (left_mem f g w') (rU f g)
          (fun e => h (congrArg (left f g) e))
      · exact fun _ _ e => False.elim (zero_ne_one e)
      · exact fun _ t _ e => False.elim (t.prop.1.ne e)
    · intro a
      apply cases f g y
      · exact fun _ _ e => False.elim (one_ne_zero e)
      · intro a' h _
        exact separatePart (openV f g) (right_mem f g a) (right_mem f g a') (rV f g)
          (fun e => h (congrArg (right f g) e))
      · exact fun _ t _ e => False.elim (t.prop.2.ne' e)
    · intro l t
      apply cases f g y
      · exact fun _ _ e => False.elim (t.prop.1.ne' e)
      · exact fun _ _ e => False.elim (t.prop.2.ne e)
      · intro l' t' h e
        have et : t = t' := Subtype.ext e
        subst t'
        exact separatePart (x := center f g l t) (y := center f g l' t)
          ((openU f g).inter (openV f g)) ⟨t.prop.2.ne,t.prop.1.ne'⟩
          ⟨t.prop.2.ne,t.prop.1.ne'⟩ (rO f g)
          (fun eq => h (congrArg (fun b => center f g b t) eq))
  · exact separate (level_cont f g) eq

end DoubleCyl
