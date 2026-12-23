-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.RealHandleCover
public import ChiralBand.Joint.PiHandleCircle
public import ChiralBand.Joint.CharacterHandles

@[expose] public section

/-!
# The attaching circle as a generator on the overlap

Any transverse point in the handle square is allowed, including boundary
points. At radius one half its angular circle is a homotopy inverse to
the overlap projection. Projecting this circle to the incoming end gives
the actual attaching curve. The criterion below therefore uses a loop in
the given lens space and needs no chosen loop on the open overlap.
-/
noncomputable section
namespace CapHomology.RealHandle.Adjunction
open LensTower LensTower.Cyclic unitInterval
open scoped ContinuousMap

def halfway : Middle := by
  refine ⟨⟨1 / 2,by norm_num,by norm_num⟩,?_,?_⟩
  · change (0 : ℝ) < 1 / 2
    norm_num
  · change (1 : ℝ) / 2 < 1
    norm_num

variable {W : Type} [TopologicalSpace W] (A : Adjunction W L9 1)

def attachingCircle (d : Disk) : C(S1,L9) :=
  ⟨fun z => A.attach ((0,d),z), A.attach.continuous.comp
    (continuous_const.prodMk continuous_id)⟩

def circleSection (d : Disk) : C(S1, ↥(A.U ∩ A.V : Set W)) :=
  ⟨fun z => A.annulus (((0,d),z),halfway),
    A.annulus.continuous.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)⟩

theorem angle_section (d : Disk) :
    A.oneOverlap.toFun.comp (A.circleSection d) = ContinuousMap.id S1 := by
  ext1 z
  change (A.annulus.symm (A.annulus (((0,d),z),halfway))).1.2 = z
  rw [Homeomorph.symm_apply_apply]

theorem project_section (d : Disk) (z : S1) :
    A.proj (PiHandle.overlap A.U A.V (A.circleSection d z)) = A.attach ((0,d),z) :=
  congrArg Prod.fst (A.back_shell ((0,d),z) ⟨halfway.val,halfway.property.1⟩)

theorem project_section_eq (d : Disk) :
    (A.ontoEnd.toFun.comp (PiHandle.overlap A.U A.V)).comp (A.circleSection d) =
      A.attachingCircle d := ContinuousMap.ext (A.project_section d)

def sectionEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) (s : C(Y,X)) (h : e.toFun.comp s = ContinuousMap.id _) : Y ≃ₕ X := by
  refine ⟨s,e.toFun,by rw [h],?_⟩
  have k := e.left_inv.comp (ContinuousMap.Homotopic.refl s)
  rw [ContinuousMap.comp_assoc,h,ContinuousMap.comp_id,ContinuousMap.id_comp] at k
  exact (k.symm.comp (ContinuousMap.Homotopic.refl e.toFun)).trans e.left_inv

theorem circleSection_surjective (d : Disk) (t : S1) :
    Function.Surjective (FundamentalGroup.map (A.circleSection d) t) :=
  (PiHandle.equiv_bijective (sectionEquiv A.oneOverlap _ (A.angle_section d)) t).2

def sectionGenerator (d : Disk) (t : S1) :
    FundamentalGroup ↥(A.U ∩ A.V : Set W) (A.circleSection d t) :=
  FundamentalGroup.map (A.circleSection d) t
    (PiHandle.generator (ContinuousMap.HomotopyEquiv.refl S1) t)

theorem sectionGenerates (d : Disk) (t : S1) :
    ∀ γ, ∃ n : ℤ, A.sectionGenerator d t ^ n = γ := by
  intro γ
  obtain ⟨δ,rfl⟩ := A.circleSection_surjective d t γ
  obtain ⟨n,rfl⟩ := PiHandle.generates (ContinuousMap.HomotopyEquiv.refl S1) t δ
  exact ⟨n,(map_zpow _ _ _).symm⟩

theorem characterOfAttachingCircle [LocallyPathConnectedSpace W]
    (hU : ChartCondition ↥A.U) (d : Disk) (t : S1)
    (hk : (FundamentalGroup.map (A.attachingCircle d) t
      (PiHandle.generator (ContinuousMap.HomotopyEquiv.refl S1) t)) ^ 3 = 1) :
    ∃ (b : W) (χ : FundamentalGroup W b →* LensTower.Cyclic.Deck), Function.Surjective χ := by
  refine PiHandle.lens_character A.U A.V A.openU A.openV A.eitherSide
    A.handleSimplyConnected A.overlapConnected hU A.ontoEnd (A.circleSection d t)
      (A.sectionGenerator d t) (A.sectionGenerates d t) ?_
  rw [← A.project_section_eq d] at hk
  let f := A.ontoEnd.toFun.comp (PiHandle.overlap A.U A.V)
  have h : FundamentalGroup.map (f.comp (A.circleSection d)) t
      (PiHandle.generator (ContinuousMap.HomotopyEquiv.refl S1) t) =
      FundamentalGroup.map f (A.circleSection d t) (A.sectionGenerator d t) :=
    congrArg FundamentalGroup.fromPath Path.Homotopic.Quotient.map_comp
  exact (congrArg (fun γ => γ ^ 3) h).symm.trans hk

end CapHomology.RealHandle.Adjunction
