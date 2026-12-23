-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.DualTrace
public import ChiralBand.Joint.DualSeparate
public import ChiralBand.Joint.DualBackward
public import ChiralBand.Joint.DualForward

@[expose] public section

/-! # Orientation information supplied by a band

`SmoothData` keeps the smooth knot, the band and the two ambient maps.
If the two projected exteriors agree, their fixed lens coordinates differ
downstairs by a homeomorphism homotopic to the reflection (`reflected_exterior`). -/
noncomputable section
namespace Chiral
open ChiralBand Topology Set SphereBand LensTower TorusChart LensBranch BandCharts
open scoped unitInterval

structure SmoothData extends Replacement where
  smooth : IsSmoothKnot K
  band : IsBand K b
  moved : J = bandMove K b
  tube_eq : (e : A → E3) = tube b ∘ widen ha
  initial : f '' includeSet (torusKnot 9) = includeSet K
  final_image : g '' includeSet J = includeSet (torusKnot (-9))
  fixes_f : f OnePoint.infty = OnePoint.infty
  fixes_g : g OnePoint.infty = OnePoint.infty

theorem smoothData (h : ChiralBand.ConvertibleBySingleSmoothing (ChiralBand.torusKnot 9) (ChiralBand.torusKnot (-9))) : Nonempty SmoothData := by
  obtain ⟨K,hk,hi,b,hb,hj⟩ := h
  obtain ⟨a,ha,e,he,hs,hm,h1,h2,h3,h4,ho⟩ := tangle_box hk hb
  obtain ⟨f,hf,hf',hfi⟩ := extend_isotopy hi
  obtain ⟨g,hg,hg',hgi⟩ := extend_isotopy hj
  refine ⟨⟨⟨K,bandMove K b,b,a,ha,e,hs,hm,h1,h2,h3,h4,ho,f,g,hfi,hgi,
    over_curve _ ?_,over_curve _ ?_⟩,hk,hb,rfl,he,hf,hg,hf',hg'⟩⟩
  · rw [← hf,trans_image,symm_im]
    exact chart_image
  · rw [trans_image,trans_image,hg,← reflected 9,symm_im]
    exact chart_image

abbrev reflectSpace := mirror.onePointCongr
abbrev baseProjection := transport (chart exactAdjust)

def Agrees (R : SmoothData) (M : Dual.Pair) : Prop :=
  ∀ x : M.X, transport (R.f.symm.trans (chart exactAdjust)) (M.F.i x) =
    transport ((R.g.trans reflectSpace.symm).trans (chart exactAdjust)) (M.G.i x)

def Reflected (M : Dual.Pair) : Prop :=
  ∃ e : Space ≃ₜ Space,
    ContinuousMap.Homotopic ⟨reflectSpace,reflectSpace.continuous⟩ ⟨e,e.continuous⟩ ∧
      ∀ x : M.X, e (baseProjection (M.F.i x)) = baseProjection (M.G.i x)

theorem reflected_exterior (R : SmoothData) (M : Dual.Pair) (h : Agrees R M) :
    Reflected M := by
  let m : C(Space,Space) := ⟨reflectSpace.symm,reflectSpace.symm.continuous⟩
  refine ⟨(R.f.trans R.g).trans reflectSpace.symm,?_,?_⟩
  · have e : reflectSpace.symm = reflectSpace := by
      ext x
      induction x using OnePoint.rec with
      | infty => rfl
      | coe x => rfl
    have hm := (ContinuousMap.Homotopic.refl m).comp (R.g_id.comp R.f_id)
    have e' : m = (⟨reflectSpace,reflectSpace.continuous⟩ : C(Space,Space)) :=
      ContinuousMap.ext fun x ↦ DFunLike.congr_fun e x
    change ContinuousMap.Homotopic m _ at hm
    rw [← e']
    exact hm
  · intro x
    have eq : R.f (baseProjection (M.F.i x)) =
        R.g.symm (reflectSpace (baseProjection (M.G.i x))) := h x
    change reflectSpace.symm (R.g (R.f (baseProjection (M.F.i x)))) = _
    rw [eq,R.g.apply_symm_apply,reflectSpace.symm_apply_apply]

theorem endsSeparate (M : Dual.Pair) :
    Disjoint (range M.first.incoming) (range M.second.incoming) :=
  Dual.separate M.F M.G M.first rfl

/-- The torus has a collar on the exterior side. -/
def Collared (M : Dual.Pair) : Prop :=
  ∃ k : C((CapHomology.S1 × CapHomology.S1) × I,M.X), IsEmbedding k ∧
    (∀ z, k (z,0) = M.j z) ∧ IsOpen (k '' {z | z.2 < 1})

end Chiral
