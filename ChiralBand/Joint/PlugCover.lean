-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PlugFaces
public import ChiralBand.Joint.PlugSeams
public import ChiralBand.Joint.FreePlugShellOuter
public import ChiralBand.Joint.GlueCoverAction

@[expose] public section

/-! Join the three inner spheres of the shell to the three projective
faces. The projection is unbranched everywhere including the seams. -/
noncomputable section
namespace FreePlug
open Topology LensTower GlueCover DoubleCyl

theorem face_map (h : H) (x : Seams) : seams face (h • x) = h • seams face x :=
  (face_equiv x.1 h x.2).symm
theorem inner_map (h : H) (x : Seams) : seams inner (h • x) = h • seams inner x :=
  (inner_equiv x.1 h x.2).symm

abbrev Upper := D (seams inner) (seams face)
instance upperAction : ContinuousConstSMul H Upper := continuousAction inner_map face_map
abbrev Lower := Quotient (MulAction.orbitRel H Upper)
abbrev π : C(Upper,Lower) := quotProj H (seams inner) (seams face)

theorem covering : IsCoveringMap π := (quotCover inner_map face_map).isCoveringMap
theorem degree (x : Lower) : Nat.card (π ⁻¹' {x}) = 3 :=
  quotDegree inner_map face_map cardH x

def rim : C(L3,Upper) :=
  ⟨fun x => left _ _ (outer x),(left_cont _ _).comp outer.continuous⟩
theorem rim_inj : Function.Injective rim :=
  fun _ _ e => outer_injective (Sum.inl.inj e)

theorem orbit (g : G) (x : L3) : π (rim (rotate g x)) = π (rim x) := by
  obtain ⟨h,e⟩ := cube_lift ((g.val : ℂ)^3) (by
    rw [← pow_mul]
    exact (mem_rootsOfUnity' _ _).mp g.prop)
  rw [← quot_smul H (seams inner) (seams face) h (rim x)]
  apply congrArg π
  change left _ _ (outer (rotate g x)) = h • left _ _ (outer x)
  rw [smul_left,outer_equiv g h e]

end FreePlug
