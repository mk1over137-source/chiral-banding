-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PlaneHome
public import ChiralBand.Joint.PlaneShell
public import ChiralBand.Joint.PlaneStripEquiv
public import ChiralBand.Joint.PiHandleCircle
public import ChiralBand.Joint.CapMeshCoverBounds
public import ChiralBand.Joint.CapMeshSpheres

@[expose] public section

/-! Rational Mayer–Vietoris bound for the projective plane with three
axis neighborhoods removed. The comparison is only required to be epic. -/
noncomputable section
namespace PlanePatch
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open FreePlug Topology LensTower CapHomology

def patchEquiv (i : Bool) : ContinuousMap.HomotopyEquiv ↥(patch i) S3 := by
  have h : patch i = region i false := by ext x; simp [region]
  exact ((Homeomorph.setCongr h).trans (chart i false).symm).toHomotopyEquiv.trans shellEquiv

def overlapEquiv : ContinuousMap.HomotopyEquiv ↥(patch false ∩ patch true) S1 := by
  have h : patch false ∩ patch true = region false true := by ext x; simp [region]
  exact ((Homeomorph.setCongr h).trans (chart false true).symm).toHomotopyEquiv.trans
    (stripEquiv.trans PiHandle.roundCircle.symm.toHomotopyEquiv)

theorem sphere_bounds :
    EndVanishing (chains (TopCat.of S3)) ∧ AtMost ((chains (TopCat.of S1)).homology 1) 1 := by
  obtain ⟨a,b,c,ha,hb,_,hc,hc'⟩ := Mesh.smallSpheres_proved
  have : Fact (Module.finrank ℝ LensTower.V = 3 + 1) := ⟨LensTower.dimV⟩
  have : Fact (Module.finrank ℝ (SphereCuts.R 3) = 2 + 1) := ⟨by simp [SphereCuts.R]⟩
  have ie := lowEpi 3 c hc'
  exact ⟨⟨smallFirst 3 c (by decide) hc,
      IsZero.of_epi (lowShift 3 c) (smallFirst 2 b (by decide) hb)⟩,
    circleBound a ha⟩

theorem planeBound : AtMost ((chains (TopCat.of Plane)).homology 2) 1 := by
  let U := patch false
  let V := patch true
  have m : Mono (OpenCover.left U V) :=
    (TopCat.mono_iff_injective _).mpr fun _ _ he =>
      Subtype.ext (congrArg (fun z : ↥U => (z.val : Plane)) he)
  obtain ⟨hs,hc⟩ := sphere_bounds
  exact HandleCover.coverBound (OpenCover.left U V) (OpenCover.right U V) m
    (OpenCover.comparison U V) (OpenCover.epi U V (patch_open _) (patch_open _) patch_cover)
    (HandleCover.ofEquiv (patchEquiv false) hs) (HandleCover.ofEquiv (patchEquiv true) hs)
    (hc.transport (homologyIso overlapEquiv 1))

end PlanePatch
