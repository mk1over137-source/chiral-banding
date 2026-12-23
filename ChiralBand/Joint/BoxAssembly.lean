-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.BoxChart
public import ChiralBand.Joint.DetectConnected
public import ChiralBand.Joint.DetectCollar
public import ChiralBand.Joint.PillowChart

@[expose] public section

/-! The two marked solid tori over the band box, obtained from the data `Slices`. The two
boundary markings have the same projection `m` to the exterior (`common`), and the regular
part of the marked torus is path connected (`paths`). The homeomorphism between the two
exteriors and the lifted collar are constructed in Joint/ActualFillings.lean. -/
noncomputable section
namespace Chiral.SmoothData
open SphereBand LensTower MatchBoundary Topology Set
open CapHomology (S1)
open scoped unitInterval
open DetectBoundary

variable (R : SmoothData)

def front : R.MarkedBox (includeSet R.K) :=
  ⟨Pillow.chart R,Pillow.chart_wall R,Pillow.chart_branch R⟩

def border : Set ↥R.exterior := Subtype.val ⁻¹' R.ball

structure Slices where
  back : R.MarkedBox (includeSet R.J)
  seam : ∀ z : Pillow.Torus, back.e (Pillow.boundary z.swap) = R.front.e (Pillow.boundary z)
  initial : Pillow.Slice (R.front.q R.left)
  finalSlice : Pillow.Slice (back.q R.right)

namespace Slices
variable {R : SmoothData} (S : Slices R)

def F : R.TorusBox R.left := (R.front.sliced R.left R.before S.initial).choose
def G : R.TorusBox R.right := (S.back.sliced R.right R.after S.finalSlice).choose

def m : C(Pillow.Torus, ↥R.exterior) := (cut R.left R.exterior).comp S.F.j
def k : C(Pillow.Torus, ↥(R.right ⁻¹' R.exterior)) := Dual.swap S.G.j

theorem projected (z : Pillow.Torus) :
    (S.m z).val = (R.front.e (Pillow.boundary z)).val :=
  (R.front.sliced R.left R.before S.initial).choose_spec (Pillow.rim z)

theorem common : (cut R.right R.exterior).comp S.k = S.m := by
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  exact ((S.back.sliced R.right R.after S.finalSlice).choose_spec (Pillow.rim z.swap)).trans
    ((congrArg Subtype.val (S.seam z)).trans (S.projected z).symm)

theorem reg : S.m ⁻¹' R.regular = Pillow.boundary ⁻¹' Pillow.branchᶜ := by
  ext z
  change S.m z ∈ R.regular ↔ Pillow.boundary z ∉ Pillow.branch
  rw [R.regularLeft,S.projected,R.front.branches]

theorem paths : PathConnectedSpace ↥(S.m ⁻¹' R.regular) := by
  rw [S.reg]
  exact Pillow.boundaryPaths

end Slices
end Chiral.SmoothData
