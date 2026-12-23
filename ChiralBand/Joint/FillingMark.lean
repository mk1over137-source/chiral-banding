-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.DualData
public import ChiralBand.Joint.MarkedExterior

@[expose] public section

/-!
# The marked square of a pair of fillings

The meridian of the first filling contracts in its transverse disk.
The longitude assertions follow from the two seam identifications.
-/
noncomputable section
namespace Dual
open CapHomology (S1)
open CapHomology.RealHandle LensTower Topology Exterior
open scoped unitInterval ContinuousMap

variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W] {D : Polar}
  {j : C(S1 × S1,X)}

def swap (j : C(S1 × S1,X)) : C(S1 × S1,X) := ⟨fun z ↦ j z.swap,by fun_prop⟩

abbrev angularTurn := PiHandle.generator (ContinuousMap.HomotopyEquiv.refl S1) point

/-- The boundary square with horizontal coordinate the first filling's
longitude and vertical coordinate its meridian. -/
def torus (j : C(S1 × S1,X)) (r : Path point point) : Sq X :=
  ⟨fun u ↦ j (r u.2,r u.1),by fun_prop⟩

namespace Filling
variable (F : Filling D j)

theorem along (s t : S1) : F.i (j (s,t)) = F.a ((0,D.q (s,1)),t) :=
  (F.seam _ s t 1).mpr ⟨rfl,rfl⟩

def longitude (A : Adjunction W L9 1) (ha : A.attach = F.a)
    (r : Path point point) (hr : Path.Homotopic.Quotient.mk r = angularTurn.toPath)
    (e : Edge X) (he : ∀ t, e t = j (point,r t)) :
    Longitude A e where
  f := F.i
  d := D.q (point,1)
  t := point
  along := by
    let ψ := A.attachingCircle (D.q (point,1))
    refine ⟨r.map ψ.continuous,?_,?_⟩
    · ext1 t
      change A.attach ((0,D.q (point,1)),r t) = F.i (e t)
      rw [he,ha,F.along]
    · change Path.Homotopic.Quotient.mk (r.map ψ.continuous) = angularTurn.toPath.map ψ
      rw [← hr, Path.Homotopic.Quotient.mk_map]

theorem diskLoop (A : Adjunction W L9 1) (ha : A.attach = F.a)
    (r : Path point point) :
    ∃ p : Path (A.attachingCircle (D.q (point,1)) point)
               (A.attachingCircle (D.q (point,1)) point),
      p.toContinuousMap = F.i.comp (vert (torus j r) 0) ∧ Path.Homotopic p (Path.refl _) := by
  let d := D.q (point,1)
  let g : C(Disk,L9) := ⟨fun z ↦ A.attach ((0,z),point),by fun_prop⟩
  let u : Path d d := ⟨⟨fun s ↦ D.q (r s,1),by fun_prop⟩,
    by change D.q (r 0,1) = d; rw [r.source],
    by change D.q (r 1,1) = d; rw [r.target]⟩
  have := contractDisk
  refine ⟨u.map g.continuous, ?_, ?_⟩
  · ext1 t
    change A.attach ((0,D.q (r t,1)),point) = F.i (j (r t,r 0))
    rw [ha,r.source,F.along]
  · exact (SimplyConnectedSpace.paths_homotopic u (Path.refl d)).map g
end Filling

end Dual
