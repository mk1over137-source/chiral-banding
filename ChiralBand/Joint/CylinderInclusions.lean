-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.CylinderEquiv
public import ChiralBand.Joint.CylinderSplit

@[expose] public section

/-! The inclusions of the trace (`traceI`) and of the two caps (`capI`) into the double
mapping cylinder, and the map `induced` on rational second homology by a continuous map. -/
noncomputable section
namespace DoubleCyl
open Chiral Chiral.Calibration CapHomology
open CategoryTheory HomologicalComplex
variable {L W A : Type} [TopologicalSpace L] [TopologicalSpace W] [TopologicalSpace A]
  (f : C(Fin 2 × L,W)) (g : C(Fin 2 × L,Fin 2 × A))

def traceI : C(W,D f g) := ⟨left f g,left_cont f g⟩
def capI (i : Fin 2) : C(A,D f g) :=
  ⟨fun a => right f g (i,a),(right_cont f g).comp (continuous_const.prodMk continuous_id)⟩

def induced {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (j : C(X,Y)) :
    H2 X →ₗ[ℚ] H2 Y := (homologyMap (singular.map (TopCat.ofHom j)) 2).hom

theorem induced_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (p : C(X,Y)) (q : C(Y,Z)) (x : H2 X) :
    induced q (induced p x) = induced (q.comp p) x := by
  change (homologyMap (singular.map (TopCat.ofHom p)) 2 ≫
    homologyMap (singular.map (TopCat.ofHom q)) 2).hom x = _
  rw [← homologyMap_comp,← singular.map_comp]
  rfl

def inclusion {X : Type} [TopologicalSpace X] (S : Set X) : C(↥S,X) :=
  ⟨Subtype.val,continuous_subtypeVal⟩

end DoubleCyl
