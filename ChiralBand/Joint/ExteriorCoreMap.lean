-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.ExteriorCoreCircle
public import ChiralBand.Joint.ExteriorCoreSeam
public import ChiralBand.Joint.SingularCycle

@[expose] public section

/-! A vanishing map on homology takes each cycle to a boundary. For the
marking, one can test this on the universal pair of singular triangles. -/
noncomputable section
namespace ModHom
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Simplicial

theorem cycle_maps_to_boundary {A B : Chain} (f : A ⟶ B) (n p q : ℕ)
    (hp : (ComplexShape.down ℕ).prev n = p) (hq : (ComplexShape.down ℕ).next n = q)
    (h : homologyMap f n = 0)
    (x : A.X n) (hx : x ∈ LinearMap.ker (A.d n q).hom) :
    (f.f n).hom x ∈ LinearMap.range (B.d p n).hom := by
  subst p q
  have e : A.iCycles n ≫ f.f n ≫ B.pOpcycles n = 0 := by
    rw [← Category.assoc,← cyclesMap_i,Category.assoc,← homology_π_ι,
      ← Category.assoc,← homologyπ_naturality,h,Limits.comp_zero,Limits.zero_comp]
  have ee : (A.sc n).moduleCatLeftHomologyData.i ≫ f.f n ≫ B.pOpcycles n = 0 := by
    rw [← ShortComplex.moduleCatCyclesIso_inv_iCycles,Category.assoc]
    change (A.sc n).moduleCatCyclesIso.inv ≫ A.iCycles n ≫ f.f n ≫ B.pOpcycles n = 0
    erw [e,Limits.comp_zero]
  apply ((B.sc n).moduleCat_pOpcycles_eq_zero_iff _).mp
  exact congrArg (fun u : (A.sc n).moduleCatLeftHomologyData.K ⟶ B.opcycles n =>
    u.hom ⟨x,hx⟩) ee

open SingularTest Exterior Exterior.Singular CapHomology.RealHandle
open CapHomology (S1)
variable {X : Type} [TopologicalSpace X] {j : C(S1 × S1,X)}

theorem triangle_map (Y : Type) [TopologicalSpace Y] (g : C(Y,X)) (σ : (S Y) _⦋2⦌) :
    ((singular.map (TopCat.ofHom g)).f 2).hom (tri (S Y) σ) =
      tri (S X) ((TopCat.toSSet.map (TopCat.ofHom g)).app _ σ) := by
  have e := SSet.ι_chainComplexMap_f _ _ (TopCat.toSSet.map (TopCat.ofHom g)) F σ
  exact congrArg (fun u : F ⟶ ((S X).chainComplex F).X 2 => u.hom (1 : ZMod 3)) e

theorem marked_zero (h : homologyMap (singular.map (TopCat.ofHom j)) 2 = 0)
    (r : Path CapHomology.RealHandle.point CapHomology.RealHandle.point) : markedClass j r = 0 := by
  let k := ContinuousMap.id (S1 × S1)
  let s := Dual.torus k r
  have he := cycle_maps_to_boundary (singular.map (TopCat.ofHom j)) 2 3 1
    ((ComplexShape.down ℕ).prev_eq' rfl) ((ComplexShape.down ℕ).next_eq' rfl) h _
    (torus_cycle s (torus_horiz k r) (torus_vert k r))
  erw [map_sub,triangle_map,triangle_map] at he
  exact (marked_bounds_iff j r).mp he

end ModHom
