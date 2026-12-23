-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.SingularEvaluation
public import ChiralBand.Joint.SingularTriangle
public import ChiralBand.Joint.FillingMark

@[expose] public section

/-!
# The two-triangle torus cycle and its singular homology class

Identify the two pairs of opposite edges with the same parametrizations.
The difference of the oriented triangle generators then has zero
differential. Its homology class vanishes exactly when it bounds.
-/
noncomputable section
namespace Exterior.Singular
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Simplicial SingularTest

variable {X : Type} [TopologicalSpace X]

theorem edge_injective : Function.Injective (edge (X := X)) := by
  intro b c h
  apply (TopCat.toSSetObjEquiv (TopCat.of X) _).injective
  ext z
  obtain ⟨t,rfl⟩ := Convexity.StdSimplex.homeomorphI.symm.surjective z
  exact DFunLike.congr_fun h t

theorem torus_cycle (s : Sq X) (hh : horiz s 0 = horiz s 1) (hv : vert s 0 = vert s 1) :
    tri (S X) (lower s) - tri (S X) (upper s) ∈
      LinearMap.ker (((S X).chainComplex F).d 2 1).hom := by
  have h₀ : (S X).δ 0 (lower s) = (S X).δ 2 (upper s) :=
    edge_injective (by rw [lower0,upper2,hv])
  have h₁ : (S X).δ 1 (lower s) = (S X).δ 1 (upper s) :=
    edge_injective (by rw [lower1,upper1])
  have h₂ : (S X).δ 2 (lower s) = (S X).δ 0 (upper s) :=
    edge_injective (by rw [lower2,upper0,hh])
  have eq : (S X).ιChainComplex (lower s) ≫ ((S X).chainComplex F).d 2 1 =
      (S X).ιChainComplex (upper s) ≫ ((S X).chainComplex F).d 2 1 := by
    erw [SSet.ιChainComplex_d,SSet.ιChainComplex_d]
    norm_num [Fin.sum_univ_succ]
    rw [h₀,h₁,h₂]
    abel
  rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
  exact congrArg (fun u : F ⟶ ((S X).chainComplex F).X 1 => u.hom (1 : ZMod 3)) eq

theorem iso_preserves_zero {M N : ModuleCat.{0} (ZMod 3)} (f : M ≅ N) (x : N) :
    f.inv x = 0 ↔ x = 0 := by
  have inj := (ModuleCat.mono_iff_injective f.inv).mp inferInstance
  have hz : f.inv 0 = 0 := map_zero f.inv.hom
  exact ⟨fun h => inj (h.trans hz.symm),fun h => h.symm ▸ hz⟩

section
variable (C : ShortComplex (ModuleCat.{0} (ZMod 3))) (z : C.X₂) (hz : z ∈ LinearMap.ker C.g.hom)

/-- The class of an element of the kernel under the canonical homology isomorphism. -/
def cycleClass : C.homology :=
  C.moduleCatHomologyIso.inv ((LinearMap.range C.moduleCatToCycles).mkQ ⟨z,hz⟩)

theorem bounds_iff_class :
    z ∈ LinearMap.range C.f.hom ↔ cycleClass C z hz = 0 := by
  unfold cycleClass
  erw [iso_preserves_zero C.moduleCatHomologyIso]
  change _ ↔ Submodule.Quotient.mk (p := LinearMap.range C.moduleCatToCycles)
    (⟨z,hz⟩ : LinearMap.ker C.g.hom) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  exact ⟨fun ⟨x,hx⟩ => ⟨x,Subtype.ext hx⟩,fun ⟨x,hx⟩ => ⟨x,congrArg Subtype.val hx⟩⟩
end

variable (s : Sq X) (hh : horiz s 0 = horiz s 1) (hv : vert s 0 = vert s 1)

def degreeTwo (Y : SSet.{0}) :
    (Y.chainComplex F).homology 2 ≅ ((Y.chainComplex F).sc' 3 2 1).homology :=
  (Y.chainComplex F).homologyIsoSc' 3 2 1
    ((ComplexShape.down ℕ).prev_eq' rfl) ((ComplexShape.down ℕ).next_eq' rfl)

def torusClass (s : Sq X) (hh : horiz s 0 = horiz s 1) (hv : vert s 0 = vert s 1) : ((S X).chainComplex F).homology 2 :=
  (degreeTwo (S X)).inv (cycleClass (((S X).chainComplex F).sc' 3 2 1) _ (torus_cycle s hh hv))

theorem torus_bounds_iff :
    tri (S X) (lower s) - tri (S X) (upper s) ∈
      LinearMap.range (((S X).chainComplex F).d 3 2).hom ↔ torusClass s hh hv = 0 :=
  (bounds_iff_class (((S X).chainComplex F).sc' 3 2 1) _ (torus_cycle s hh hv)).trans
    (iso_preserves_zero (degreeTwo (S X)) _).symm

open CapHomology (S1)
open CapHomology.RealHandle (point)
open scoped unitInterval

variable (j : C(S1 × S1,X)) (r : Path point point)

theorem torus_horiz : horiz (Dual.torus j r) 0 = horiz (Dual.torus j r) 1 := by
  ext t
  change j (r 0,r t) = j (r 1,r t)
  rw [r.source,r.target]

theorem torus_vert : vert (Dual.torus j r) 0 = vert (Dual.torus j r) 1 := by
  ext t
  change j (r t,r 0) = j (r t,r 1)
  rw [r.source,r.target]

def markedClass : ((S X).chainComplex F).homology 2 :=
  torusClass (Dual.torus j r) (torus_horiz j r) (torus_vert j r)

theorem marked_bounds_iff :
    tri (S X) (lower (Dual.torus j r)) - tri (S X) (upper (Dual.torus j r)) ∈
      LinearMap.range (((S X).chainComplex F).d 3 2).hom ↔ markedClass j r = 0 :=
  torus_bounds_iff _ (torus_horiz j r) (torus_vert j r)

end Exterior.Singular
