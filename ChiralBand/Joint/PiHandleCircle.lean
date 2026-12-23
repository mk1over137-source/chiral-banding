module

public import ChiralBand.Joint.PiHandleLens
public import ChiralBand.Joint.CapHomologyCircle

@[expose] public section

-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045

noncomputable section
namespace PiHandle
open CapHomology Metric
open scoped ContinuousMap Real

def roundCircle : S1 ≃ₜ Circle := by
  let E := Complex.orthonormalBasisOneI.repr
  let e : S1 ≃ ↥(sphere (0 : ℂ) 1) :=
    { toFun := fun x => ⟨E.symm x, mem_sphere_zero_iff_norm.mpr
        ((E.symm.norm_map _).trans (mem_sphere_zero_iff_norm.mp x.prop))⟩
      invFun := fun z => ⟨E z, mem_sphere_zero_iff_norm.mpr
        ((E.norm_map _).trans (mem_sphere_zero_iff_norm.mp z.prop))⟩
      left_inv := fun _ => Subtype.ext (E.apply_symm_apply _)
      right_inv := fun _ => Subtype.ext (E.symm_apply_apply _) }
  exact (show S1 ≃ₜ ↥(sphere (0 : ℂ) 1) from
    ⟨e, (E.symm.continuous.comp continuous_subtypeVal).subtype_mk _,
      (E.continuous.comp continuous_subtypeVal).subtype_mk _⟩)

abbrev Period := ↥(AddSubgroup.zmultiples (2 * π))

def circlePi (x : Circle) : FundamentalGroup Circle x ≃* Multiplicative Period := by
  let h := Circle.isAddQuotientCoveringMap_exp
  let y := (h.toIsQuotientMap.surjective x).choose
  exact (h.fundamentalGroupEquiv (x := x)
    ⟨y, (h.toIsQuotientMap.surjective x).choose_spec⟩).trans MulOpposite.opMulEquiv.symm

variable {X : Type*} [TopologicalSpace X]

/-- Winding of the angular coordinate, measured in periods of the exponential. -/
def winding (f : X ≃ₕ S1) (x : X) : FundamentalGroup X x ≃* Multiplicative Period := by
  let e := f.trans roundCircle.toHomotopyEquiv
  exact (MulEquiv.ofBijective _ (equiv_bijective e x)).trans (circlePi (e x))

def turn : Multiplicative Period := Multiplicative.ofAdd
  ⟨2 * π, AddSubgroup.mem_zmultiples _⟩

def generator (f : X ≃ₕ S1) (x : X) : FundamentalGroup X x :=
  (winding f x).symm turn

theorem generates (f : X ≃ₕ S1) (x : X) :
    ∀ γ, ∃ n : ℤ, generator f x ^ n = γ := by
  intro γ
  obtain ⟨n, hn⟩ := (winding f x γ).toAdd.prop
  refine ⟨n, (winding f x).injective ?_⟩
  rw [map_zpow, generator, MulEquiv.apply_symm_apply]
  exact congrArg Multiplicative.ofAdd (Subtype.ext hn)

end PiHandle
