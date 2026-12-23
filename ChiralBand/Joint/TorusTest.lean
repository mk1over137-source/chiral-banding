-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.ActualFillings
public import ChiralBand.Joint.FillingMark
public import ChiralBand.Joint.TestsPositive

@[expose] public section

/-! A vanishing product for the marked square of the exterior gives the character of
the trace (`from_product`). -/
noncomputable section
namespace Chiral
open CapHomology.RealHandle LensTower LensTower.Cyclic Exterior

def Vanishing (M : Dual.Pair) : Prop :=
  ∃ r : Path point point, Path.Homotopic.Quotient.mk r = Dual.angularTurn.toPath ∧
    ∀ a b : Weight M.X, a.cup b (Dual.torus M.j r) = 0

theorem from_product (M : Dual.Pair) (h : Vanishing M) : M.trace.HasCharacter := by
  obtain ⟨r,hr,hs⟩ := h
  let s := Dual.torus M.j r
  let u : Longitude (M.trace.A false) (horiz s 0) :=
    M.F.longitude _ rfl r hr _ (by
      intro t
      change M.j (r 0,r t) = _
      rw [r.source])
  let v : Longitude (M.trace.A true) (vert s 0) :=
    M.G.longitude _ rfl r hr _ (by
      intro t
      change M.j (r t,r 0) = M.j (r t,point)
      rw [r.source])
  obtain ⟨α,hα⟩ := connectedLensCharacter ((M.trace.A false).attachingCircle u.d u.t)
  obtain ⟨β,hβ⟩ := connectedLensCharacter ((M.trace.A true).attachingCircle v.d v.t)
  have hz : (weight α u.f).w (vert s 0) = 0 :=
    EdgeWeight.trivial α u.f _ (M.F.diskLoop _ rfl r)
  have hv : vert s 1 = vert s 0 := by
    ext1 t
    change M.j (r t,r 1) = M.j (r t,r 0)
    rw [r.source,r.target]
  have he : (weight α u.f).cup (weight β v.f) s = 0 := hs _ _
  rw [Weight.cup,hz,zero_mul,sub_zero,hv] at he
  exact (mul_eq_zero.mp he).elim (Exterior.extend u α hα) (Exterior.extend v β hβ)

end Chiral
