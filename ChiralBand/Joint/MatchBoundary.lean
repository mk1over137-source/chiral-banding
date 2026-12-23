-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.DoubleTransport
public import ChiralBand.Joint.DoubleWeight
public import ChiralBand.Joint.BranchExtend

@[expose] public section

/-!
# Two-sheeted matching from boundary paths

A path in the regular part of the boundary may project to a loop even
when its two endpoints are distinct. These paths are essential here.
-/
noncomputable section
namespace MatchBoundary
open Path.Homotopic.Quotient
variable {X Y B Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace B] [TopologicalSpace Z]

def tests (m : C(Z,B)) (o : Z) : Set (FundamentalGroup B (m o)) :=
  {γ | ∃ (z : Z) (h : m z = m o) (a : Path o z), (mk a).map m = γ.toPath.cast rfl h}

def Detects (m : C(Z,B)) (o : Z) : Prop :=
  ∀ f : FundamentalGroup B (m o) →* Multiplicative (ZMod 2),
    (∀ γ ∈ tests m o, f γ = 1) → ∀ γ, f γ = 1

theorem endpoint (p : C(X,B)) (hp : IsCoveringMap p)
    (i : C(Z,X)) (hi : Function.Injective i)
    (m : C(Z,B)) (hm : p.comp i = m) {o z : Z}
    (h : m z = m o) (a : Path o z) (γ : FundamentalGroup B (m o))
    (ha : (mk a).map m = γ.toPath.cast rfl h) :
    let x : p ⁻¹' {m o} := ⟨i o, DFunLike.congr_fun hm o⟩
    hp.monodromy γ.toPath x = x ↔ z = o := by
  subst m
  let x : p ⁻¹' {p (i o)} := ⟨i o,rfl⟩
  let y : p ⁻¹' {p (i o)} := ⟨i z,h⟩
  have he : hp.monodromy γ.toPath x = y := by
    apply hp.monodromy_eq_of_map_eq ((mk a).map i)
    rw [map_comp] at ha
    exact ha
  change hp.monodromy γ.toPath x = x ↔ _
  rw [he,Subtype.ext_iff]
  exact hi.eq_iff

theorem regular [PathConnectedSpace X] [PathConnectedSpace Y]
    [LocallyPathConnectedSpace X] [LocallyPathConnectedSpace Y] [PreconnectedSpace Z]
    (p : C(X,B)) (q : C(Y,B)) (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (i : C(Z,X)) (j : C(Z,Y)) (hi : Function.Injective i) (hj : Function.Injective j)
    (m : C(Z,B)) (hm : p.comp i = m) (hn : q.comp j = m)
    (o : Z) (hd : Detects m o)
    (cx : Nat.card (p ⁻¹' {m o}) = 2) (cy : Nat.card (q ⁻¹' {m o}) = 2) :
    ∃ e : X ≃ₜ Y, (∀ t, q (e t) = p t) ∧ ∀ z, e (i z) = j z := by
  let x : p ⁻¹' {m o} := ⟨i o, DFunLike.congr_fun hm o⟩
  let y : q ⁻¹' {m o} := ⟨j o, DFunLike.congr_fun hn o⟩
  have h : ∀ γ ∈ tests m o, hp.monodromy γ.toPath x = x ↔ hq.monodromy γ.toPath y = y := by
    rintro γ ⟨z,h,a,ha⟩
    exact (endpoint p hp i hi m hm h a γ ha).trans (endpoint q hq j hj m hn h a γ ha).symm
  obtain ⟨e,he,heo⟩ := DoubleTransport.matching p q hp hq (m o) x y
    (DoubleWeight.matching p q hp hq _ x y cx cy (tests m o) hd h)
  refine ⟨e,he,?_⟩
  have hh : q ∘ (e ∘ i) = q ∘ j := by
    funext z
    exact (he _).trans ((DFunLike.congr_fun hm z).trans (DFunLike.congr_fun hn z).symm)
  exact congrFun (hq.eq_of_comp_eq (e.continuous.comp i.continuous) j.continuous hh o heo)

end MatchBoundary
