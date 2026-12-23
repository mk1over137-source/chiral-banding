-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.GlueCoverBase

@[expose] public section

/-! Two disjoint copies of a cover, and the cartesian squares used to cap two faces. -/
noncomputable section
namespace GlueCover
open Topology LensTower

variable {L W L' W' : Type} [TopologicalSpace L] [TopologicalSpace W]
    [TopologicalSpace L'] [TopologicalSpace W']

def two (q : C(L',L)) : C(Fin 2 × L',Fin 2 × L) :=
  ⟨fun z => (z.1,q z.2),continuous_fst.prodMk (q.continuous.comp continuous_snd)⟩

@[simp] theorem two_apply (q : C(L',L)) (i : Fin 2) (x : L') :
    two q (i,x) = (i,q x) := rfl

def both (f : Fin 2 → C(L,W)) : C(Fin 2 × L,W) :=
  ⟨fun z => f z.1 z.2,continuous_prod_of_discrete_left.mpr (fun i => (f i).continuous)⟩

@[simp] theorem both_apply (f : Fin 2 → C(L,W)) (i : Fin 2) (x : L) :
    both f (i,x) = f i x := rfl

def forget (L : Type) [TopologicalSpace L] : C(Fin 2 × L,L) :=
  ⟨Prod.snd,continuous_snd⟩

def twoPull (q : C(L',L)) : (Fin 2 × L') ≃ₜ Pull (forget L) q where
  toFun z := ⟨(two q z,z.2),rfl⟩
  invFun z := (z.val.1.1,z.val.2)
  left_inv _ := rfl
  right_inv z := Subtype.ext (Prod.ext (Prod.ext rfl z.prop.symm) rfl)
  continuous_toFun := ((two q).continuous.prodMk continuous_snd).subtype_mk _
  continuous_invFun := ((continuous_fst.comp continuous_fst).prodMk continuous_snd).comp
    continuous_subtypeVal

variable {q : C(L',L)} {p : C(W',W)}

theorem twoCover (hq : IsCoveringMap q) : IsCoveringMap (two q) :=
  (Pull.covering (forget L) hq).comp_homeomorph (twoPull q)

theorem twoCartesian (q : C(L',L)) : Cartesian (forget L') (forget L) (two q) q where
  comm _ := rfl
  fiber x y e := by
    refine ⟨(x.1,y),⟨Prod.ext rfl e.symm,rfl⟩,?_⟩
    exact fun z hz => Prod.ext (congrArg (Prod.fst : Fin 2 × L → Fin 2) hz.1) hz.2

theorem twoDegree (dq : ∀ y, Nat.card (q ⁻¹' {y}) = 3) (x : Fin 2 × L) :
    Nat.card (two q ⁻¹' {x}) = 3 :=
  (twoCartesian q).degree 3 dq x

theorem Cartesian.two {f' : C(L',W')} {f : C(L,W)} (h : Cartesian f' f q p) :
    Cartesian (two f') (two f) (two q) (two p) where
  comm z := Prod.ext rfl (h.comm z.2)
  fiber := by
    rintro ⟨i,x⟩ ⟨j,y⟩ e
    obtain ⟨rfl,hxy⟩ := Prod.mk.inj (show (i,f x) = (j,p y) from e)
    obtain ⟨z,⟨hz,he⟩,hu⟩ := h.fiber x y hxy
    refine ⟨(i,z),⟨Prod.ext rfl hz,Prod.ext rfl he⟩,?_⟩
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    exact Prod.ext (congrArg (Prod.fst : Fin 2 × L → Fin 2) ha)
      (hu b ⟨congrArg Prod.snd ha,congrArg Prod.snd hb⟩)

theorem bothCartesian {f' : Fin 2 → C(L',W')} {f : Fin 2 → C(L,W)}
    (h : ∀ i, Cartesian (f' i) (f i) q p) :
    Cartesian (both f') (both f) (two q) p where
  comm z := (h z.1).comm z.2
  fiber := by
    rintro ⟨i,x⟩ y e
    obtain ⟨z,⟨hz,he⟩,hu⟩ := (h i).fiber x y e
    refine ⟨(i,z),⟨Prod.ext rfl hz,he⟩,?_⟩
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    obtain ⟨rfl,hy⟩ := Prod.mk.inj (show (a,q b) = (i,x) from ha)
    exact Prod.ext rfl (hu b ⟨hy,hb⟩)

end GlueCover
