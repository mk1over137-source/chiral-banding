-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.Pinch
public import ChiralBand.Joint.CapGlued

@[expose] public section

/-! Pinching commutes with the cyclic covering after coning the end projection.
The quotient cone projection has an exceptional fibre at the vertex. -/
noncomputable section
namespace Chiral.Pinch
open DoubleCyl GlueCover
open scoped unitInterval

variable {L W A L' W' A' : Type}
  [TopologicalSpace L] [TopologicalSpace W] [TopologicalSpace A]
  [TopologicalSpace L'] [TopologicalSpace W'] [TopologicalSpace A']
  {f : C(Fin 2 × L,W)} {g : C(L,A)} {f' : C(Fin 2 × L',W')} {g' : C(L',A')}
  {q : C(L',L)} {p : C(W',W)} {r : C(A',A)}
  (h : Cartesian f' f (two q) p) (k : Cartesian g' g q r)

def coneMap : C(Cone g',Cone g) :=
  desc (pt L') g' (ContinuousMap.const _ (vertex g))
    ⟨right (pt L) g ∘ r,(right_cont _ _).comp r.continuous⟩
    ⟨fun z => mid (pt L) g (q z.1,z.2),
      (mid_cont _ _).comp ((q.continuous.comp continuous_fst).prodMk continuous_snd)⟩
    (by intro l; rw [ContinuousMap.coe_mk,mid_zero]; rfl)
    (by intro l; simp [k.comm])

@[simp] theorem coneMap_vertex : coneMap k (vertex g') = vertex g := rfl

@[simp] theorem coneMap_right (a : A') :
    coneMap k (right (pt L') g' a) = right (pt L) g (r a) := rfl

@[simp] theorem coneMap_mid (l : L') (t : I) :
    coneMap k (mid (pt L') g' (l,t)) = mid (pt L) g (q l,t) := desc_mid _ _ _ _ _ _ _ _

@[simp] theorem coneMap_center (l : L') (t : J) :
    coneMap k (center (pt L') g' l t) = center (pt L) g (q l) t := by
  rw [← mid_center,coneMap_mid,mid_center]

theorem square (i : Fin 2) :
    (pinch f g i).comp (project h k.two) = (coneMap k).comp (pinch f' g' i) := by
  ext x
  apply DoubleCyl.cases f' (two g') x
  · intro w; rfl
  · rintro ⟨j,a⟩
    by_cases e : j = i <;> simp [e]
  · rintro ⟨j,l⟩ t
    by_cases e : j = i <;> simp [e]

end Chiral.Pinch

namespace Chiral.Cap
open LensTower LensTower.Cyclic FreePlug GlueCover Pinch
variable (R : SmoothData) {b : R.surgery.trace.W}
  (χ : FundamentalGroup R.surgery.trace.W b →* Deck) (hs : Function.Surjective χ)

abbrev basePinch (i : Fin 2) : C(Base R,Cone lowRim) :=
  pinch (both (bottom R.surgery.trace)) lowRim i

abbrev topPinch (i : Fin 2) : C(Top R χ hs,Cone rim) :=
  pinch (both (ends R χ hs)) rim i

def coneProjection : C(Cone rim,Cone lowRim) := coneMap capSquare

theorem pinch_square (i : Fin 2) :
    (basePinch R i).comp (projection R χ hs) =
      coneProjection.comp (topPinch R χ hs i) :=
  square (squares R χ hs) capSquare i

end Chiral.Cap
