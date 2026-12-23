-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.VanInner
public import ChiralBand.Joint.VanOuter
public import ChiralBand.Joint.PinchNest

@[expose] public section

/-! The projective map on the shell extends over the three inner
spheres coned to a single point. On the remaining boundary, its pullback
along the degree-three quotient is exactly the twisted Hopf map. -/
noncomputable section
namespace FreePlug.Van
open LensTower
open scoped ComplexConjugate unitInterval
open DoubleCyl Chiral.Pinch Chiral.Pinch.Hopf

def sweep : C(Seams × I,↥Proj.line) :=
  ⟨fun x => contraction x.1.1 (x.2,x.1.2),by
    have h : Continuous (fun y : Fin 3 × (I × S3) => contraction y.1 y.2) :=
      continuous_prod_of_discrete_left.mpr fun i => (contraction i).continuous
    exact h.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))⟩

def coned : C(Cone (seams inner),↥Proj.line) :=
  desc (pt Seams) (seams inner) (ContinuousMap.const _ pole) ruling sweep
    (fun x => (contraction x.1).map_zero_left x.2)
    (fun x => (contraction x.1).map_one_left x.2)

theorem coned_outer (x : S3) : coned (shellOuter (q3 x)) = hopf (doubleMap x) :=
  ruling_outer x

end FreePlug.Van
