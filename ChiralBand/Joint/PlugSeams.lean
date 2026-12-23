-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.FreePlugShell

@[expose] public section

noncomputable section
namespace FreePlug
open Topology LensTower

def Seams := Fin 3 × S3
instance : TopologicalSpace Seams := inferInstanceAs (TopologicalSpace (Fin 3 × S3))
instance : CompactSpace Seams := inferInstanceAs (CompactSpace (Fin 3 × S3))
instance : T2Space Seams := inferInstanceAs (T2Space (Fin 3 × S3))
instance : MulAction H Seams where
  smul h x := (x.1,twist h x.2)
  one_smul x := Prod.ext rfl (twist_one x.2)
  mul_smul h k x := Prod.ext rfl (twist_mul h k x.2)
instance : ContinuousConstSMul H Seams where
  continuous_const_smul h := continuous_fst.prodMk ((twist_cont h).comp continuous_snd)
instance : IsCancelSMul H Seams where
  right_cancel' h k x e := twist_free h k x.2 (congrArg Prod.snd e)

def seams {X : Type} [TopologicalSpace X] (m : Fin 3 → C(S3,X)) : C(Seams,X) :=
  ⟨fun x => m x.1 x.2,continuous_prod_of_discrete_left.mpr fun i => (m i).continuous⟩

end FreePlug
