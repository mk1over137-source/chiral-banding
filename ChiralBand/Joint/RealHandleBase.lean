-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.CapMeshCoverBounds
public import ChiralBand.Joint.CapMeshComponents
public import ChiralBand.Joint.FilledCompact

@[expose] public section

/-!
# A polar presentation of a two-handle adjunction

The transverse closed disk is a square. For each handle use the cone on the round
circle for the core disk. At radius zero only the angle is forgotten. At radius
one the whole attaching solid torus is glued to the outgoing collar face.
The quotient topology and the point identifications are the input data.
-/
noncomputable section
open Topology unitInterval
namespace CapHomology.RealHandle

abbrev Disk := I × I
abbrev Face (k : ℕ) := (Fin k × Disk) × S1

/-- Polar coordinates for the ordinary adjunction along disjoint solid tori. -/
structure Adjunction (W L : Type) [TopologicalSpace W] [TopologicalSpace L] (k : ℕ) where
  collar : C(L × I, W)
  attach : C(Face k,L)
  handle : C(Face k × I,W)
  quotient : IsQuotientMap (Sum.elim collar handle)
  embedded : Function.Injective collar
  solidTori : IsEmbedding attach
  seam : ∀ x z r, collar x = handle (z,r) ↔ x = (attach z, 1) ∧ r = 1
  polar : ∀ z r z' r', handle (z,r) = handle (z',r') ↔
    r = r' ∧ z.1 = z'.1 ∧ (r = 0 ∨ z.2 = z'.2)

section
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem restrictQuotient {f : X → Y} (hf : IsQuotientMap f)
    {S : Set Y} {q : Z → S} (hc : Continuous q)
    (j : Z → X) (hj : IsOpenMap j) (comm : ∀ z, f (j z) = q z)
    (full : ∀ x, f x ∈ S → ∃ z, j z = x) : IsQuotientMap q := by
  constructor
  · refine .of_isOpen_preimage_iff_isOpen fun s => ⟨fun hs => ?_, fun hs => hs.preimage hc⟩
    have eq : f ⁻¹' (Subtype.val '' s) = j '' (q ⁻¹' s) := by
      ext x
      constructor
      · rintro ⟨y,hy,he⟩
        obtain ⟨z,rfl⟩ := full x (he ▸ y.property)
        have h : q z = y := Subtype.ext ((comm z).symm.trans he.symm)
        exact ⟨z,show q z ∈ s from h.symm ▸ hy, rfl⟩
      · rintro ⟨z,hz,rfl⟩
        exact ⟨q z,hz,(comm z).symm⟩
    have ho := hf.isCoinducing.isOpen_preimage.mp (eq.symm ▸ hj _ hs :
      IsOpen (f ⁻¹' (Subtype.val '' s)))
    simpa using ho.preimage (continuous_subtypeVal : Continuous (Subtype.val : S → Y))
  · intro y
    obtain ⟨x,hx⟩ := hf.surjective y
    obtain ⟨z,rfl⟩ := full x (hx.symm ▸ y.property)
    exact ⟨z,Subtype.ext ((comm z).symm.trans hx)⟩

theorem lift_apply {q : C(X,Y)} (hq : IsQuotientMap q) (g : C(X,Z))
    (hf : Function.FactorsThrough g q) (x : X) : hq.lift g hf (q x) = g x :=
  DFunLike.congr_fun (hq.lift_comp g hf) x

end
namespace Adjunction
variable {W L : Type} [TopologicalSpace W] [TopologicalSpace L] {k : ℕ} (A : Adjunction W L k)

def glue : C((L × I) ⊕ (Face k × I),W) :=
  ⟨_, A.collar.continuous.sumElim A.handle.continuous⟩

theorem quotientGlue : IsQuotientMap A.glue := A.quotient

def preRadius (L : Type) [TopologicalSpace L] (k : ℕ) :
    C((L × I) ⊕ (Face k × I),I) :=
  ⟨Sum.elim (fun _ => 1) Prod.snd, continuous_const.sumElim continuous_snd⟩

theorem radiusFactors : Function.FactorsThrough (preRadius L k) A.glue := by
  rintro (x|⟨z,r⟩) (y|⟨w,s⟩) h
  · rfl
  · exact ((A.seam x w s).mp h).2.symm
  · exact ((A.seam y z r).mp h.symm).2
  · exact ((A.polar z r w s).mp h).1

def radius : C(W,I) := A.quotientGlue.lift _ A.radiusFactors

@[simp] theorem radius_collar (x : L × I) : A.radius (A.collar x) = 1 :=
  lift_apply A.quotientGlue _ A.radiusFactors (Sum.inl x)

@[simp] theorem radius_handle (z : Face k) (r : I) : A.radius (A.handle (z,r)) = r :=
  lift_apply A.quotientGlue _ A.radiusFactors (Sum.inr (z,r))

def U : Set W := {x | 0 < A.radius x}
def V : Set W := {x | A.radius x < 1}

theorem openU : IsOpen A.U := isOpen_lt continuous_const A.radius.continuous
theorem openV : IsOpen A.V := isOpen_lt A.radius.continuous continuous_const

theorem union : A.U ∪ A.V = Set.univ := by
  ext x
  refine iff_true_intro ?_
  rcases lt_or_ge 0 (A.radius x) with h|h
  · exact Or.inl h
  · exact Or.inr (h.trans_lt zero_lt_one)

end Adjunction
end CapHomology.RealHandle
