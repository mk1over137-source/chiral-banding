-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.CapHomologyCircle
public import ChiralBand.Joint.LensTowerCyclic
public import ChiralBand.Joint.CapCore

@[expose] public section

/-! # Rank bounds from surjectivity

Upper bounds on rational Betti numbers require only surjectivity of certain
comparison maps, all in degrees one and two. Neither excision in arbitrary
degrees nor injectivity on homology is needed. -/
noncomputable section
namespace CapHomology
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Simplicial

structure AtMost (A : V) (k : ℕ) : Prop where
  finite : Module.Finite ℚ A
  rank : Module.finrank ℚ A ≤ k

namespace AtMost
variable {A B : V} {m n : ℕ}

theorem quotient (h : AtMost A m) (f : A ⟶ B) [Epi f] : AtMost B m := by
  have := h.finite
  have ep := (ModuleCat.epi_iff_surjective f).mp (inferInstanceAs (Epi f))
  exact ⟨Module.Finite.of_surjective f.hom ep,
    (LinearMap.finrank_le_finrank_of_surjective (f := f.hom) ep).trans h.rank⟩

theorem transport (h : AtMost A m) (e : B ≅ A) : AtMost B m := h.quotient e.inv

theorem sum (h : AtMost A m) (k : AtMost B n) : AtMost (A ⊞ B) (m+n) := by
  have := h.finite
  have := k.finite
  refine AtMost.transport ?_ (ModuleCat.biprodIsoProd A B)
  exact ⟨inferInstanceAs (Module.Finite ℚ (A × B)),
    (Module.finrank_prod (R := ℚ) (M := A) (M' := B)).le.trans (Nat.add_le_add h.rank k.rank)⟩

end AtMost

/-- Injecting into the kernel of an epimorphism from a plane to a line gives
dimension at most one. -/
theorem kernelBound {A B : V} (u : A ⟶ B) (v : B ⟶ Q) [Mono u] [Epi v]
    (t : B ≅ ModuleCat.of ℚ (ℚ × ℚ)) (zero : u ≫ v = 0) : AtMost A 1 := by
  have h := (ModuleCat.mono_iff_injective u).mp (inferInstanceAs (Mono u))
  have := Module.Finite.equiv t.toLinearEquiv.symm
  have hb : Module.finrank ℚ B = 2 := t.toLinearEquiv.finrank_eq.trans
    (show Module.finrank ℚ (ℚ × ℚ) = 2 by simp [Module.finrank_prod])
  have hv := v.hom.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr ((ModuleCat.epi_iff_surjective _).mp (inferInstanceAs (Epi v))),
    finrank_top, hb, show Module.finrank ℚ Q = 1 from Module.finrank_self ℚ] at hv
  have le : LinearMap.range u.hom ≤ LinearMap.ker v.hom := by
    rintro _ ⟨x,rfl⟩
    exact ConcreteCategory.congr_hom zero x
  refine ⟨Module.Finite.of_injective u.hom h, ?_⟩
  rw [(LinearEquiv.ofInjective u.hom h).finrank_eq]
  exact (Submodule.finrank_mono le).trans (by omega)

def aug (U : TopCat.{0}) : (chains U).homology 0 ⟶ Q := U.singularHomology₀ε Q

theorem epi_point {U W : TopCat.{0}} (i : U ⟶ W) [Nonempty U] :
    Epi (homologyMap (singular.map i) 0 ≫ aug W) := by
  let x : TopCat.toSSet.obj U _⦋0⦌ := TopCat.toSSetObj₀Equiv.symm (Classical.arbitrary U)
  have h : Epi (point x ≫ homologyMap (SSet.chainComplexMap (TopCat.toSSet.map i) Q) 0 ≫
      (TopCat.toSSet.obj W).homology₀ε Q) := by
    rw [← Category.assoc, point_map, point_ε]
    infer_instance
  change Epi (point x ≫ homologyMap (singular.map i) 0 ≫ aug W) at h
  exact epi_of_epi (point x) _

/-- The connecting map lands inside the kernel of augmentation through
the first half of the cover. This uses no homology of the union. -/
theorem pushOneBound {L W E : TopCat.{0}} (i : L ⟶ W) (j : L ⟶ E) [Mono i]
    [Nonempty L] [ContractibleSpace W] [ContractibleSpace E]
    (t : (chains L).homology 0 ≅ ModuleCat.of ℚ (ℚ × ℚ)) :
    AtMost ((pushout (singular.map i) (singular.map j)).homology 1) 1 := by
  have s := glueExact (singular.map i) (singular.map j)
  have z : IsZero ((glueSequence (singular.map i) (singular.map j)).X₂.homology 1) :=
    sumZero 1 (contractibleHomology W 1 one_ne_zero) (contractibleHomology E 1 one_ne_zero)
  let u : (pushout (singular.map i) (singular.map j)).homology 1 ⟶ (chains L).homology 0 :=
    s.δ 1 0 rfl
  have hu : Mono u := s.mono_δ 1 0 rfl z
  have hv := epi_point i
  apply kernelBound u (homologyMap (singular.map i) 0 ≫ aug W) t
  have e : homologyMap (singular.map i) 0 =
      homologyMap (glueSequence (singular.map i) (singular.map j)).f 0 ≫
        homologyMap (biprod.fst : chains W ⊞ chains E ⟶ _) 0 := by
    change homologyMap (singular.map i) 0 =
      homologyMap (biprod.lift (singular.map i) (-singular.map j)) 0 ≫
        homologyMap biprod.fst 0
    rw [← homologyMap_comp, biprod.lift_fst]
  have hu' : u ≫ homologyMap (biprod.lift (singular.map i) (-singular.map j)) 0 = 0 :=
    s.δ_comp 1 0 rfl
  change homologyMap (singular.map i) 0 =
    homologyMap (biprod.lift (singular.map i) (-singular.map j)) 0 ≫ homologyMap biprod.fst 0 at e
  rw [← Category.assoc, e, ← Category.assoc, hu', Limits.zero_comp, Limits.zero_comp]

open Cuts SphereCuts

/-- Every class of degree n has a representative from the two pieces.
There is no requirement on whether different small cycles become homologous. -/
def SmallAt {X : Type} [TopologicalSpace X] (a b : X) (n : ℕ) : Prop :=
  Epi (homologyMap (Cuts.comparison a b) n)

/-- Five surjections in low degrees, on the spheres S¹, S² and S³. They are proved in
Joint/CapMeshSpheres.lean. -/
def SmallSpheres : Prop :=
  ∃ (a : S1) (b : S2) (c : LensTower.S3), SmallAt a (-a) 1 ∧
    SmallAt b (-b) 1 ∧ SmallAt b (-b) 2 ∧ SmallAt c (-c) 1 ∧ SmallAt c (-c) 2

theorem circleBound (a : S1) (ha : SmallAt a (-a) 1) :
    AtMost ((chains (TopCat.of S1)).homology 1) 1 := by
  have : Fact (Module.finrank ℝ (R 2) = 1 + 1) := ⟨by simp [R]⟩
  have h₁ := (chart 1 a).contractibleSpace
  have h₂ := (chart 1 (-a)).contractibleSpace
  let f := (overlapChart 1 a).toHomotopyEquiv.trans punctureToZeroSphere
  have ne : Nonempty (overlap a (-a)) :=
    ⟨f.invFun ⟨(1 : ℝ), by simp⟩⟩
  unfold SmallAt at ha
  exact (pushOneBound (left a (-a)) (right a (-a))
    (homologyIso f 0 ≪≫ zeroSphereIso)).quotient (homologyMap (Cuts.comparison a (-a)) 1)

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ)
  [Fact (Module.finrank ℝ E = n + 1)] (a : SphereCuts.unit E)

theorem smallFirst (hn : 1 < n) (h : SmallAt a (-a) 1) :
    IsZero ((chains (TopCat.of (SphereCuts.unit E))).homology 1) := by
  have := (chart n a).contractibleSpace
  have := (chart n (-a)).contractibleSpace
  have := overlapConnected n a hn
  unfold SmallAt at h
  exact IsZero.of_epi (homologyMap (Cuts.comparison a (-a)) 1)
    (push_one (left a (-a)) (right a (-a)))

def lowShift :
    (chains (TopCat.of (SphereCuts.unit (R n)))).homology 1 ⟶
      (chains (TopCat.of (SphereCuts.unit E))).homology 2 := by
  have := (chart n a).contractibleSpace
  have := (chart n (-a)).contractibleSpace
  exact (homologyIso (overlapEquiv n a) 1).inv ≫
    (push_two (left a (-a)) (right a (-a))).inv ≫ homologyMap (Cuts.comparison a (-a)) 2

theorem lowEpi (h : SmallAt a (-a) 2) : Epi (lowShift n a) := by
  unfold SmallAt at h
  unfold lowShift
  infer_instance

end

open scoped LensTower

theorem ends_and_caps (s : SmallSpheres) :
    EndVanishing (chains (TopCat.of LensTower.L3)) ∧
    EndVanishing (chains (TopCat.of LensTower.L9)) ∧
    ∀ n, AtMost ((chains (TopCat.of (DiskCaps.Cap n))).homology 2) 1 := by
  obtain ⟨a,b,c,ha,hb,hb',hc,hc'⟩ := s
  have : Fact (Module.finrank ℝ LensTower.V = 3 + 1) := ⟨LensTower.dimV⟩
  have : Fact (Module.finrank ℝ (R 3) = 2 + 1) := ⟨by simp [R]⟩
  have ie := lowEpi 3 c hc'
  have je := lowEpi 2 b hb'
  have h : EndVanishing (chains (TopCat.of LensTower.S3)) :=
    ⟨smallFirst 3 c (by decide) hc,
      IsZero.of_epi (lowShift 3 c) (smallFirst 2 b (by decide) hb)⟩
  exact ⟨quotient_end LensTower.covering3 h, quotient_end LensTower.covering9 h,
    fun n => ((circleBound a ha).quotient (lowShift 2 b)).transport (capSphereIso n 2)⟩

open LensTower DiskCaps

end CapHomology
