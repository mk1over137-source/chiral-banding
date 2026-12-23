-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.CapHomologySphere

@[expose] public section

noncomputable section
namespace CapHomology
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Simplicial

section HZero

variable {A B : SSet.{0}} (f : A ⟶ B)

def point (x : A _⦋0⦌) : Q ⟶ A.homology Q 0 :=
  (A.chainComplex Q).liftCycles (A.ιChainComplex x) 0 (by simp) (by simp) ≫
    (A.chainComplex Q).homologyπ 0

theorem point_ε (x : A _⦋0⦌) : point x ≫ A.homology₀ε Q = 𝟙 Q := by
  rw [point, Category.assoc]
  exact SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε A Q x

theorem point_map (x : A _⦋0⦌) :
    point x ≫ homologyMap (SSet.chainComplexMap f Q) 0 = point (f.app _ x) := by
  rw [point, Category.assoc, homologyπ_naturality, ← Category.assoc,
    liftCycles_comp_cyclesMap, SSet.ι_chainComplexMap_f]
  rfl

theorem mono_zero_ss (x : A _⦋0⦌) [IsIso (A.homology₀ε Q)] :
    Mono (homologyMap (SSet.chainComplexMap f Q) 0) := by
  have ep : Epi (point x) := by
    have : IsIso (point x ≫ A.homology₀ε Q) := by rw [point_ε]; infer_instance
    have := IsIso.of_isIso_comp_right (point x) (A.homology₀ε Q)
    infer_instance
  have eq : homologyMap (SSet.chainComplexMap f Q) 0 ≫ B.homology₀ε Q =
      A.homology₀ε Q := by
    rw [← cancel_epi (point x), ← Category.assoc, point_map, point_ε, point_ε]
  have : Mono (homologyMap (SSet.chainComplexMap f Q) 0 ≫ B.homology₀ε Q) := by
    rw [eq]
    infer_instance
  exact mono_of_mono _ (B.homology₀ε Q)

theorem mono_zero {U W : TopCat.{0}} (i : U ⟶ W) [PathConnectedSpace U] :
    Mono (homologyMap (singular.map i) 0) := by
  have : IsIso ((TopCat.toSSet.obj U).homology₀ε Q) :=
    inferInstanceAs (IsIso (U.singularHomology₀ε Q))
  exact mono_zero_ss (TopCat.toSSet.map i) (TopCat.toSSetObj₀Equiv.symm (Classical.arbitrary U))

end HZero

def glueSequence {L W E : Chain} (i : L ⟶ W) (j : L ⟶ E) :=
  (IsPushout.of_hasPushout i j).shortComplex

theorem glueExact {L W E : Chain} (i : L ⟶ W) (j : L ⟶ E) [Mono i] :
    (glueSequence i j).ShortExact := by
  have s := IsPushout.of_hasPushout i j
  have hm : Mono s.shortComplex.f := by
    change Mono (biprod.lift i (-j))
    have : Mono (biprod.lift i (-j) ≫ biprod.fst) := by rw [biprod.lift_fst]; infer_instance
    exact mono_of_mono _ biprod.fst
  exact ShortComplex.ShortExact.mk' s.exact_shortComplex hm s.epi_shortComplex_g

theorem sumZero {W E : Chain} (n : ℕ) (hW : IsZero (W.homology n))
    (hE : IsZero (E.homology n)) : IsZero ((W ⊞ E).homology n) := by
  have := preservesBinaryBiproducts_of_preservesBiproducts (homologyFunctor V (.down ℕ) n)
  refine IsZero.of_iso ?_ ((homologyFunctor V (.down ℕ) n).mapBiprod W E)
  rw [IsZero.iff_id_eq_zero]
  apply biprod.hom_ext
  · exact hW.eq_of_tgt _ _
  · exact hE.eq_of_tgt _ _

theorem push_one {L W E : TopCat.{0}} (i : L ⟶ W) (j : L ⟶ E) [Mono i]
    [PathConnectedSpace L] [ContractibleSpace W] [ContractibleSpace E] :
    IsZero ((pushout (singular.map i) (singular.map j)).homology 1) := by
  have s := glueExact (singular.map i) (singular.map j)
  have z : IsZero ((glueSequence (singular.map i) (singular.map j)).X₂.homology 1) :=
    sumZero 1 (contractibleHomology W 1 one_ne_zero) (contractibleHomology E 1 one_ne_zero)
  have := s.mono_δ 1 0 rfl z
  have hm := mono_zero i
  apply IsZero.of_mono_eq_zero (s.δ 1 0 rfl)
  have : Mono (homologyMap (glueSequence (singular.map i) (singular.map j)).f 0) := by
    change Mono (homologyMap (biprod.lift (singular.map i) (-singular.map j)) 0)
    have : Mono (homologyMap (biprod.lift (singular.map i) (-singular.map j)) 0 ≫
        homologyMap biprod.fst 0) := by
      rw [← homologyMap_comp, biprod.lift_fst]
      exact hm
    exact mono_of_mono _ (homologyMap biprod.fst 0)
  exact zero_of_comp_mono _ (s.δ_comp 1 0 rfl)

def push_two {L W E : TopCat.{0}} (i : L ⟶ W) (j : L ⟶ E) [Mono i]
    [ContractibleSpace W] [ContractibleSpace E] :
    (pushout (singular.map i) (singular.map j)).homology 2 ≅ (chains L).homology 1 :=
  (glueExact (singular.map i) (singular.map j)).δIso 2 1 rfl
    (sumZero 2 (contractibleHomology W 2 (by decide)) (contractibleHomology E 2 (by decide)))
    (sumZero 1 (contractibleHomology W 1 one_ne_zero) (contractibleHomology E 1 one_ne_zero))

namespace Cuts

variable {X : Type} [TopologicalSpace X] (a b : X)

abbrev puncture := ↥({a}ᶜ : Set X)
abbrev overlap := {z : puncture a // z.val ≠ b}
def left : TopCat.of (overlap a b) ⟶ TopCat.of (puncture a) :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtypeVal⟩
def right : TopCat.of (overlap a b) ⟶ TopCat.of (puncture b) :=
  TopCat.ofHom ⟨fun z => ⟨z.val.val,z.prop⟩,
    (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _⟩
def into : TopCat.of (puncture a) ⟶ TopCat.of X :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtypeVal⟩

instance : Mono (left a b) :=
  (TopCat.mono_iff_injective _).mpr Subtype.val_injective

/-- The comparison from the sum of chains small for the two-puncture cover
to all singular chains. -/
def comparison :
    pushout (singular.map (left a b)) (singular.map (right a b)) ⟶ chains (TopCat.of X) :=
  pushout.desc (singular.map (into a)) (singular.map (into b)) (by
    rw [← singular.map_comp, ← singular.map_comp]
    rfl)

end Cuts

namespace SphereCuts
open Cuts Metric

abbrev R (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev unit (E : Type) [NormedAddCommGroup E] := ↥(sphere (0 : E) 1)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ)
  [Fact (Module.finrank ℝ E = n + 1)] (a : unit E)

def chart : puncture a ≃ₜ R n :=
  (Homeomorph.setCongr (stereographic'_source (n := n) a).symm).trans
    ((stereographic' n a).toHomeomorphSourceTarget.trans
      ((Homeomorph.setCongr (stereographic'_target a)).trans (Homeomorph.Set.univ _)))

theorem opposite : -a ≠ a := by
  intro h
  have hh : -(a.val) = a.val := congrArg Subtype.val h
  have hneg : (-1 : ℝ) • a.val = (1 : ℝ) • a.val := by rw [neg_one_smul, one_smul, hh]
  have := smul_left_injective ℝ (ne_zero_of_mem_unit_sphere a) hneg
  norm_num at this

def other : puncture a := ⟨-a, opposite a⟩

theorem chart_zero : chart n a (other a) = 0 := by
  change (OrthonormalBasis.fromOrthogonalSpanSingleton n (ne_zero_of_mem_unit_sphere a)).repr
    (stereographic (norm_eq_of_mem_sphere a) (-a)) = 0
  rw [stereographic_apply_neg, map_zero]

def overlapChart : overlap a (-a) ≃ₜ puncture (0 : R n) :=
  (chart n a).subtype (fun x => by
    change x.val ≠ -a ↔ chart n a x ≠ 0
    rw [← chart_zero n a, (chart n a).injective.ne_iff]
    exact not_congr ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩)

theorem overlapConnected (hn : 1 < n) : PathConnectedSpace (overlap a (-a)) := by
  have : PathConnectedSpace (puncture (0 : R n)) :=
    isPathConnected_iff_pathConnectedSpace.mp
      (isPathConnected_compl_singleton_of_one_lt_rank
        (Module.one_lt_rank_of_one_lt_finrank
          (show 1 < Module.finrank ℝ (R n) by simpa [R] using hn)) 0)
  exact (overlapChart n a).symm.surjective.pathConnectedSpace (overlapChart n a).symm.continuous

def overlapEquiv : ContinuousMap.HomotopyEquiv (overlap a (-a)) (unit (R n)) := by
  have : ContractibleSpace (Set.Ioi (0 : ℝ)) :=
    (convex_Ioi (0 : ℝ)).contractibleSpace ⟨1, by simp⟩
  exact ((overlapChart n a).trans (homeomorphUnitSphereProd _)).toHomotopyEquiv.trans
    (((ContinuousMap.HomotopyEquiv.refl _).prodCongr
      (ContractibleSpace.hequiv_unit (Set.Ioi (0 : ℝ))).some).trans
      (Homeomorph.prodUnique _ Unit).toHomotopyEquiv)

end SphereCuts

open LensTower SphereCuts

end CapHomology
