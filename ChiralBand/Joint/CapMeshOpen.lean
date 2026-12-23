-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.CapMeshLocal
public import ChiralBand.Joint.CapHomologySmall
public import ChiralBand.Joint.LensTowerCyclic
public import ChiralBand.Joint.CapCore

@[expose] public section

/-!
# Singular chains for a cover by two open sets

The pushout maps injectively in every degree. The subdivision argument
on the compact domain of each simplex gives surjectivity on second homology.
-/
noncomputable section
namespace CapHomology.OpenCover
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Simplicial

variable {X : Type} [TopologicalSpace X] (U V : Set X)

abbrev left : TopCat.of ↥(U ∩ V) ⟶ TopCat.of ↥U :=
  TopCat.ofHom ⟨fun z => ⟨z.val,z.prop.1⟩,continuous_subtypeVal.subtype_mk _⟩
abbrev right : TopCat.of ↥(U ∩ V) ⟶ TopCat.of ↥V :=
  TopCat.ofHom ⟨fun z => ⟨z.val,z.prop.2⟩,continuous_subtypeVal.subtype_mk _⟩
abbrev into : TopCat.of ↥U ⟶ TopCat.of X :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtypeVal⟩

def comparison :
    pushout (singular.map (left U V)) (singular.map (right U V)) ⟶ chains (TopCat.of X) :=
  pushout.desc (singular.map (into U)) (singular.map (into V)) (by
    rw [← singular.map_comp, ← singular.map_comp]
    rfl)

abbrev S (T : Type) [TopologicalSpace T] := TopCat.toSSet.obj (TopCat.of T)
abbrev small := pushout (singular.map (left U V)) (singular.map (right U V))
abbrev inj (t : Set X) {n : ℕ} (x : S (↥t) _⦋n⦌) : S X _⦋n⦌ :=
  (TopCat.toSSet.map (into t)).app _ x

theorem inj_injective (t : Set X) {n : ℕ} :
    Function.Injective (inj t (n := n)) := by
  intro x y e
  apply ((TopCat.of (↥t)).toSSetObjEquiv _).injective
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  exact congrArg (fun w => (TopCat.of X).toSSetObjEquiv _ w z) e

theorem seam_simplex {n : ℕ} (x : S (↥U) _⦋n⦌) (y : S (↥V) _⦋n⦌)
    (h : inj U x = inj V y) :
    ∃ z : S (↥(U ∩ V)) _⦋n⦌,
      (TopCat.toSSet.map (left U V)).app _ z = x ∧
      (TopCat.toSSet.map (right U V)).app _ z = y := by
  let f := (TopCat.of (↥U)).toSSetObjEquiv _ x
  let g := (TopCat.of (↥V)).toSSetObjEquiv _ y
  have e : ∀ z, (f z).val = (g z).val :=
    fun z => congrArg (fun w => (TopCat.of X).toSSetObjEquiv _ w z) h
  let k : C(Convexity.StdSimplex ℝ (Fin (n+1)),↥(U ∩ V)) :=
    ⟨fun z => ⟨(f z).val, (f z).prop, by rw [e]; exact (g z).prop⟩,
      f.continuous.subtypeVal.subtype_mk _⟩
  refine ⟨((TopCat.of (↥(U ∩ V))).toSSetObjEquiv _).symm k, ?_, ?_⟩
  · apply ((TopCat.of (↥U)).toSSetObjEquiv _).injective
    apply ContinuousMap.ext
    intro z
    rw [simplex_post, Equiv.apply_symm_apply]
    rfl
  · apply ((TopCat.of (↥V)).toSSetObjEquiv _).injective
    apply ContinuousMap.ext
    intro z
    rw [simplex_post, Equiv.apply_symm_apply]
    exact Subtype.ext (e z)

def lhs {n : ℕ} (x : S (↥U) _⦋n⦌) : Q ⟶ (small U V).X n :=
  (S (↥U)).ιChainComplex x ≫
    (pushout.inl (singular.map (left U V)) (singular.map (right U V))).f n

def rhs {n : ℕ} (y : S (↥V) _⦋n⦌) : Q ⟶ (small U V).X n :=
  (S (↥V)).ιChainComplex y ≫
    (pushout.inr (singular.map (left U V)) (singular.map (right U V))).f n

theorem seam_eq {n : ℕ} (x : S (↥U) _⦋n⦌) (y : S (↥V) _⦋n⦌)
    (h : inj U x = inj V y) : lhs U V x = rhs U V y := by
  obtain ⟨z,rfl,rfl⟩ := seam_simplex U V x y h
  erw [lhs, rhs, ← SSet.ι_chainComplexMap_f, ← SSet.ι_chainComplexMap_f,
    Category.assoc, Category.assoc]
  have e := congrArg (fun g => HomologicalComplex.Hom.f g n)
    (IsPushout.of_hasPushout (singular.map (left U V)) (singular.map (right U V))).w
  exact congrArg (fun g => (S (↥(U ∩ V))).ιChainComplex z ≫ g) e

theorem choose_on_simplex {n : ℕ} (s : S X _⦋n⦌) :
    ∃ u : Q ⟶ (small U V).X n, (∀ x, inj U x = s → u = lhs U V x) ∧
      (∀ y, inj V y = s → u = rhs U V y) := by
  by_cases h : ∃ x, inj U x = s
  · obtain ⟨x,rfl⟩ := h
    exact ⟨lhs U V x, fun _ e => congrArg _ (inj_injective _ e).symm,
      fun y e => seam_eq U V x y e.symm⟩
  · by_cases k : ∃ y, inj V y = s
    · obtain ⟨y,rfl⟩ := k
      exact ⟨rhs U V y, fun x e => (h ⟨x,e⟩).elim,
        fun _ e => congrArg _ (inj_injective _ e).symm⟩
    · exact ⟨0,fun x e => (h ⟨x,e⟩).elim,fun y e => (k ⟨y,e⟩).elim⟩

def splitting (n : ℕ) : (chains (TopCat.of X)).X n ⟶ (small U V).X n :=
  Sigma.desc (fun x : S X _⦋n⦌ => (choose_on_simplex U V x).choose)

theorem ι_split {n : ℕ} (s : S X _⦋n⦌) :
    (S X).ιChainComplex s ≫ splitting U V n = (choose_on_simplex U V s).choose :=
  Sigma.ι_comp_desc (f := fun _ : S X _⦋n⦌ => Q) _ s

theorem split_id (n : ℕ) :
    (comparison U V).f n ≫ splitting U V n = 𝟙 _ := by
  let i := singular.map (left U V)
  let j := singular.map (right U V)
  let ev := HomologicalComplex.eval CapHomology.V (.down ℕ) n
  have sq := (IsPushout.of_hasPushout i j).map ev
  apply sq.hom_ext
  · change (pushout.inl i j).f n ≫ _ = (pushout.inl i j).f n ≫ 𝟙 _
    have eq : pushout.inl i j ≫ comparison U V = singular.map (into U) := pushout.inl_desc _ _ _
    rw [← Category.assoc, ← HomologicalComplex.comp_f, eq, Category.comp_id]
    apply SSet.chainComplex_hom_ext (X := S (↥U)) (R := Q)
    intro x
    erw [← Category.assoc, SSet.ι_chainComplexMap_f, ι_split]
    exact (choose_on_simplex U V (inj U x)).choose_spec.1 _ rfl
  · change (pushout.inr i j).f n ≫ _ = (pushout.inr i j).f n ≫ 𝟙 _
    have eq : pushout.inr i j ≫ comparison U V = singular.map (into V) := pushout.inr_desc _ _ _
    rw [← Category.assoc, ← HomologicalComplex.comp_f, eq, Category.comp_id]
    apply SSet.chainComplex_hom_ext (X := S (↥V)) (R := Q)
    intro y
    erw [← Category.assoc, SSet.ι_chainComplexMap_f, ι_split]
    exact (choose_on_simplex U V (inj V y)).choose_spec.2 _ rfl

theorem mono_comparison (n : ℕ) : Mono ((comparison U V).f n) := by
  have : Mono ((comparison U V).f n ≫ splitting U V n) := by rw [split_id]; infer_instance
  exact mono_of_mono _ (splitting U V n)

open Mesh.Local

theorem epi (hU : IsOpen U) (hV : IsOpen V) (cov : U ∪ V = Set.univ) :
    Epi (homologyMap (comparison U V) 2) := by
  refine epi_two _ (𝟙 _) (mono_comparison U V) ?_
    (ContinuousMap.Homotopy.refl (ContinuousMap.id X))
  intro x
  have hx : x ∈ U ∪ V := cov.symm ▸ Set.mem_univ x
  rcases hx with hx|hx
  · refine ⟨U,hU,hx,?_⟩
    intro z hz
    exact throughPiece _ (𝟙 _) (into U) Topology.IsEmbedding.subtypeVal
      (pushout.inl _ _) (pushout.inl_desc _ _ _) z (fun u => ⟨⟨_,hz u⟩,rfl⟩)
  · refine ⟨V,hV,hx,?_⟩
    intro z hz
    exact throughPiece _ (𝟙 _) (into V) Topology.IsEmbedding.subtypeVal
      (pushout.inr _ _) (pushout.inr_desc _ _ _) z (fun u => ⟨⟨_,hz u⟩,rfl⟩)

end CapHomology.OpenCover
