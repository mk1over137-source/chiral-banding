-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.ModCover
public import ChiralBand.Joint.SimplexTools

@[expose] public section

noncomputable section
namespace ModHom
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Simplicial

namespace Cuts
variable {X : Type} [TopologicalSpace X] (a b : X)
abbrev S (T : Type) [TopologicalSpace T] := TopCat.toSSet.obj (TopCat.of T)

end Cuts

section
variable {A B : Chain} (p : A ⟶ B) (n : ℕ)

/-- A map from Q to the chain module is a single mod-three chain. We allow the
amount of subdivision to depend on that chain. -/
def RefinesAt : Prop := ∀ x : Q ⟶ B.X n, ∃ f : B ⟶ B,
    Nonempty (_root_.Homotopy f (𝟙 B)) ∧ ∃ y : Q ⟶ A.X n, y ≫ p.f n = x ≫ f.f n

theorem epiOfRefinesAt (hm : ∀ i, Mono (p.f i)) (h : RefinesAt p n) :
    Epi (homologyMap p n) := by
  apply (ModuleCat.epi_iff_surjective _).mpr
  intro u
  let e : Q ⟶ B.homology n :=
    ModuleCat.ofHom ((LinearMap.id : (ZMod 3) →ₗ[(ZMod 3)] (ZMod 3)).smulRight u)
  let z := Projective.factorThru e (B.homologyπ n)
  obtain ⟨f,⟨hf⟩,y,hy⟩ := h (z ≫ B.iCycles n)
  let k := (ComplexShape.down ℕ).next n
  have pk := hm k
  have dy : y ≫ A.d n k = 0 := by
    rw [← cancel_mono (p.f k), Category.assoc, ← p.comm, ← Category.assoc, hy,
      Category.assoc, f.comm, Category.assoc, ← Category.assoc (B.iCycles n),
      iCycles_d, Limits.zero_comp, Limits.comp_zero, Limits.zero_comp]
  let v := A.liftCycles y k rfl dy
  have eq : v ≫ cyclesMap p n = z ≫ cyclesMap f n := by
    rw [← cancel_mono (B.iCycles n), Category.assoc, Category.assoc, cyclesMap_i,
      cyclesMap_i, ← Category.assoc, ← Category.assoc]
    unfold v
    rw [liftCycles_i, hy]
  have e' : (v ≫ A.homologyπ n) ≫ homologyMap p n = e := by
    rw [Category.assoc, homologyπ_naturality, ← Category.assoc, eq, Category.assoc,
      ← homologyπ_naturality, hf.homologyMap_eq, homologyMap_id, Category.comp_id]
    exact Projective.factorThru_comp e _
  refine ⟨(v ≫ A.homologyπ n) (1 : (ZMod 3)), ?_⟩
  have r := ConcreteCategory.congr_hom e' (1 : (ZMod 3))
  exact r.trans (one_smul (ZMod 3) u)
end

namespace Cuts
open Filter
variable {X : Type} [TopologicalSpace X] {a b : X}

abbrev value {n : ℕ} (z : S X _⦋n⦌) :=
  (TopCat.of X).toSSetObjEquiv _ z

end Cuts

namespace Mesh
open Cuts Filter
variable {X : Type} [MetricSpace X] {n : ℕ}

/-- The span of simplices whose pairwise image distances are below ε. -/
def fine (X : Type) [MetricSpace X] (n : ℕ) (ε : ℝ) :
    Submodule (ZMod 3) (Q ⟶ (chains (TopCat.of X)).X n) :=
  Submodule.span (ZMod 3) {w | ∃ z : S X _⦋n⦌, w = (S X).ιChainComplex z ∧
    ∀ u v, dist (value z u) (value z v) < ε}

/-- Data for subdivision. Only a chain homotopy to the
identity and decay of mesh on individual simplices in degree n are needed. -/
structure Data (X : Type) [MetricSpace X] (n : ℕ) where
  op : ℕ → (chains (TopCat.of X) ⟶ chains (TopCat.of X))
  homotopy (k : ℕ) : _root_.Homotopy (op k) (𝟙 _)
  mesh (z : S X _⦋n⦌) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ k in atTop,
    (S X).ιChainComplex z ≫ (op k).f n ∈ fine X n ε

abbrev Delta (n : ℕ) := Convexity.StdSimplex ℝ (Fin (n+1))

/-- The span of the images of a simplex under contracting changes of
parameters. There is no positivity requirement on the chain coefficients. -/
def pieces (z : S X _⦋n⦌) (c : ℝ) : Submodule (ZMod 3) (Q ⟶ (chains (TopCat.of X)).X n) :=
  Submodule.span (ZMod 3) {w | ∃ (y : S X _⦋n⦌) (p : Delta n → Delta n),
    w = (S X).ιChainComplex y ∧ (∀ u, value y u = value z (p u)) ∧
    ∀ u v, dist (p u) (p v) ≤ c * dist u v}

/-- One-step data, without estimates on iterates or hypotheses on any
particular cover. -/
structure Step (X : Type) [MetricSpace X] (n : ℕ) where
  f : chains (TopCat.of X) ⟶ chains (TopCat.of X)
  homotopy : _root_.Homotopy f (𝟙 _)
  c : ℝ
  nonneg : 0 ≤ c
  lt : c < 1
  step (z : S X _⦋n⦌) : (S X).ιChainComplex z ≫ f.f n ∈ pieces z c

namespace Step
variable (s : Step X n)

def iter (k : ℕ) : chains (TopCat.of X) ⟶ chains (TopCat.of X) :=
  Nat.rec (𝟙 _) (fun _ prev => s.f ≫ prev) k

def iterHomotopy (k : ℕ) : _root_.Homotopy (s.iter k) (𝟙 _) := by
  induction k with
  | zero => exact _root_.Homotopy.refl _
  | succ k ih => exact (s.homotopy.compRightId (s.iter k)).trans ih

theorem pieces_mono (z y : S X _⦋n⦌) (p : Delta n → Delta n) (k : ℕ)
    (he : ∀ u, value y u = value z (p u))
    (hp : ∀ u v, dist (p u) (p v) ≤ s.c * dist u v) :
    pieces y (s.c ^ k) ≤ pieces z (s.c ^ (k+1)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,q,rfl,hq,hd⟩
  apply Submodule.subset_span
  refine ⟨w,p ∘ q,rfl, fun u => (hq u).trans (he _), fun u v => ?_⟩
  refine (hp (q u) (q v)).trans ?_
  rw [pow_succ', mul_assoc]
  exact mul_le_mul_of_nonneg_left (hd u v) s.nonneg

theorem iter_pieces (k : ℕ) (z : S X _⦋n⦌) :
    (S X).ιChainComplex z ≫ (s.iter k).f n ∈ pieces z (s.c ^ k) := by
  induction k generalizing z with
  | zero =>
    rw [show s.iter 0 = 𝟙 _ from rfl]
    erw [HomologicalComplex.id_f, Category.comp_id, pow_zero]
    exact Submodule.subset_span ⟨z,id,rfl,fun _ => rfl,fun _ _ => by simp⟩
  | succ k ih =>
    rw [show s.iter (k+1) = s.f ≫ s.iter k from rfl]
    erw [HomologicalComplex.comp_f, ← Category.assoc]
    suffices ∀ w : Q ⟶ (chains (TopCat.of X)).X n, w ∈ pieces z s.c →
        w ≫ (s.iter k).f n ∈ pieces z (s.c ^ (k+1)) from this _ (s.step z)
    intro w h
    unfold pieces at h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y,p,rfl,he,hp⟩ := hx
      exact s.pieces_mono z y p k he hp (ih y)
    | zero => rw [Limits.zero_comp]; exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      rw [Preadditive.add_comp]
      exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      rw [Linear.smul_comp]
      exact Submodule.smul_mem _ c hx

/-- Compactness of the parameter simplex turns geometric contraction
into eventual smallness of the images of arbitrary continuous simplices. -/
def data : Data X n where
  op := s.iter
  homotopy := s.iterHomotopy
  mesh z ε hε := by
    obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous (value z).continuous) ε hε
    obtain ⟨D,hD⟩ := Metric.isBounded_iff.mp
      (isCompact_univ (X := Delta n)).isBounded
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one s.nonneg s.lt).mul_const D
    rw [zero_mul] at ht
    filter_upwards [ht.eventually (gt_mem_nhds hδ)] with k hk
    suffices pieces z (s.c ^ k) ≤ fine X n ε from this (s.iter_pieces k z)
    apply Submodule.span_le.mpr
    rintro _ ⟨y,p,rfl,he,hp⟩
    apply Submodule.subset_span
    refine ⟨y,rfl,fun u v => ?_⟩
    rw [he,he]
    apply h
    exact lt_of_le_of_lt ((hp u v).trans (mul_le_mul_of_nonneg_left
      (hD (Set.mem_univ u) (Set.mem_univ v)) (pow_nonneg s.nonneg k))) hk

end Step

end Mesh
end ModHom
