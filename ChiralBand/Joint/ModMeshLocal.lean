-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.ModMeshHomotopy
public import ChiralBand.Joint.ModMeshOperators

@[expose] public section

/-!
# A local lifting criterion for surjectivity in degree two

A map homotopic to the identity can move singular simplices into individual
pieces of a gluing. We pull a cover back along each singular simplex and apply
the Lebesgue number lemma to its compact parameter simplex. Only the parameter
simplex needs a metric. Finite support then gives a common subdivision depth
for each chain.
-/

noncomputable section
namespace ModHom.Mesh.Local
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Simplicial
open Universal Filter

variable {A : Chain} {X Y : TopCat.{0}}

def iterate (X : TopCat.{0}) (k : ℕ) : chains X ⟶ chains X :=
  Nat.rec (𝟙 _) (fun _ prev => subdiv.full X ≫ prev) k

def iterHomotopy (X : TopCat.{0}) (k : ℕ) : Homotopy (iterate X k) (𝟙 _) := by
  induction k with
  | zero => exact Homotopy.refl _
  | succ k ih => exact ((subdiv.homotopy X).compRightId (iterate X k)).trans ih

theorem iterate_nat (f : X ⟶ Y) (k : ℕ) :
    (iterate X k).f 2 ≫ (singular.map f).f 2 = (singular.map f).f 2 ≫ (iterate Y k).f 2 := by
  induction k with
  | zero =>
    rw [show iterate X 0 = 𝟙 _ from rfl, show iterate Y 0 = 𝟙 _ from rfl]
    simp
  | succ k ih =>
    rw [show iterate X (k+1) = subdiv.full X ≫ iterate X k from rfl,
      show iterate Y (k+1) = subdiv.full Y ≫ iterate Y k from rfl, comp_f, comp_f,
      subdiv.full_two, subdiv.full_two, Category.assoc, ih, ← Category.assoc,
      subdiv.nat₂, Category.assoc]

variable (p : A ⟶ chains X) (h : X ⟶ X)

/-- After applying h, any simplex lying in one of these open sets lifts
to a chain in A. -/
def LocallyLifts : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∀ z : simplices X _⦋2⦌, (∀ u, X.toSSetObjEquiv _ z u ∈ U) →
      ∃ y : Q ⟶ A.X 2, y ≫ p.f 2 = gen z ≫ (singular.map h).f 2

theorem lift_fine (lc : LocallyLifts p h) (f : simplex 2 ⟶ X) :
    ∃ δ > 0, ∀ w ∈ fine (Delta 2) 2 δ, ∃ y : Q ⟶ A.X 2,
      y ≫ p.f 2 = w ≫ (singular.map f).f 2 ≫ (singular.map h).f 2 := by
  choose U hu hx hl using lc
  let cover := fun x => f ⁻¹' U x
  have op : ∀ x, IsOpen (cover x) := fun x => (hu x).preimage f.hom.continuous
  have cover_all : Set.univ ⊆ ⋃ x, cover x :=
    fun u _ => Set.mem_iUnion.mpr ⟨f u,hx _⟩
  obtain ⟨δ,hδ,hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ op cover_all
  refine ⟨δ,hδ,?_⟩
  intro w hw
  unfold fine at hw
  induction hw using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨z,rfl,hz⟩ := hv
    let u : Delta 2 := Classical.arbitrary _
    obtain ⟨x,hx⟩ := hball (Cuts.value z u) (Set.mem_univ _)
    have hs : ∀ t, X.toSSetObjEquiv _ (post f z) t ∈ U x :=
      fun t => hx (show Cuts.value z t ∈ Metric.ball (Cuts.value z u) δ from hz t u)
    obtain ⟨y,hy⟩ := hl x (post f z) hs
    refine ⟨y,?_⟩
    change y ≫ p.f 2 = gen z ≫ (singular.map f).f 2 ≫ (singular.map h).f 2
    rw [← Category.assoc, gen_map, hy]
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨u,hu⟩ := hx
    obtain ⟨v,hv⟩ := hy
    exact ⟨u+v, by rw [Preadditive.add_comp, Preadditive.add_comp, hu, hv]⟩
  | smul c x _ hx =>
    obtain ⟨u,hu⟩ := hx
    exact ⟨c • u, by rw [Linear.smul_comp, Linear.smul_comp, hu]⟩

theorem lift_generator (lc : LocallyLifts p h) (z : simplices X _⦋2⦌) :
    ∀ᶠ k in atTop, ∃ y : Q ⟶ A.X 2, y ≫ p.f 2 =
      gen z ≫ (iterate X k ≫ singular.map h).f 2 := by
  obtain ⟨δ,hδ,hf⟩ := lift_fine p h lc (realize z)
  have small : ∀ᶠ k in atTop,
      gen (universal 2) ≫ (iterate (simplex 2) k).f 2 ∈ fine (Delta 2) 2 δ :=
    (subdiv.step₂ (Delta 2)).data.mesh (universal 2) δ hδ
  filter_upwards [small] with k hk
  obtain ⟨y,hy⟩ := hf _ hk
  refine ⟨y,?_⟩
  change y ≫ p.f 2 = (gen (universal 2) ≫ (iterate (simplex 2) k).f 2) ≫
    (singular.map (realize z)).f 2 ≫ (singular.map h).f 2 at hy
  rw [Category.assoc, ← Category.assoc ((iterate (simplex 2) k).f 2), iterate_nat,
    Category.assoc, ← Category.assoc, gen_map, post_universal] at hy
  rw [comp_f]
  exact hy

/-- This submodule expresses that a finite chain eventually lifts after
subdivision and the deformation h. -/
def liftable : Submodule (ZMod 3) ((chains X).X 2) where
  carrier := {z | ∀ᶠ k in atTop, (iterate X k ≫ singular.map h).f 2 z ∈ LinearMap.range (p.f 2).hom}
  zero_mem' := Eventually.of_forall (fun k => by simp)
  add_mem' := by
    intro z w hz hw
    filter_upwards [hz,hw] with k h₁ h₂
    rw [map_add]
    exact Submodule.add_mem _ h₁ h₂
  smul_mem' := by
    intro c z hz
    filter_upwards [hz] with k h₁
    rw [map_smul]
    exact Submodule.smul_mem _ c h₁

theorem lift_chain (lc : LocallyLifts p h) (z : (chains X).X 2) :
    z ∈ liftable p h := by
  let π := ModuleCat.ofHom (liftable p h).mkQ
  have hz : π = 0 := by
    apply gen_ext (X := X) (n := 2)
    intro x
    erw [Limits.comp_zero]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    apply (Submodule.Quotient.mk_eq_zero (liftable p h)).mpr
    change ∀ᶠ k in atTop, (iterate X k ≫ singular.map h).f 2 (gen x t) ∈
      LinearMap.range (p.f 2).hom
    filter_upwards [lift_generator p h lc x] with k hk
    obtain ⟨y,hy⟩ := hk
    exact ⟨y t,ConcreteCategory.congr_hom hy t⟩
  exact (Submodule.Quotient.mk_eq_zero (liftable p h)).mp (ConcreteCategory.congr_hom hz z)

/-- The required chain map, its homotopy to the identity, and the lift
of each individual chain. -/
theorem localRefinement (lc : LocallyLifts p h) (H : TopCat.Homotopy h (𝟙 X)) :
    RefinesAt p 2 := by
  intro x
  have hg : ∀ᶠ k in atTop, (iterate X k ≫ singular.map h).f 2 (x (1 : (ZMod 3))) ∈
      LinearMap.range (p.f 2).hom := lift_chain p h lc _
  obtain ⟨k,y,hy⟩ := hg.exists
  have hom : Homotopy (singular.map h) (𝟙 _) :=
    (TopCat.Homotopy.singularChainComplexFunctorObjMap H Q).trans
      (Homotopy.ofEq (singular.map_id X))
  refine ⟨iterate X k ≫ singular.map h, ⟨((iterHomotopy X k).compRightId _).trans hom⟩,
    ModuleCat.ofHom ((LinearMap.id : (ZMod 3) →ₗ[(ZMod 3)] (ZMod 3)).smulRight y), ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  change p.f 2 ((1 : (ZMod 3)) • y) = _
  rw [one_smul]
  exact hy

theorem epi_two (hm : ∀ n, Mono (p.f n)) (lc : LocallyLifts p h)
    (H : TopCat.Homotopy h (𝟙 X)) : Epi (homologyMap p 2) :=
  epiOfRefinesAt _ _ hm (localRefinement p h lc H)

/-- A simplex landing in a topologically embedded piece has a continuous
lift. A factorization of the piece map through p then gives a chain lift. -/
theorem throughPiece (i : Y ⟶ X) (hi : Topology.IsEmbedding i)
    (f : chains Y ⟶ A) (hf : f ≫ p = singular.map i)
    (z : simplices X _⦋2⦌) (hz : ∀ u, h (X.toSSetObjEquiv _ z u) ∈ Set.range i) :
    ∃ y : Q ⟶ A.X 2, y ≫ p.f 2 = gen z ≫ (singular.map h).f 2 := by
  choose g hg using hz
  have hc : Continuous g := hi.continuous_iff.mpr (by
    rw [show i ∘ g = h ∘ (X.toSSetObjEquiv _ z) from funext hg]
    exact h.hom.continuous.comp (X.toSSetObjEquiv _ z).continuous)
  let w : simplices Y _⦋2⦌ := (Y.toSSetObjEquiv _).symm ⟨g,hc⟩
  have e : post i w = post h z := by
    apply (X.toSSetObjEquiv _).injective
    apply ContinuousMap.ext
    intro u
    rw [post, post, simplex_post, simplex_post]
    unfold w
    rw [Equiv.apply_symm_apply]
    exact hg u
  exact ⟨gen w ≫ f.f 2, by
    rw [Category.assoc, ← comp_f, hf, gen_map, gen_map, e]⟩

end ModHom.Mesh.Local
