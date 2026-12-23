-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import Mathlib
public import TauCeti.Geometry.Convex.ConvexSpace.ContractibleSpaceStdSimplex
public import TauCeti.Geometry.Convex.ConvexSpace.LocallyPathConnectedSpaceStdSimplex

@[expose] public section

/-!
# Rational singular chains and transfer

Singular chains with rational coefficients, and the transfer of a simplicial quotient by a
finite group (`transfer`). A finite quotient covering therefore preserves the vanishing of
rational homology in each degree (`quotient_vanishing`).
-/

noncomputable section
namespace CapHomology

open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Simplicial

abbrev V := ModuleCat.{0} ℚ
abbrev Chain := ChainComplex V ℕ
abbrev Q := ModuleCat.of ℚ ℚ

/-- Singular chains with rational coefficients. -/
abbrev singular : TopCat.{0} ⥤ Chain := (singularChainComplexFunctor V).obj Q

abbrev chains (X : TopCat.{0}) : Chain := singular.obj X

/-- Vanishing in the two adjacent degrees needed from a rational homology sphere. -/
structure EndVanishing (L : Chain) : Prop where
  h₁ : IsZero (L.homology 1)
  h₂ : IsZero (L.homology 2)

/-- A simplicial quotient with a transitive deck action in each degree.
No choice of simplex lifts coherent with all face maps is required. -/
structure Deck {E X : SSet.{0}} (p : E ⟶ X) (G : Type) [Group G] where
  deck : G → (E ⟶ E)
  covers (n : ℕ) : Function.Surjective (p.app (Opposite.op ⦋n⦌))
  fiber {n : ℕ} (a b : E _⦋n⦌) (h : p.app _ a = p.app _ b) :
    ∃ g, (deck g).app _ a = b
  act (g h : G) {n : ℕ} (a : E _⦋n⦌) :
    (deck g).app _ ((deck h).app _ a) = (deck (g*h)).app _ a
  proj (g : G) {n : ℕ} (a : E _⦋n⦌) :
    p.app _ ((deck g).app _ a) = p.app _ a

namespace Deck

variable {E X : SSet.{0}} {p : E ⟶ X} {G : Type} [Group G] [Fintype G]
  (D : Deck p G)

def lift {n : ℕ} (x : X _⦋n⦌) : E _⦋n⦌ := (D.covers n x).choose

omit [Fintype G] in
theorem lift_spec {n : ℕ} (x : X _⦋n⦌) : p.app _ (D.lift x) = x :=
  (D.covers n x).choose_spec

/-- The normalized sum of deck translates, defined before passage to homology. -/
def average (n : ℕ) : (E.chainComplex Q).X n ⟶ (E.chainComplex Q).X n :=
  (Fintype.card G : ℚ)⁻¹ • ∑ g : G, (SSet.chainComplexMap (D.deck g) Q).f n

theorem average_comm (i j : ℕ) :
    D.average i ≫ (E.chainComplex Q).d i j = (E.chainComplex Q).d i j ≫ D.average j := by
  simp only [average, Linear.smul_comp, Linear.comp_smul, Preadditive.sum_comp,
    Preadditive.comp_sum, HomologicalComplex.Hom.comm]

theorem ι_average {n : ℕ} (x : E _⦋n⦌) :
    E.ιChainComplex x ≫ D.average n =
      (Fintype.card G : ℚ)⁻¹ • ∑ g : G, (E.ιChainComplex (R := Q) ((D.deck g).app _ x)) := by
  simp only [average, Linear.comp_smul, Preadditive.comp_sum, SSet.ι_chainComplexMap_f]

theorem same_average {n : ℕ} (x y : E _⦋n⦌) (h : p.app _ x = p.app _ y) :
    E.ιChainComplex x ≫ D.average n = E.ιChainComplex y ≫ D.average n := by
  obtain ⟨g, rfl⟩ := D.fiber x y h
  rw [D.ι_average, D.ι_average]
  simp only [D.act]
  congr 1
  exact (Equiv.sum_comp (Equiv.mulRight g)
    (fun k => E.ιChainComplex (R := Q) ((D.deck k).app _ x))).symm

def transferF (n : ℕ) : (X.chainComplex Q).X n ⟶ (E.chainComplex Q).X n :=
  Sigma.desc (fun x : X _⦋n⦌ => E.ιChainComplex (D.lift x) ≫ D.average n)

theorem ι_transferF {n : ℕ} (x : X _⦋n⦌) :
    X.ιChainComplex x ≫ D.transferF n = E.ιChainComplex (D.lift x) ≫ D.average n :=
  Sigma.ι_comp_desc (f := fun _ : X _⦋n⦌ => Q) _ x

theorem projection_transferF (n : ℕ) :
    (SSet.chainComplexMap p Q).f n ≫ D.transferF n = D.average n := by
  apply SSet.chainComplex_hom_ext
  intro x
  rw [← Category.assoc, SSet.ι_chainComplexMap_f, D.ι_transferF]
  exact D.same_average _ _ (D.lift_spec _)

theorem transferF_projection (n : ℕ) :
    D.transferF n ≫ (SSet.chainComplexMap p Q).f n = 𝟙 _ := by
  apply SSet.chainComplex_hom_ext
  intro x
  rw [← Category.assoc, D.ι_transferF, D.ι_average, Linear.smul_comp,
    Preadditive.sum_comp, Category.comp_id]
  simp only [SSet.ι_chainComplexMap_f, D.proj, D.lift_spec, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀]
  exact_mod_cast (Fintype.card_ne_zero (α := G))

/-- The rational chain transfer. Coherence is proved by precomposing the
chain condition with the degreewise epimorphism from upstairs. -/
def transfer : X.chainComplex Q ⟶ E.chainComplex Q where
  f := D.transferF
  comm' i j _ := by
    have : Epi ((SSet.chainComplexMap p Q).f i) := by
      have e : Epi (D.transferF i ≫ (SSet.chainComplexMap p Q).f i) := by
        rw [D.transferF_projection]
        infer_instance
      exact epi_of_epi (D.transferF i) _
    rw [← cancel_epi ((SSet.chainComplexMap p Q).f i), ← Category.assoc, ← Category.assoc,
      D.projection_transferF, HomologicalComplex.Hom.comm, Category.assoc,
      D.projection_transferF, D.average_comm]

theorem transfer_projection : D.transfer ≫ SSet.chainComplexMap p Q = 𝟙 _ :=
  HomologicalComplex.Hom.ext (funext D.transferF_projection)

include D in
theorem vanishes (n : ℕ) (h : IsZero ((E.chainComplex Q).homology n)) :
    IsZero ((X.chainComplex Q).homology n) := by
  rw [IsZero.iff_id_eq_zero, ← homologyMap_id, ← D.transfer_projection, homologyMap_comp,
    h.eq_zero_of_tgt (homologyMap D.transfer n), Limits.zero_comp]

end Deck

section Quotient

theorem simplex_post {E X : TopCat.{0}} (p : E ⟶ X) {n : ℕ}
    (s : TopCat.toSSet.obj E _⦋n⦌) (a : Convexity.StdSimplex ℝ (Fin (n+1))) :
    X.toSSetObjEquiv _ ((TopCat.toSSet.map p).app _ s) a = p (E.toSSetObjEquiv _ s a) :=
  rfl

variable {E X G : Type} [TopologicalSpace E] [TopologicalSpace X] [Group G]
  [MulAction G E] {p : E → X} (c : IsQuotientCoveringMap p G)

def quotientMap : TopCat.of E ⟶ TopCat.of X :=
  TopCat.ofHom ⟨p, c.toIsQuotientMap.continuous⟩

/-- A topological quotient covering induces a simplicial deck action: the
standard simplex is contractible and locally path connected, so maps lift.
Uniqueness after prescribing one point identifies the fibers with orbits. -/
def quotientDeck : Deck (TopCat.toSSet.map (quotientMap c)) G where
  deck g := TopCat.toSSet.map (TopCat.ofHom ⟨fun a : E => g • a,
    c.toContinuousConstSMul.continuous_const_smul g⟩)
  covers n x := by
    let A := Convexity.StdSimplex ℝ (Fin (n + 1))
    let a : A := Classical.arbitrary A
    have : ContractibleSpace A := inferInstance
    have : LocallyPathConnectedSpace A := inferInstance
    let f : C(A, X) := (TopCat.of X).toSSetObjEquiv _ x
    obtain ⟨e, he⟩ := c.toIsQuotientMap.surjective (f a)
    obtain ⟨F, ⟨_, hF⟩, _⟩ := c.isCoveringMap.existsUnique_continuousMap_lifts f a e he
    refine ⟨((TopCat.of E).toSSetObjEquiv _).symm F, ?_⟩
    apply ((TopCat.of X).toSSetObjEquiv _).injective
    apply ContinuousMap.ext
    intro z
    rw [simplex_post, Equiv.apply_symm_apply]
    exact congrFun hF z
  fiber {n} x y h := by
    let a : Convexity.StdSimplex ℝ (Fin (n + 1)) := Classical.arbitrary _
    let u := (TopCat.of E).toSSetObjEquiv _ x
    let v := (TopCat.of E).toSSetObjEquiv _ y
    have same : p ∘ u = p ∘ v := by
      funext z
      exact congrArg (fun s => (TopCat.of X).toSSetObjEquiv _ s z) h
    obtain ⟨g, hg⟩ := c.apply_eq_iff_mem_orbit.mp (congrFun same.symm a)
    have eq : (fun z => g • u z) = v := by
      apply c.isCoveringMap.eq_of_comp_eq
        ((c.toContinuousConstSMul.continuous_const_smul g).comp u.continuous)
        v.continuous _ a hg
      exact funext (fun z => (c.map_smul g).trans (congrFun same z))
    refine ⟨g, ((TopCat.of E).toSSetObjEquiv _).injective ?_⟩
    exact ContinuousMap.ext (congrFun eq)
  act g k {n} x := by
    apply ((TopCat.of E).toSSetObjEquiv _).injective
    exact ContinuousMap.ext (fun z => (mul_smul g k ((TopCat.of E).toSSetObjEquiv _ x z)).symm)
  proj g {n} x := by
    apply ((TopCat.of X).toSSetObjEquiv _).injective
    exact ContinuousMap.ext (fun _ => c.map_smul g)

include c in
/-- A finite quotient covering preserves vanishing of rational singular
homology in any given degree. -/
theorem quotient_vanishing [Finite G] (n : ℕ)
    (h : IsZero ((chains (TopCat.of E)).homology n)) :
    IsZero ((chains (TopCat.of X)).homology n) := by
  let := Fintype.ofFinite G
  exact (quotientDeck c).vanishes n h

include c in
theorem quotient_end [Finite G] (h : EndVanishing (chains (TopCat.of E))) :
    EndVanishing (chains (TopCat.of X)) :=
  ⟨quotient_vanishing c 1 h.h₁, quotient_vanishing c 2 h.h₂⟩

end Quotient

end CapHomology
