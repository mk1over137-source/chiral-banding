-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.CapMeshStep
public import ChiralBand.Joint.CapMeshFill

@[expose] public section

noncomputable section
namespace CapHomology.Mesh.Universal
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Simplicial

/-- The abstract standard simplex as the universal parameter space. -/
abbrev simplex (n : ℕ) := TopCat.of (Delta n)
abbrev simplices (X : TopCat.{0}) := TopCat.toSSet.obj X

/-- The identity singular simplex. -/
def universal (n : ℕ) : simplices (simplex n) _⦋n⦌ :=
  ((simplex n).toSSetObjEquiv _).symm (ContinuousMap.id _)

/-- The generator corresponding to a singular simplex. -/
abbrev gen {X : TopCat.{0}} {n : ℕ} (z : simplices X _⦋n⦌) : Q ⟶ (chains X).X n :=
  (simplices X).ιChainComplex z

def realize {X : TopCat.{0}} {n : ℕ} (z : simplices X _⦋n⦌) : simplex n ⟶ X :=
  TopCat.ofHom (X.toSSetObjEquiv _ z)

def post {X Y : TopCat.{0}} (f : X ⟶ Y) {n : ℕ}
    (z : simplices X _⦋n⦌) : simplices Y _⦋n⦌ :=
  (TopCat.toSSet.map f).app _ z

theorem gen_map {X Y : TopCat.{0}} (f : X ⟶ Y) {n : ℕ} (z : simplices X _⦋n⦌) :
    gen z ≫ (singular.map f).f n = gen (post f z) :=
  SSet.ι_chainComplexMap_f _ _ _ _ _

theorem post_universal {X : TopCat.{0}} {n : ℕ} (z : simplices X _⦋n⦌) :
    post (realize z) (universal n) = z := by
  apply (X.toSSetObjEquiv _).injective
  apply ContinuousMap.ext
  intro u
  rw [post, simplex_post, universal, Equiv.apply_symm_apply]
  rfl

theorem realize_post {X Y : TopCat.{0}} (f : X ⟶ Y) {n : ℕ} (z : simplices X _⦋n⦌) :
    realize (post f z) = realize z ≫ f := rfl

theorem gen_ext {X : TopCat.{0}} {n : ℕ} {T : V} {f g : (chains X).X n ⟶ T}
    (h : ∀ z : simplices X _⦋n⦌, gen z ≫ f = gen z ≫ g) : f = g :=
  SSet.chainComplex_hom_ext (X := simplices X) (R := Q) h

/-- A single chain in the parameter simplex gives a natural operator on every
space by pushing the chain forward along each singular simplex. -/
def extend {n k : ℕ} (u : Q ⟶ (chains (simplex n)).X k) (X : TopCat.{0}) :
    (chains X).X n ⟶ (chains X).X k :=
  Sigma.desc (fun z : simplices X _⦋n⦌ => u ≫ (singular.map (realize z)).f k)

theorem gen_extend {n k : ℕ} (u : Q ⟶ (chains (simplex n)).X k)
    {X : TopCat.{0}} (z : simplices X _⦋n⦌) :
    gen z ≫ extend u X = u ≫ (singular.map (realize z)).f k :=
  Sigma.ι_comp_desc (f := fun _ : simplices X _⦋n⦌ => Q) _ _

theorem extend_nat {n k : ℕ} (u : Q ⟶ (chains (simplex n)).X k)
    {X Y : TopCat.{0}} (f : X ⟶ Y) :
    extend u X ≫ (singular.map f).f k = (singular.map f).f n ≫ extend u Y := by
  apply gen_ext
  intro z
  rw [← Category.assoc, gen_extend, Category.assoc, ← Category.assoc (gen z), gen_map,
    gen_extend, realize_post, singular.map_comp, HomologicalComplex.comp_f]

/-- A natural family of operations is determined by its value on the
universal simplex. Thus a single filling supplies all components at once. -/
theorem extend_boundary {n : ℕ} (T : ∀ X : TopCat.{0}, (chains X).X n ⟶ (chains X).X n)
    (nat : ∀ {X Y : TopCat.{0}} (f : X ⟶ Y),
      T X ≫ (singular.map f).f n = (singular.map f).f n ≫ T Y)
    (u : Q ⟶ (chains (simplex n)).X (n+1))
    (hu : u ≫ (chains (simplex n)).d (n+1) n = gen (universal n) ≫ T (simplex n))
    (X : TopCat.{0}) :
    extend u X ≫ (chains X).d (n+1) n = T X := by
  apply gen_ext
  intro z
  rw [← Category.assoc, gen_extend, Category.assoc, HomologicalComplex.Hom.comm,
    ← Category.assoc, hu, Category.assoc, nat, ← Category.assoc, gen_map, post_universal]

/-- A natural endomorphism on chains of fixed positive degree whose output
is always a cycle. -/
structure Defect (n : ℕ) where
  pos : n ≠ 0
  op (X : TopCat.{0}) : (chains X).X n ⟶ (chains X).X n
  natural {X Y : TopCat.{0}} (f : X ⟶ Y) :
    op X ≫ (singular.map f).f n = (singular.map f).f n ≫ op Y
  cycle (X : TopCat.{0}) : op X ≫ (chains X).d n (n-1) = 0

namespace Defect
variable {n : ℕ} (T : Defect n)

theorem universalFill : ∃ u : Q ⟶ (chains (simplex n)).X (n+1),
    u ≫ (chains (simplex n)).d (n+1) n = gen (universal n) ≫ T.op (simplex n) :=
  fillCycle n T.pos _ (by rw [Category.assoc, T.cycle, Limits.comp_zero])

def fill (X : TopCat.{0}) : (chains X).X n ⟶ (chains X).X (n+1) :=
  extend (n := n) T.universalFill.choose X

theorem fill_nat {X Y : TopCat.{0}} (f : X ⟶ Y) :
    T.fill X ≫ (singular.map f).f (n+1) = (singular.map f).f n ≫ T.fill Y :=
  extend_nat _ f

theorem fill_boundary (X : TopCat.{0}) :
    T.fill X ≫ (chains X).d (n+1) n = T.op X :=
  extend_boundary T.op T.natural _ T.universalFill.choose_spec X

end Defect
end CapHomology.Mesh.Universal
