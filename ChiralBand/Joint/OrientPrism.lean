-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.NaturalH4
public import ChiralBand.Joint.PinchIso

@[expose] public section

/-! The signed collar on a rational singular three-cycle. Its boundary
is the trace copy minus the cap copy. -/
noncomputable section
namespace Chiral.Orient
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CapHomology Pinch Relative DoubleCyl GlueCover
open scoped unitInterval

abbrev Cn (X : Type) [TopologicalSpace X] (n : ℕ) := Q ⟶ (chains (TopCat.of X)).X n

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {n : ℕ}

def send (f : C(X,Y)) (x : Cn X n) : Cn Y n := x ≫ (inc f).f n

def bd (x : Cn X (n+1)) : Cn X n := x ≫ (chains (TopCat.of X)).d (n+1) n

theorem send_comp (f : C(X,Y)) (g : C(Y,Z)) (x : Cn X n) :
    send g (send f x) = send (g.comp f) x := by
  unfold send inc
  rw [Category.assoc,← comp_f,← singular.map_comp]
  rfl

theorem bd_send (f : C(X,Y)) (x : Cn X (n+1)) :
    bd (send f x) = send f (bd x) := by
  unfold bd send
  rw [Category.assoc,(inc f).comm,← Category.assoc]

theorem send_add (f : C(X,Y)) (x y : Cn X n) :
    send f (x + y) = send f x + send f y := by
  unfold send
  rw [Preadditive.add_comp]

theorem send_sub (f : C(X,Y)) (x y : Cn X n) :
    send f (x - y) = send f x - send f y := Preadditive.sub_comp _ _ _

theorem bd_add (x y : Cn X (n+1)) :
    bd (x + y) = bd x + bd y := by
  unfold bd
  rw [Preadditive.add_comp]

theorem bd_sub (x y : Cn X (n+1)) :
    bd (x - y) = bd x - bd y := Preadditive.sub_comp _ _ _

def slice (X : Type) [TopologicalSpace X] (t : I) : C(X,X × I) :=
  ⟨fun x => (x,t),continuous_id.prodMk continuous_const⟩

def sweep (X : Type) [TopologicalSpace X] :
    TopCat.Homotopy (TopCat.ofHom (slice X 0)) (TopCat.ofHom (slice X 1)) where
  toFun z := (z.2,z.1)
  continuous_toFun := continuous_snd.prodMk continuous_fst
  map_zero_left _ := rfl
  map_one_left _ := rfl

def collar (z : Cn X 3) : Cn (X × I) 4 :=
  z ≫ ((sweep X).singularChainComplexFunctorObjMap Q).hom 3 4

theorem bd_collar (z : Cn X 3) (hz : bd z = 0) :
    bd (collar z) = send (slice X 0) z - send (slice X 1) z := by
  let H := (sweep X).singularChainComplexFunctorObjMap Q
  have e := H.comm 3
  rw [Homotopy.dNext_succ_chainComplex,Homotopy.prevD_chainComplex] at e
  unfold bd at hz
  unfold send inc collar bd
  rw [e,Preadditive.comp_add,Preadditive.comp_add,← Category.assoc,hz,
    Limits.zero_comp,zero_add,add_sub_cancel_right,Category.assoc]

end Chiral.Orient
