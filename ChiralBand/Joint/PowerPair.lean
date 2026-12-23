-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PowerCut

@[expose] public section

/-! Normalize pairs and homotope the first input. -/
noncomputable section
namespace FreePlug.Power
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology
open LensTower Chiral.Relative Chiral.Orient Detect
open scoped ComplexConjugate unitInterval

def pair (s : Bool) (x y : ℂ) : LensTower.V := if s then !₂[y,x] else !₂[x,y]

theorem pair_cont (s : Bool) : Continuous (fun p : ℂ × ℂ => pair s p.1 p.2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
  apply continuous_pi
  intro i
  cases s <;> fin_cases i <;> first | exact continuous_fst | exact continuous_snd

def radial (s : Bool) (x y : ℂ) (e : y = 0 → x ≠ 0) : S3 :=
  back ⟨pair s x y,by
    intro h
    have z (j : Fin 2) : pair s x y j = 0 := congrArg (fun w : LensTower.V => w j) h
    cases s
    · exact e (z 1) (z 0)
    · exact e (z 0) (z 1)⟩

theorem radial_congr {s : Bool} {x y x' y' : ℂ} {h : y = 0 → x ≠ 0} {h' : y' = 0 → x' ≠ 0}
    (e : x = x') (d : y = y') : radial s x y h = radial s x' y' h' := by
  subst x'; subst y'; rfl

theorem radial_cont {X : Type} [TopologicalSpace X] (s : Bool)
    (x y : X → ℂ) (h : ∀ w, y w = 0 → x w ≠ 0) (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun w => radial s (x w) (y w) (h w)) :=
  back.continuous.comp (Continuous.subtype_mk ((pair_cont s).comp (hx.prodMk hy)) _)

def wrap (s : Bool) (x y : C(S3,ℂ)) (h : ∀ w, y w = 0 → x w ≠ 0) : C(S3,S3) :=
  ⟨fun w => radial s (x w) (y w) (h w),radial_cont s x y h x.continuous y.continuous⟩

theorem vary (s : Bool) (x y : C(S3,ℂ)) (h : ∀ w, y w = 0 → x w ≠ 0)
    (x' : C(S3,ℂ)) (h' : ∀ w, y w = 0 → x' w ≠ 0)
    (F : I × S3 → ℂ) (c : Continuous F) (n : ∀ t w, y w = 0 → F (t,w) ≠ 0)
    (a : ∀ w, F (0,w) = x w) (b : ∀ w, F (1,w) = x' w) :
    pushThree (wrap s x y h) = pushThree (wrap s x' y h') := by
  have e : (wrap s x y h).Homotopic (wrap s x' y h') :=
    ⟨{ toFun := fun p => radial s (F p) (y p.2) (n p.1 p.2)
       continuous_toFun := radial_cont s F _ (fun p => n p.1 p.2) c
         (y.continuous.comp continuous_snd)
       map_zero_left := fun w => radial_congr (h' := h w) (a w) rfl
       map_one_left := fun w => radial_congr (h' := h' w) (b w) rfl }⟩
  exact congrArg ModuleCat.Hom.hom (maps_homotopic e)

end FreePlug.Power
