-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.AxesWindow

@[expose] public section

noncomputable section
namespace Chiral.Axes
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology
open FreePlug FreePlug.A2 Pinch

variable (X : Type) [TopologicalSpace X]

abbrev i := OpenCover.left (win X false) (win X true)
abbrev j := OpenCover.right (win X false) (win X true)
abbrev seq := glueSequence (singular.map (i X)) (singular.map (j X))

theorem exactX : (seq X).ShortExact := by
  have mi : Mono (i X) :=
    (TopCat.mono_iff_injective _).mpr fun _ _ he =>
      Subtype.ext (congrArg (fun z : ↥(win X false) => z.val) he)
  exact glueExact _ _

theorem force {A B C D : Chain} (u : A ⟶ B) (f : B ⟶ C) (q : C ⟶ D) (v : D ⟶ A)
    (n : ℕ) (h : Module.finrank ℚ (A.homology n) = 1) (k : u ≫ (f ≫ q) ≫ v = 𝟙 A) :
    homologyMap f n ≠ 0 := by
  have nt := Module.nontrivial_of_finrank_pos (lt_of_lt_of_eq zero_lt_one h.symm)
  intro e
  have w := congrArg (fun a => homologyMap a n) k
  rw [homologyMap_id,homologyMap_comp,homologyMap_comp,homologyMap_comp,e,
    Limits.zero_comp,Limits.zero_comp,Limits.comp_zero] at w
  obtain ⟨x,hx⟩ := exists_ne (0 : A.homology n)
  exact hx (ConcreteCategory.congr_hom w.symm x)

theorem neX (n : ℕ) (h : Module.finrank ℚ ((chains (TopCat.of X)).homology n) = 1) :
    homologyMap (seq X).f n ≠ 0 := by
  let a : TopCat.of X ⟶ TopCat.of ↥(win X false ∩ win X true) :=
    TopCat.ofHom ⟨fun x => ⟨(x,mark.val),mark.prop⟩,by fun_prop⟩
  let b := TopCat.ofHom (shrink X false).toFun
  let q := (biprod.fst : chains (TopCat.of ↥(win X false)) ⊞
    chains (TopCat.of ↥(win X true)) ⟶ _)
  have t : (seq X).f ≫ q = singular.map (i X) := biprod.lift_fst _ _
  have d : a ≫ i X ≫ b = 𝟙 _ := rfl
  apply force (singular.map a) _ q (singular.map b) n h
  erw [t,← singular.map_comp,← singular.map_comp,d,singular.map_id]

theorem both (n : ℕ) (h : Module.finrank ℚ ((chains (TopCat.of X)).homology n) = 1) :
    AtMost ((seq X).X₂.homology n) 2 := by
  have hb : AtMost ((chains (TopCat.of X)).homology n) 1 :=
    ⟨Module.finite_of_finrank_pos (lt_of_lt_of_eq zero_lt_one h.symm),h.le⟩
  have := preservesBinaryBiproducts_of_preservesBiproducts (homologyFunctor CapHomology.V (.down ℕ) n)
  let e := (homologyFunctor CapHomology.V (.down ℕ) n).mapBiprod
    (chains (TopCat.of ↥(win X false))) (chains (TopCat.of ↥(win X true)))
  exact ((hb.transport (homologyIso (shrink X false) n)).sum
    (hb.transport (homologyIso (shrink X true) n))).transport e

end Chiral.Axes
