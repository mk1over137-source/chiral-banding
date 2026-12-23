-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.ModMeshOpen

@[expose] public section

/-!
Injectivity in degree two follows from the possibility of refining an individual
three-chain, provided the refinement on the subcomplex is homotopic to the identity.
-/
noncomputable section
namespace Puncture
open CategoryTheory CategoryTheory.Limits HomologicalComplex ModHom ModHom.OpenCover

section
variable {A B : Chain}

/-- For a projective coefficient object we can lift the boundary without a refinement. -/
theorem liftBoundary (z : Q ⟶ B.cycles 2) (h : z ≫ B.homologyπ 2 = 0) :
    ∃ x : Q ⟶ B.X 3, z = x ≫ B.toCycles 3 2 := by
  obtain ⟨A',π,hπ,x,hx⟩ :=
    (B.comp_homologyπ_eq_zero_iff_up_to_refinements 3 2 (ChainComplex.prev ℕ 2) z).mp h
  refine ⟨Projective.factorThru (𝟙 Q) π ≫ x,?_⟩
  rw [Category.assoc,← hx,← Category.assoc,Projective.factorThru_comp,Category.id_comp]

theorem refinedBoundary (p : A ⟶ B) [Mono (p.f 2)] (z : Q ⟶ A.cycles 2)
    (x : Q ⟶ B.X 3) (hx : z ≫ cyclesMap p 2 = x ≫ B.toCycles 3 2)
    (f : B ⟶ B) (g : A ⟶ A) (comm : g ≫ p = p ≫ f)
    (y : Q ⟶ A.X 3) (hy : y ≫ p.f 3 = x ≫ f.f 3) :
    z ≫ cyclesMap g 2 = y ≫ A.toCycles 3 2 := by
  have he : g.f 2 ≫ p.f 2 = p.f 2 ≫ f.f 2 := by rw [← comp_f,comm,comp_f]
  have hz : z ≫ A.iCycles 2 ≫ p.f 2 = x ≫ B.d 3 2 := by
    rw [← cyclesMap_i,← Category.assoc,hx,Category.assoc,toCycles_i]
  rw [← cancel_mono (A.iCycles 2),Category.assoc,Category.assoc,cyclesMap_i,toCycles_i,
    ← cancel_mono (p.f 2),Category.assoc,Category.assoc,he,← Category.assoc (A.iCycles 2),
    ← Category.assoc,hz,Category.assoc,← f.comm,Category.assoc,← p.comm,
    ← Category.assoc,← Category.assoc,hy]

theorem monoOfRefine (p : A ⟶ B) [Mono (p.f 2)]
    (refine3 : ∀ x : Q ⟶ B.X 3, ∃ f : B ⟶ B, ∃ g : A ⟶ A,
      Nonempty (_root_.Homotopy g (𝟙 _)) ∧ g ≫ p = p ≫ f ∧
      ∃ y : Q ⟶ A.X 3, y ≫ p.f 3 = x ≫ f.f 3) : Mono (homologyMap p 2) := by
  apply (ModuleCat.mono_iff_injective _).mpr
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  let e : Q ⟶ A.homology 2 :=
    ModuleCat.ofHom ((LinearMap.id : (ZMod 3) →ₗ[(ZMod 3)] (ZMod 3)).smulRight u)
  have ee : e.hom (1 : ZMod 3) = u := one_smul _ u
  have eh : e ≫ homologyMap p 2 = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change (homologyMap p 2).hom (e.hom (1 : ZMod 3)) = 0
    rw [ee]
    exact hu
  let z := Projective.factorThru e (A.homologyπ 2)
  have ze : z ≫ A.homologyπ 2 = e := Projective.factorThru_comp e _
  have zh : (z ≫ cyclesMap p 2) ≫ B.homologyπ 2 = 0 := by
    rw [Category.assoc,← homologyπ_naturality,← Category.assoc,ze,eh]
  obtain ⟨x,hx⟩ := liftBoundary _ zh
  obtain ⟨f,g,⟨hg⟩,comm,y,hy⟩ := refine3 x
  have H := congrArg (fun w => w ≫ A.homologyπ 2) (refinedBoundary p z x hx f g comm y hy)
  change (z ≫ cyclesMap g 2) ≫ A.homologyπ 2 = (y ≫ A.toCycles 3 2) ≫ A.homologyπ 2 at H
  rw [Category.assoc,← homologyπ_naturality,hg.homologyMap_eq,homologyMap_id,
    Category.comp_id,ze,Category.assoc,toCycles_comp_homologyπ,Limits.comp_zero] at H
  rw [← ee,H]
  rfl

end

theorem compare {X : Type} [TopologicalSpace X] (U V : Set X)
    (refine3 : ∀ x : Q ⟶ (chains (TopCat.of X)).X 3,
      ∃ f : chains (TopCat.of X) ⟶ chains (TopCat.of X), ∃ g : small U V ⟶ small U V,
      Nonempty (_root_.Homotopy g (𝟙 _)) ∧ g ≫ comparison U V = comparison U V ≫ f ∧
      ∃ y : Q ⟶ (small U V).X 3, y ≫ (comparison U V).f 3 = x ≫ f.f 3) :
    Mono (homologyMap (comparison U V) 2) := by
  have := mono_comparison U V 2
  exact monoOfRefine _ refine3

end Puncture
