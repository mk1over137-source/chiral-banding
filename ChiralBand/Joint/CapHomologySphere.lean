-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.CapHomology
public import ChiralBand.Joint.DiskCaps

@[expose] public section

noncomputable section
namespace CapHomology
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology
open DiskCaps Metric Topology

section

open scoped unitInterval

def scalePair (t : I) (x : LensTower.S3 × D) : LensTower.S3 × D :=
  (x.1, ⟨(t.val : ℂ) * x.2.val, by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg t.prop.1]
    exact mul_le_one₀ t.prop.2 (norm_nonneg _) (mem_closedBall_zero_iff.mp x.2.prop)⟩)

theorem scale_twist (n : ℕ) (t : I) (g : Circle) (x : LensTower.S3 × D) :
    twist n g (scalePair t x) = scalePair t (twist n g x) :=
  Prod.ext rfl (Subtype.ext (mul_left_comm _ _ _))

def scale (n : ℕ) (t : I) : Cap n → Cap n :=
  Quotient.lift (q n ∘ scalePair t) (by
    intro x y h
    obtain ⟨g,rfl⟩ := (show ∃ g : Circle, twist n g y = x from h)
    exact (qeq n _ _).mpr ⟨g, scale_twist n t g y⟩)

theorem scale_continuous (n : ℕ) : Continuous (fun z : I × Cap n => scale n z.1 z.2) := by
  have h : IsQuotientMap (Prod.map (id : I → I) (q n)) :=
    .of_surjective_continuous (Function.surjective_id.prodMap (qmap n).surjective)
      (continuous_id.prodMap (qmap n).continuous)
  apply h.continuous_iff.mpr
  exact (qmap n).continuous.comp
    (show Continuous (fun z : I × (LensTower.S3 × D) => scalePair z.1 z.2) by
      unfold scalePair
      fun_prop)

theorem scale_zero (n : ℕ) (x : Cap n) : scale n 0 x ∈ core n := by
  obtain ⟨⟨y,z⟩,rfl⟩ := (qmap n).surjective x
  refine ⟨y, congrArg (q n) (Prod.ext rfl (Subtype.ext ?_))⟩
  simp [zeroD, scalePair]

theorem scale_one (n : ℕ) (x : Cap n) : scale n 1 x = x := by
  obtain ⟨y,rfl⟩ := (qmap n).surjective x
  exact congrArg (q n) (show scalePair 1 y = y by
    exact Prod.ext rfl (Subtype.ext (by simp [scalePair])))

theorem scale_fixed (n : ℕ) (t : I) (x : Cap n) (hx : x ∈ core n) :
    scale n t x = x := by
  obtain ⟨y,rfl⟩ := hx
  exact congrArg (q n) (show scalePair t (y,zeroD) = (y,zeroD) by
    exact Prod.ext rfl (Subtype.ext (by simp [scalePair, zeroD])))

/-- Strong deformation retraction from the disk bundle to its zero section. -/
def retraction (n : ℕ) : ContinuousMap.HomotopyEquiv (Cap n) ↥(core n) where
  toFun := ⟨fun x => ⟨scale n 0 x, scale_zero n x⟩,
    Continuous.subtype_mk ((scale_continuous n).comp (continuous_const.prodMk continuous_id)) _⟩
  invFun := ⟨Subtype.val, continuous_subtypeVal⟩
  left_inv := ⟨{
    toFun := fun x => scale n x.1 x.2
    continuous_toFun := scale_continuous n
    map_zero_left := fun _ => rfl
    map_one_left := scale_one n }⟩
  right_inv := ⟨{
    toFun := fun x => x.2
    continuous_toFun := continuous_snd
    map_zero_left := fun x => Subtype.ext (scale_fixed n 0 x.val x.prop).symm
    map_one_left := fun _ => rfl }⟩

end

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem homology_comp (f : C(X,Y)) (g : C(Y,X))
    (h : (g.comp f).Homotopic (ContinuousMap.id X)) (n : ℕ) :
    homologyMap (singular.map (TopCat.ofHom f)) n ≫
      homologyMap (singular.map (TopCat.ofHom g)) n = 𝟙 _ := by
  rw [← homologyMap_comp, ← Functor.map_comp]
  obtain ⟨H⟩ := h
  have HH : TopCat.Homotopy (TopCat.ofHom f ≫ TopCat.ofHom g) (𝟙 (TopCat.of X)) := H
  exact (TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor HH Q n).trans
    (by change homologyMap (singular.map (𝟙 (TopCat.of X))) n = _
        rw [singular.map_id, homologyMap_id])

/-- Passage from a topological homotopy equivalence to homology with rational coefficients. -/
def homologyIso (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) :
    (chains (TopCat.of X)).homology n ≅ (chains (TopCat.of Y)).homology n where
  hom := homologyMap (singular.map (TopCat.ofHom e.toFun)) n
  inv := homologyMap (singular.map (TopCat.ofHom e.invFun)) n
  hom_inv_id := homology_comp _ _ e.left_inv n
  inv_hom_id := homology_comp _ _ e.right_inv n

theorem contractibleHomology (A : Type) [TopologicalSpace A] [ContractibleSpace A]
    (n : ℕ) (hn : n ≠ 0) : IsZero ((chains (TopCat.of A)).homology n) :=
  (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace V n Q (TopCat.of Unit) hn).of_iso
    (homologyIso (ContractibleSpace.hequiv_unit A).some n)

end CapHomology
