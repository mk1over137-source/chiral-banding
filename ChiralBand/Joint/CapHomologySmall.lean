-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.CapHomologyBounds
public import ChiralBand.Joint.SimplexTools

@[expose] public section

/-!
# Reduction to subdivision of singular chains

Every chain map from the two pieces into the union is canonical. Degreewise
injectivity is proved by splitting on the simplex generators. The splitting
is not required to be a chain map.
-/
noncomputable section
namespace CapHomology
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Simplicial

namespace Cuts
variable {X : Type} [TopologicalSpace X] (a b : X)
abbrev S (T : Type) [TopologicalSpace T] := TopCat.toSSet.obj (TopCat.of T)
abbrev small := pushout (singular.map (left a b)) (singular.map (right a b))
abbrev inj (t : X) {n : ℕ} (x : S (puncture t) _⦋n⦌) : S X _⦋n⦌ :=
  (TopCat.toSSet.map (into t)).app _ x

theorem inj_injective (t : X) {n : ℕ} :
    Function.Injective (inj t (n := n)) := by
  intro x y e
  apply ((TopCat.of (puncture t)).toSSetObjEquiv _).injective
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  exact congrArg (fun w => (TopCat.of X).toSSetObjEquiv _ w z) e

theorem seam_simplex {n : ℕ} (x : S (puncture a) _⦋n⦌) (y : S (puncture b) _⦋n⦌)
    (h : inj a x = inj b y) :
    ∃ z : S (overlap a b) _⦋n⦌,
      (TopCat.toSSet.map (left a b)).app _ z = x ∧
      (TopCat.toSSet.map (right a b)).app _ z = y := by
  let f := (TopCat.of (puncture a)).toSSetObjEquiv _ x
  let g := (TopCat.of (puncture b)).toSSetObjEquiv _ y
  have e : ∀ z, (f z).val = (g z).val :=
    fun z => congrArg (fun w => (TopCat.of X).toSSetObjEquiv _ w z) h
  let k : C(Convexity.StdSimplex ℝ (Fin (n+1)),overlap a b) :=
    ⟨fun z => ⟨f z, by rw [e]; exact (g z).prop⟩, f.continuous.subtype_mk (fun z => by rw [e]; exact (g z).prop)⟩
  refine ⟨((TopCat.of (overlap a b)).toSSetObjEquiv _).symm k, ?_, ?_⟩
  · apply ((TopCat.of (puncture a)).toSSetObjEquiv _).injective
    apply ContinuousMap.ext
    intro z
    rw [simplex_post, Equiv.apply_symm_apply]
    rfl
  · apply ((TopCat.of (puncture b)).toSSetObjEquiv _).injective
    apply ContinuousMap.ext
    intro z
    rw [simplex_post, Equiv.apply_symm_apply]
    exact Subtype.ext (e z)

def lhs {n : ℕ} (x : S (puncture a) _⦋n⦌) : Q ⟶ (small a b).X n :=
  (S (puncture a)).ιChainComplex x ≫
    (pushout.inl (singular.map (left a b)) (singular.map (right a b))).f n

def rhs {n : ℕ} (y : S (puncture b) _⦋n⦌) : Q ⟶ (small a b).X n :=
  (S (puncture b)).ιChainComplex y ≫
    (pushout.inr (singular.map (left a b)) (singular.map (right a b))).f n

theorem seam_eq {n : ℕ} (x : S (puncture a) _⦋n⦌) (y : S (puncture b) _⦋n⦌)
    (h : inj a x = inj b y) : lhs a b x = rhs a b y := by
  obtain ⟨z,rfl,rfl⟩ := seam_simplex a b x y h
  erw [lhs, rhs, ← SSet.ι_chainComplexMap_f, ← SSet.ι_chainComplexMap_f,
    Category.assoc, Category.assoc]
  have e := congrArg (fun g => HomologicalComplex.Hom.f g n)
    (IsPushout.of_hasPushout (singular.map (left a b)) (singular.map (right a b))).w
  exact congrArg (fun g => (S (overlap a b)).ιChainComplex z ≫ g) e

theorem choose_on_simplex {n : ℕ} (s : S X _⦋n⦌) :
    ∃ u : Q ⟶ (small a b).X n, (∀ x, inj a x = s → u = lhs a b x) ∧
      (∀ y, inj b y = s → u = rhs a b y) := by
  by_cases h : ∃ x, inj a x = s
  · obtain ⟨x,rfl⟩ := h
    exact ⟨lhs a b x, fun _ e => congrArg _ (inj_injective _ e).symm,
      fun y e => seam_eq a b x y e.symm⟩
  · by_cases k : ∃ y, inj b y = s
    · obtain ⟨y,rfl⟩ := k
      exact ⟨rhs a b y, fun x e => (h ⟨x,e⟩).elim,
        fun _ e => congrArg _ (inj_injective _ e).symm⟩
    · exact ⟨0,fun x e => (h ⟨x,e⟩).elim,fun y e => (k ⟨y,e⟩).elim⟩

def splitting (n : ℕ) : (chains (TopCat.of X)).X n ⟶ (small a b).X n :=
  Sigma.desc (fun x : S X _⦋n⦌ => (choose_on_simplex a b x).choose)

theorem ι_split {n : ℕ} (s : S X _⦋n⦌) :
    (S X).ιChainComplex s ≫ splitting a b n = (choose_on_simplex a b s).choose :=
  Sigma.ι_comp_desc (f := fun _ : S X _⦋n⦌ => Q) _ s

theorem split_id (n : ℕ) :
    (comparison a b).f n ≫ splitting a b n = 𝟙 _ := by
  let i := singular.map (left a b)
  let j := singular.map (right a b)
  let ev := HomologicalComplex.eval V (.down ℕ) n
  have sq := (IsPushout.of_hasPushout i j).map ev
  apply sq.hom_ext
  · change (pushout.inl i j).f n ≫ _ = (pushout.inl i j).f n ≫ 𝟙 _
    have eq : pushout.inl i j ≫ comparison a b = singular.map (into a) := pushout.inl_desc _ _ _
    rw [← Category.assoc, ← HomologicalComplex.comp_f, eq, Category.comp_id]
    apply SSet.chainComplex_hom_ext (X := S (puncture a)) (R := Q)
    intro x
    erw [← Category.assoc, SSet.ι_chainComplexMap_f, ι_split]
    exact (choose_on_simplex a b (inj a x)).choose_spec.1 _ rfl
  · change (pushout.inr i j).f n ≫ _ = (pushout.inr i j).f n ≫ 𝟙 _
    have eq : pushout.inr i j ≫ comparison a b = singular.map (into b) := pushout.inr_desc _ _ _
    rw [← Category.assoc, ← HomologicalComplex.comp_f, eq, Category.comp_id]
    apply SSet.chainComplex_hom_ext (X := S (puncture b)) (R := Q)
    intro y
    erw [← Category.assoc, SSet.ι_chainComplexMap_f, ι_split]
    exact (choose_on_simplex a b (inj b y)).choose_spec.2 _ rfl

theorem mono_comparison (n : ℕ) : Mono ((comparison a b).f n) := by
  have : Mono ((comparison a b).f n ≫ splitting a b n) := by rw [split_id]; infer_instance
  exact mono_of_mono _ (splitting a b n)

end Cuts

section
variable {A B : Chain} (p : A ⟶ B) (n : ℕ)

/-- A map from Q to the chain module is a single rational chain. We allow the
amount of subdivision to depend on that chain. -/
def RefinesAt : Prop := ∀ x : Q ⟶ B.X n, ∃ f : B ⟶ B,
    Nonempty (_root_.Homotopy f (𝟙 B)) ∧ ∃ y : Q ⟶ A.X n, y ≫ p.f n = x ≫ f.f n

theorem epiOfRefinesAt (hm : ∀ i, Mono (p.f i)) (h : RefinesAt p n) :
    Epi (homologyMap p n) := by
  apply (ModuleCat.epi_iff_surjective _).mpr
  intro u
  let e : Q ⟶ B.homology n :=
    ModuleCat.ofHom ((LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight u)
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
  refine ⟨(v ≫ A.homologyπ n) (1 : ℚ), ?_⟩
  have r := ConcreteCategory.congr_hom e' (1 : ℚ)
  exact r.trans (one_smul ℚ u)
end

namespace Cuts
open Filter
variable {X : Type} [TopologicalSpace X] {a b : X}

/-- It suffices that the individual simplex summands eventually land in the
small complex. No uniform subdivision depth over all simplices is required. -/
structure Refinement (a b : X) (n : ℕ) where
  op : ℕ → (chains (TopCat.of X) ⟶ chains (TopCat.of X))
  homotopy (k : ℕ) : _root_.Homotopy (op k) (𝟙 _)
  onSimplex (x : S X _⦋n⦌) : ∀ᶠ k in atTop, ∃ y : Q ⟶ (small a b).X n,
    y ≫ (comparison a b).f n = (S X).ιChainComplex x ≫ (op k).f n

namespace Refinement
variable {n : ℕ} (r : Refinement a b n)

/-- Chains eventually contained in the image of small chains. -/
def eventual : Submodule ℚ ((chains (TopCat.of X)).X n) where
  carrier := {z | ∀ᶠ k in atTop, (r.op k).f n z ∈ LinearMap.range ((comparison a b).f n).hom}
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

theorem all_mem (z : (chains (TopCat.of X)).X n) : z ∈ r.eventual := by
  let π := ModuleCat.ofHom r.eventual.mkQ
  have h : π = 0 := by
    apply SSet.chainComplex_hom_ext (X := S X) (R := Q)
    intro x
    erw [Limits.comp_zero]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    apply (Submodule.Quotient.mk_eq_zero r.eventual).mpr
    change ∀ᶠ k in atTop, (r.op k).f n ((S X).ιChainComplex (R := Q) x t) ∈
      LinearMap.range ((comparison a b).f n).hom
    filter_upwards [r.onSimplex x] with k hk
    obtain ⟨y,hy⟩ := hk
    exact ⟨y t,ConcreteCategory.congr_hom hy t⟩
  exact (Submodule.Quotient.mk_eq_zero r.eventual).mp (ConcreteCategory.congr_hom h z)

include r in
theorem refines : RefinesAt (comparison a b) n := by
  intro x
  have h : ∀ᶠ k in atTop, (r.op k).f n (x (1 : ℚ)) ∈
      LinearMap.range ((comparison a b).f n).hom := r.all_mem _
  obtain ⟨k,y,hy⟩ := h.exists
  refine ⟨r.op k, ⟨r.homotopy k⟩, ModuleCat.ofHom ((LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight y), ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  change (comparison a b).f n ((1 : ℚ) • y) = _
  rw [one_smul]
  exact hy

include r in
theorem smallAt : SmallAt a b n :=
  epiOfRefinesAt _ n (mono_comparison a b) r.refines

end Refinement

abbrev value {n : ℕ} (z : S X _⦋n⦌) :=
  (TopCat.of X).toSSetObjEquiv _ z

theorem avoids_lift (t : X) {n : ℕ} (z : S X _⦋n⦌)
    (ht : ∀ u, value z u ≠ t) : ∃ x, inj t x = z := by
  let w : C(Convexity.StdSimplex ℝ (Fin (n+1)), puncture t) :=
    ⟨fun u => ⟨value z u, ht u⟩, (value z).continuous.subtype_mk ht⟩
  refine ⟨((TopCat.of (puncture t)).toSSetObjEquiv _).symm w, ?_⟩
  apply ((TopCat.of X).toSSetObjEquiv _).injective
  apply ContinuousMap.ext
  intro u
  rw [inj, simplex_post, Equiv.apply_symm_apply]
  rfl

theorem avoids_factor {n : ℕ} (z : S X _⦋n⦌)
    (ht : (∀ u, value z u ≠ a) ∨ (∀ u, value z u ≠ b)) :
    ∃ y : Q ⟶ (small a b).X n, y ≫ (comparison a b).f n = (S X).ιChainComplex z := by
  rcases ht with h | h
  · obtain ⟨x,rfl⟩ := avoids_lift a z h
    refine ⟨lhs a b x, ?_⟩
    erw [lhs, Category.assoc, ← HomologicalComplex.comp_f, comparison, pushout.inl_desc]
    exact SSet.ι_chainComplexMap_f _ _ _ _ _
  · obtain ⟨x,rfl⟩ := avoids_lift b z h
    refine ⟨rhs a b x, ?_⟩
    erw [rhs, Category.assoc, ← HomologicalComplex.comp_f, comparison, pushout.inr_desc]
    exact SSet.ι_chainComplexMap_f _ _ _ _ _

end Cuts

namespace Mesh
open Cuts Filter
variable {X : Type} [MetricSpace X] {n : ℕ}

/-- The span of simplices whose pairwise image distances are below ε. -/
def fine (X : Type) [MetricSpace X] (n : ℕ) (ε : ℝ) :
    Submodule ℚ (Q ⟶ (chains (TopCat.of X)).X n) :=
  Submodule.span ℚ {w | ∃ z : S X _⦋n⦌, w = (S X).ιChainComplex z ∧
    ∀ u v, dist (value z u) (value z v) < ε}

theorem small_factor {a b : X} {w : Q ⟶ (chains (TopCat.of X)).X n}
    (h : w ∈ fine X n (dist a b)) :
    ∃ y : Q ⟶ (small a b).X n, y ≫ (comparison a b).f n = w := by
  unfold fine at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z,rfl,ht⟩ := hx
    apply avoids_factor
    by_cases ha : ∀ u, value z u ≠ a
    · exact Or.inl ha
    push Not at ha
    obtain ⟨u,hu⟩ := ha
    right
    intro v hv
    have := ht u v
    rw [hu,hv] at this
    exact lt_irrefl _ this
  | zero => exact ⟨0,Limits.zero_comp⟩
  | add x y _ _ hx hy =>
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨v,rfl⟩ := hy
    exact ⟨u+v, Preadditive.add_comp _ _ _ _ _ _⟩
  | smul c x _ hx =>
    obtain ⟨u,rfl⟩ := hx
    exact ⟨c • u, Linear.smul_comp _ _ _ _ _ _⟩

/-- Data for subdivision. Only a chain homotopy to the
identity and decay of mesh on individual simplices in degree n are needed. -/
structure Data (X : Type) [MetricSpace X] (n : ℕ) where
  op : ℕ → (chains (TopCat.of X) ⟶ chains (TopCat.of X))
  homotopy (k : ℕ) : _root_.Homotopy (op k) (𝟙 _)
  mesh (z : S X _⦋n⦌) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ k in atTop,
    (S X).ιChainComplex z ≫ (op k).f n ∈ fine X n ε

def Data.refinement (d : Data X n) (a b : X) (h : a ≠ b) : Refinement a b n where
  op := d.op
  homotopy := d.homotopy
  onSimplex z := (d.mesh z _ (dist_pos.mpr h)).mono (fun _ hz => small_factor hz)

theorem Data.small (d : Data X n) (a b : X) (h : a ≠ b) : SmallAt a b n :=
  (d.refinement a b h).smallAt

abbrev Delta (n : ℕ) := Convexity.StdSimplex ℝ (Fin (n+1))

/-- The span of the images of a simplex under contracting changes of
parameters. There is no positivity requirement on the chain coefficients. -/
def pieces (z : S X _⦋n⦌) (c : ℝ) : Submodule ℚ (Q ⟶ (chains (TopCat.of X)).X n) :=
  Submodule.span ℚ {w | ∃ (y : S X _⦋n⦌) (p : Delta n → Delta n),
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

/-- This is sufficient for all sphere uses in the rank upper bound. -/
theorem smallSpheres (a : S1) (b : S2) (c : LensTower.S3)
    (a₁ : Step S1 1) (b₁ : Step S2 1) (b₂ : Step S2 2)
    (c₁ : Step LensTower.S3 1) (c₂ : Step LensTower.S3 2) : SmallSpheres :=
  ⟨a,b,c,a₁.data.small _ _ (SphereCuts.opposite a).symm,
    b₁.data.small _ _ (SphereCuts.opposite b).symm, b₂.data.small _ _ (SphereCuts.opposite b).symm,
    c₁.data.small _ _ (SphereCuts.opposite c).symm, c₂.data.small _ _ (SphereCuts.opposite c).symm⟩

end Mesh
end CapHomology
