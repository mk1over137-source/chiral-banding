-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.RadialSpan
public import ChiralBand.Joint.NaturalPrism

@[expose] public section

/-! Sweep a chain toward a point in sufficiently short time intervals.
Only its boundary has to be small. -/
noncomputable section
namespace CapHomology.Mesh.Radial
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Simplicial Universal

variable {X : Type} [MetricSpace X]
abbrev Cn (X : Type) [TopologicalSpace X] (n : ℕ) := (chains (TopCat.of X)).X n
abbrev d (X : Type) [TopologicalSpace X] (n : ℕ) := (chains (TopCat.of X)).d (n+1) n

def move {n : ℕ} (ε : ℝ) (w : Q ⟶ Cn X n) : Prop :=
  ∃ u ∈ fine X n ε, ∃ p : Q ⟶ Cn X (n+1), u - w = p ≫ d X n

variable {n : ℕ} {δ ε : ℝ} {f g : TopCat.of X ⟶ TopCat.of X}

theorem step (H : TopCat.Homotopy f g)
    (h : ∀ x y : X, dist x y < δ → ∀ s t : unitInterval, dist (H (s,x)) (H (t,y)) < ε)
    (w : Q ⟶ Cn X (n+1)) (hw : w ≫ d X n ∈ fine X n δ)
    (hg : move ε (w ≫ (singular.map g).f (n+1))) :
    move ε (w ≫ (singular.map f).f (n+1)) := by
  obtain ⟨u,hu,p,hp⟩ := hg
  let T : Homotopy (singular.map f) (singular.map g) := H.singularChainComplexFunctorObjMap Q
  refine ⟨(w ≫ d X n) ≫ T.hom n (n+1) + u,
    Submodule.add_mem _ (prism_fine H n δ ε h _ hw) hu,
    p - w ≫ T.hom (n+1) (n+2), ?_⟩
  have eq := T.comm (n+1)
  rw [Homotopy.dNext_succ_chainComplex,Homotopy.prevD_chainComplex] at eq
  unfold d at *
  rw [eq,Preadditive.comp_add,Preadditive.comp_add,Preadditive.sub_comp,
    ← hp,Category.assoc,Category.assoc]
  abel

theorem end_move (a : X) (he : 0 < ε) (w : Q ⟶ Cn X n) :
    move ε (w ≫ (singular.map (TopCat.ofHom (ContinuousMap.const X a))).f n) := by
  let F := (singular.map (TopCat.ofHom (ContinuousMap.const X a))).f n
  refine ⟨w ≫ F,?_,0,by rw [sub_self,Limits.zero_comp]⟩
  let T : Submodule ℚ (Q ⟶ Cn X n) :=
    { carrier := {v | v ≫ F ∈ fine X n ε}
      zero_mem' := by change (0 : Q ⟶ Cn X n) ≫ F ∈ fine X n ε; rw [Limits.zero_comp]; exact Submodule.zero_mem _
      add_mem' := fun {x y} hx hy => by
        change (x+y) ≫ F ∈ fine X n ε
        rw [Preadditive.add_comp]
        exact Submodule.add_mem _ hx hy
      smul_mem' := fun c x hx => by
        change (c • x) ≫ F ∈ fine X n ε
        rw [Linear.smul_comp]
        exact Submodule.smul_mem _ c hx }
  apply gen_span T _ w
  intro z
  change gen z ≫ (singular.map (TopCat.ofHom (ContinuousMap.const X a))).f n ∈ fine X n ε
  rw [gen_map]
  apply Submodule.subset_span
  refine ⟨_,rfl,fun i j => ?_⟩
  change dist a a < ε
  rwa [dist_self]

variable {a : X} (H : (ContinuousMap.id X).Homotopy (ContinuousMap.const X a))

def slice (t : unitInterval) : TopCat.of X ⟶ TopCat.of X :=
  TopCat.ofHom ⟨fun x => H (t,x),by fun_prop⟩

def strip (r t : unitInterval) : TopCat.Homotopy (slice H r) (slice H t) where
  toFun p := H (Set.Icc.convexComb r t p.1,p.2)
  continuous_toFun := H.continuous.comp
    (((Set.Icc.continuous_convexComb r t).comp continuous_fst).prodMk continuous_snd)
  map_zero_left x := by rw [Set.Icc.convexComb_zero]; rfl
  map_one_left x := by rw [Set.Icc.convexComb_one]; rfl

theorem shrink [CompactSpace X] [ContractibleSpace X] (n : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ δ > 0, ∀ w : Q ⟶ Cn X (n+1), w ≫ d X n ∈ fine X n δ → move ε w := by
  obtain ⟨a,⟨H⟩⟩ := id_nullhomotopic X
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous H.continuous) ε he
  obtain ⟨t,t0,tm,⟨N,tN⟩,small⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (c := fun x : unitInterval => Metric.ball x (δ/2))
      (fun _ => Metric.isOpen_ball)
      (fun x _ => Set.mem_iUnion.mpr ⟨x,Metric.mem_ball_self (by positivity)⟩)
  refine ⟨δ,hd,fun w hw => ?_⟩
  have aux (i : ℕ) (hi : i ≤ N) : move ε (w ≫ (singular.map (slice H (t i))).f (n+1)) := by
    induction hi using Nat.decreasingInduction with
    | self =>
      have e : slice H (t N) = TopCat.ofHom (ContinuousMap.const X a) := by
        rw [tN N le_rfl]
        ext x
        exact H.map_one_left x
      rw [e]
      exact end_move a he w
    | of_succ i _ ih =>
      refine step (strip H (t i) (t (i+1))) ?_ w hw ih
      intro x y hxy s r
      obtain ⟨z,hz⟩ := small i
      have hs (b : unitInterval) : dist (Set.Icc.convexComb (t i) (t (i+1)) b) z < δ/2 :=
        hz ⟨Set.Icc.le_convexComb (tm (Nat.le_succ i)) b,
          Set.Icc.convexComb_le (tm (Nat.le_succ i)) b⟩
      apply hδ (a := (Set.Icc.convexComb (t i) (t (i+1)) s,x))
        (b := (Set.Icc.convexComb (t i) (t (i+1)) r,y))
      rw [Prod.dist_eq]
      exact max_lt ((dist_triangle_right _ _ z).trans_lt (by linarith [hs s,hs r])) hxy
  have e : slice H (t 0) = 𝟙 (TopCat.of X) := by
    rw [t0]
    ext x
    exact H.map_zero_left x
  have h := aux 0 (Nat.zero_le _)
  rw [e,singular.map_id,id_f,Category.comp_id] at h
  exact h

end CapHomology.Mesh.Radial
