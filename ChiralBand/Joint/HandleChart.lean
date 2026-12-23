-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.CharacterHandles

@[expose] public section

/-!
# Simply connected neighborhoods of a polar handle trace

Small Euclidean balls give neighborhoods on the lens space via the local
inverse of the quotient and a sphere chart. The polar retraction preserves
the projection to the incoming lens space, so it restricts over each such
neighborhood. The contractible handle interior covers the remaining points.
-/
namespace HandleChart
open LensTower LensTower.Cyclic CapHomology.RealHandle
open Topology Metric unitInterval
open scoped ContinuousMap

theorem lens : ChartCondition L9 := by
  intro y
  obtain ⟨x,rfl⟩ := covering9.toIsQuotientMap.surjective y
  let h := covering9.isCoveringMap.isLocalHomeomorph
  let _ : Fact (Module.finrank ℝ LensTower.V = 3 + 1) := ⟨dimV⟩
  let E := EuclideanSpace ℝ (Fin 3)
  let e := (h.localInverseAt x).trans (chartAt E x)
  have hx : q9 x ∈ e.source := by
    refine ⟨h.apply_self_mem_localInverseAt_source, ?_⟩
    change h.localInverseAt x (q9 x) ∈ (chartAt E x).source
    rw [h.localInverseAt_apply_self]
    exact mem_chart_source E x
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp e.open_target _ (e.map_source hx)
  let := Metric.contractibleSpace_ball (x := e (q9 x)) hr
  refine ⟨e.symm '' ball (e (q9 x)) r, e.isOpen_image_symm_of_subset_target isOpen_ball sub,
    ⟨_,mem_ball_self hr,e.left_inv hx⟩,?_⟩
  exact (e.symm.homeomorphOfImageSubsetSource sub rfl).symm.toHomotopyEquiv.simplyConnectedSpace

variable {W L : Type} [TopologicalSpace W] [TopologicalSpace L] {k : ℕ}

/-- The radial expansion and collar homotopy both preserve the projected point. -/
theorem fiberRetraction (A : Adjunction W L k) :
    ∃ H : ContinuousMap.Homotopy (A.spine.comp A.proj) (ContinuousMap.id A.U),
      ∀ t x, A.proj (H (t,x)) = A.proj x := by
  have h : Function.FactorsThrough A.expand A.qU := by
    apply A.matchU
    intro z
    ext1 t
    change A.shell (z,Adjunction.slide (Adjunction.top,t)) = A.base (A.attach z,1)
    rw [Adjunction.slide_top, A.wall]
  have a : ∀ x, A.expand x 0 = A.base (A.back (A.qU x)) := by
    rintro (x|⟨z,r⟩)
    · change A.base x = A.base (A.back (A.base x))
      rw [A.back_base]
    · change A.shell (z,Adjunction.slide (r,0)) = A.base (A.back (A.shell (z,r)))
      rw [Adjunction.slide_zero,A.wall,A.back_shell]
  have b : ∀ x, A.expand x 1 = A.qU x := by
    rintro (x|⟨z,r⟩)
    · rfl
    · change A.shell (z,Adjunction.slide (r,1)) = A.shell (z,r)
      rw [Adjunction.slide_one]
  obtain ⟨G,hG⟩ := deform A.quotientU (A.base.comp A.back) (.id _) A.expand h a b
  have preserve (t : I) (x : ↥A.U) : A.proj (G (t,x)) = A.proj x := by
    obtain ⟨y,rfl⟩ := A.quotientU.surjective x
    rw [hG]
    rcases y with y | ⟨z,r⟩
    · rfl
    · change (A.back (A.shell (z,Adjunction.slide (r,t)))).1 = (A.back (A.shell (z,r))).1
      rw [A.back_shell, A.back_shell]
  let F : ContinuousMap.Homotopy (A.spine.comp A.proj) (A.base.comp A.back) :=
    ⟨⟨fun p => A.base ((A.back p.2).1,p.1 * (A.back p.2).2), by fun_prop⟩,
       fun x => by simp [Adjunction.spine, Adjunction.proj], fun x => by simp⟩
  have preserveF (t : I) (x : ↥A.U) : A.proj (F (t,x)) = A.proj x := by
    change (A.back (A.base ((A.back x).1,t * (A.back x).2))).1 = (A.back x).1
    rw [A.back_base]
  refine ⟨F.trans G, fun t x => ?_⟩
  rw [ContinuousMap.Homotopy.trans_apply]
  split
  · exact preserveF _ x
  · exact preserve _ x

theorem restrict (A : Adjunction W L k) (S : Set L) :
    Nonempty (↥(A.proj ⁻¹' S) ≃ₕ ↥S) := by
  obtain ⟨H, hH⟩ := fiberRetraction A
  let p : C(↥(A.proj ⁻¹' S), ↥S) := ⟨S.restrictPreimage A.proj, A.proj.continuous.restrictPreimage⟩
  have mem (x : ↥S) : A.spine x.val ∈ A.proj ⁻¹' S := by
    rw [Set.mem_preimage, A.proj_spine]
    exact x.property
  let s : C(↥S, ↥(A.proj ⁻¹' S)) := ⟨fun x ↦ ⟨A.spine x.val, mem x⟩, by fun_prop⟩
  have stay (z : I × ↥(A.proj ⁻¹' S)) : H (z.1,z.2.val) ∈ A.proj ⁻¹' S := by
    rw [Set.mem_preimage, hH]
    exact z.2.property
  refine ⟨p,s,⟨⟨⟨fun z ↦ ⟨H (z.1,z.2.val), stay z⟩, by fun_prop⟩, ?_, ?_⟩⟩, ?_⟩
  · exact fun x ↦ Subtype.ext (H.apply_zero x.val)
  · exact fun x ↦ Subtype.ext (H.apply_one x.val)
  · have eq : p.comp s = ContinuousMap.id _ :=
      ContinuousMap.ext fun x ↦ Subtype.ext (A.proj_spine x.val)
    rw [eq]

variable (A : Adjunction W L9 1)

theorem chartsU : ChartCondition ↥A.U := by
  intro x
  obtain ⟨S, hS, hx, hs⟩ := lens (A.proj x)
  obtain ⟨e⟩ := restrict A S
  let := hs.simplyConnectedSpace
  exact ⟨_, hS.preimage A.proj.continuous, hx, e.simplyConnectedSpace⟩

include A in
theorem charts : ChartCondition W := by
  intro x
  rcases A.eitherSide x with hu | hv
  · obtain ⟨S, hS, hx, hs⟩ := chartsU A ⟨x,hu⟩
    exact ⟨Subtype.val '' S, A.openU.isOpenMap_subtypeVal _ hS, ⟨⟨x,hu⟩,hx,rfl⟩,
      IsEmbedding.subtypeVal.isSimplyConnected_image.mpr hs⟩
  · exact ⟨A.V, A.openV, hv, A.handleSimplyConnected⟩

include A in
theorem connected : PathConnectedSpace W := by
  have hu := isPathConnected_iff_pathConnectedSpace.mpr
    (Adjunction.pathConnectedOfEquiv A.ontoEnd)
  rw [pathConnectedSpace_iff_univ, ← A.union]
  exact hu.union A.handleSimplyConnected.isPathConnected A.overlapConnected.nonempty

include A in
theorem locally : LocallyPathConnectedSpace W := by
  let _ : Fact (Module.finrank ℝ LensTower.V = 3 + 1) := ⟨dimV⟩
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨by simp⟩
  let := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) S3
  let := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) CapHomology.S1
  let : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  exact A.quotientGlue.locallyPathConnectedSpace

include A in
theorem cyclicCover [PathConnectedSpace W] [LocallyPathConnectedSpace W]
    {b : W} (χ : FundamentalGroup W b →* Deck) : IsCoveringMap (pr χ) :=
  covering χ (charts A)

end HandleChart
