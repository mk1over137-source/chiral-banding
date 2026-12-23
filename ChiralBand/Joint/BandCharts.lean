module

public import ChiralBand.Statement

@[expose] public section

-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
open ChiralBand
open Set Filter Topology
open scoped ContDiff Matrix
namespace BandCharts

abbrev B := ℝ × ℝ
abbrev A := B × ℝ
noncomputable section

def coord : E3 ≃L[ℝ] (Fin 3 → ℝ) := EuclideanSpace.equiv (Fin 3) ℝ

def tangent (b : B → E3) (p : B) : B →L[ℝ] (Fin 3 → ℝ) :=
  coord.toContinuousLinearMap.comp (fderiv ℝ b p)

/-- A smoothly varying normal vector constructed from the two partial derivatives. -/
def normal (b : B → E3) (p : B) : E3 :=
  coord.symm (crossProduct (tangent b p (1,0)) (tangent b p (0,1)))

/-- A normal displacement with signed parameter, without normalization. -/
def tube (b : B → E3) (z : A) : E3 := b z.1 + z.2 • normal b z.1

@[simp] lemma tube_zero (b : B → E3) (p : B) : tube b (p,0) = b p := by
  simp [tube]

variable {K : Set E3} {b : B → E3}

lemma normal_smooth (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ (normal b) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ b) := hb.fderiv_right (by simp)
  have ht (w : B) : ContDiff ℝ ∞ (fun p => tangent b p w) :=
    coord.contDiff.comp (h.clm_apply contDiff_const)
  apply coord.symm.contDiff.comp
  apply contDiff_pi.mpr
  intro i
  have hu := contDiff_pi.mp (ht (1,0))
  have hv := contDiff_pi.mp (ht (0,1))
  fin_cases i <;> simp [cross_apply] <;> fun_prop

lemma tube_smooth (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ (tube b) :=
  (hb.comp contDiff_fst).add (contDiff_snd.smul ((normal_smooth hb).comp contDiff_fst))

lemma normal_ne_zero (hb : IsBand K b) {p : B} (hp : p ∈ square) :
    coord (normal b p) ≠ 0 := by
  have hi : Function.Injective (tangent b p) := coord.injective.comp (hb.2.2.1 p hp)
  rw [normal, ContinuousLinearEquiv.apply_symm_apply,
    crossProduct_ne_zero_iff_linearIndependent, linearIndependent_fin2]
  change tangent b p (0,1) ≠ 0 ∧ ∀ a : ℝ, a • tangent b p (0,1) ≠ tangent b p (1,0)
  constructor
  · intro he
    have := hi (he.trans (map_zero (tangent b p)).symm)
    simp at this
  · intro a he
    rw [← map_smul] at he
    simpa using congrArg Prod.fst (hi he)

lemma tangent_dot_normal (b : B → E3) (p w : B) :
    tangent b p w ⬝ᵥ coord (normal b p) = 0 := by
  have hw : w = w.1 • ((1,0) : B) + w.2 • ((0,1) : B) := by ext <;> simp
  rw [hw, map_add, map_smul, map_smul, normal, ContinuousLinearEquiv.apply_symm_apply,
    add_dotProduct, smul_dotProduct, smul_dotProduct, dot_self_cross, dot_cross_self]
  simp

lemma tube_deriv (hb : ContDiff ℝ ∞ b) (p : B) (w : A) :
    fderiv ℝ (tube b) (p,0) w = fderiv ℝ b p w.1 + w.2 • normal b p := by
  have h₁ := ((hb.differentiable (by simp)) p).hasFDerivAt.comp (f := Prod.fst) ((p,0) : A) hasFDerivAt_fst
  have h₂ := (((normal_smooth hb).differentiable (by simp)) p).hasFDerivAt.comp (f := Prod.fst)
    ((p,0) : A) hasFDerivAt_fst
  have hd := h₁.add (hasFDerivAt_snd.smul h₂)
  change fderiv ℝ ((b ∘ Prod.fst) + (Prod.snd : A → ℝ) • (normal b ∘ (Prod.fst : A → B))) (p,0) w = _
  rw [hd.fderiv]
  simp

lemma tube_deriv_injective (hb : IsBand K b) {p : B} (hp : p ∈ square) :
    Function.Injective (fderiv ℝ (tube b) (p,0)) := by
  change Function.Injective (fderiv ℝ (tube b) (p,0)).toLinearMap
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  change fderiv ℝ (tube b) (p,0) z = 0 at hz
  rw [tube_deriv hb.1] at hz
  have he := congrArg coord hz
  rw [map_add, map_smul, map_zero] at he
  have he' := congrArg (fun y => y ⬝ᵥ coord (normal b p)) he
  change (tangent b p z.1 + z.2 • coord (normal b p)) ⬝ᵥ coord (normal b p) =
    0 ⬝ᵥ coord (normal b p) at he'
  rw [add_dotProduct, tangent_dot_normal, zero_add, smul_dotProduct, zero_dotProduct,
    smul_eq_mul, mul_eq_zero, dotProduct_self_eq_zero] at he'
  have hz₂ := he'.resolve_right (normal_ne_zero hb hp)
  rw [hz₂, zero_smul, add_zero] at hz
  exact Prod.ext (hb.2.2.1 p hp (hz.trans (map_zero _).symm)) hz₂

lemma tube_strict (hb : IsBand K b) {p : B} (hp : p ∈ square) :
    ∃ d : A ≃L[ℝ] E3, HasStrictFDerivAt (tube b) (d : A →L[ℝ] E3) (p,0) := by
  have hrank : Module.finrank ℝ A = Module.finrank ℝ E3 := by
    norm_num [A, B, E3, Module.finrank_prod, finrank_euclideanSpace]
  let d := (LinearEquiv.ofInjectiveOfFinrankEq
    (fderiv ℝ (tube b) (p,0)).toLinearMap (tube_deriv_injective hb hp)
    hrank).toContinuousLinearEquiv
  have hd : HasStrictFDerivAt (tube b) (d : A →L[ℝ] E3) (p,0) :=
    (tube_smooth hb.1).hasStrictFDerivAt (by simp)
  exact ⟨d,hd⟩

lemma tube_local (hb : IsBand K b) {p : B} (hp : p ∈ square) :
    ∃ e : OpenPartialHomeomorph A E3, (e : A → E3) = tube b ∧ (p,0) ∈ e.source := by
  obtain ⟨d,hd⟩ := tube_strict hb hp
  exact ⟨hd.toOpenPartialHomeomorph (tube b), rfl, hd.mem_toOpenPartialHomeomorph_source⟩

/-- Local charts which agree on the same ambient function can be restricted to a single
chart around a compact subspace on which that function is already injective. -/
lemma compact_chart {X Y : Type*} [TopologicalSpace X] [Nonempty X] [TopologicalSpace Y]
    [T2Space Y] {C : Set X} (hc : IsCompact C) {f : X → Y} (hf : Continuous f)
    (hi : InjOn f C) (hl : ∀ x ∈ C, ∃ e : OpenPartialHomeomorph X Y,
      (e : X → Y) = f ∧ x ∈ e.source) :
    ∃ e : OpenPartialHomeomorph X Y, (e : X → Y) = f ∧ C ⊆ e.source := by
  let D : Set (X × X) := {z | f z.1 = f z.2 → z.1 = z.2}
  have hD : C ×ˢ C ⊆ interior D := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    by_cases hxy : x = y
    · subst y
      obtain ⟨e,he,hex⟩ := hl x hx
      refine mem_interior_iff_mem_nhds.mpr (mem_of_superset
        ((e.open_source.prod e.open_source).mem_nhds (mk_mem_prod hex hex)) ?_)
      rintro ⟨v,w⟩ ⟨hv,hw⟩
      change f v = f w → v = w
      rw [← he]
      exact e.injOn hv hw
    · have hne : f x ≠ f y := fun h => hxy (hi hx hy h)
      have ho := isOpen_ne_fun (hf.comp (continuous_fst (Y := X))) (hf.comp continuous_snd)
      refine mem_interior_iff_mem_nhds.mpr
        (mem_of_superset (ho.mem_nhds (x := (x,y)) hne) ?_)
      exact fun _ h h' => False.elim (h h')
  obtain ⟨u,v,hu,hv,hcu,hcv,huv⟩ := generalized_tube_lemma hc hc isOpen_interior hD
  let G := {a : X | map f (𝓝 a) = 𝓝 (f a)}
  have hG : C ⊆ interior G := by
    intro x hx
    obtain ⟨e,he,hex⟩ := hl x hx
    refine mem_interior_iff_mem_nhds.mpr (mem_of_superset (e.open_source.mem_nhds hex) ?_)
    intro y hy
    change map f (𝓝 y) = 𝓝 (f y)
    rw [← he]
    exact e.map_nhds_eq hy
  let W := (u ∩ v) ∩ interior G
  have hw : IsOpen W := (hu.inter hv).inter isOpen_interior
  have hin : InjOn f W := by
    intro x hx y hy he
    exact (show (x,y) ∈ D from interior_subset (huv (mk_mem_prod hx.1.1 hy.1.2))) he
  have hop : IsOpenMap (W.domRestrict f) := by
    apply IsOpenMap.of_nhds_le
    intro x
    change 𝓝 (f x.val) ≤ map (f ∘ Subtype.val) (𝓝 x)
    rw [← Filter.map_map, hw.isOpenEmbedding_subtypeVal.map_nhds_eq]
    exact le_of_eq (Eq.symm (show map f (𝓝 x.val) = 𝓝 (f x.val) from
      (show x.val ∈ G from interior_subset x.property.2)))
  refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict (hin.toPartialEquiv f W)
    hf.continuousOn hop hw, rfl, ?_⟩
  exact fun _ h => ⟨⟨hcu h,hcv h⟩, hG h⟩

lemma compact_square : IsCompact square := isCompact_Icc.prod isCompact_Icc

/-- The band admits a single three-dimensional chart on a neighborhood of the
entire closed square, corners included. -/
theorem tube_chart (hb : IsBand K b) :
    ∃ e : OpenPartialHomeomorph A E3, (e : A → E3) = tube b ∧
      square ×ˢ ({0} : Set ℝ) ⊆ e.source := by
  refine compact_chart (compact_square.prod isCompact_singleton)
    (tube_smooth hb.1).continuous ?_ ?_
  · rintro ⟨p,t⟩ ⟨hp,ht⟩ ⟨q,u⟩ ⟨hq,hu⟩ he
    change t = 0 at ht
    change u = 0 at hu
    subst t u
    rw [tube_zero, tube_zero] at he
    exact Prod.ext (hb.2.1 hp hq he) rfl
  · rintro ⟨p,t⟩ ⟨hp,ht⟩
    change t = 0 at ht
    subst t
    exact tube_local hb hp

/-- Any neighborhood of a parameter contains the full inverse branch needed to
trace a sufficiently short portion of the embedded knot. At zero this wraps
through period one. -/
lemma short_branch {γ : ℝ → E3} (hc : Continuous γ) (hp : Function.Periodic γ 1)
    (hi : InjOn γ (Ico 0 1)) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) {U : Set ℝ}
    (hu : U ∈ 𝓝 t) : ∀ᶠ y in 𝓝 (γ t), y ∈ range γ → ∃ u ∈ U, γ u = y := by
  obtain ⟨W,hwu,hwo,htw⟩ := mem_nhds_iff.mp hu
  let V := W ∪ (fun r : ℝ => r - 1) ⁻¹' W
  have hvo : IsOpen V := hwo.union (hwo.preimage (by fun_prop))
  have hr : γ '' Icc 0 1 = range γ := by simpa using hp.image_Icc one_pos 0
  have hsv (r : ℝ) (hr' : r ∈ Icc (0 : ℝ) 1) (he : γ r = γ t) : r ∈ V := by
    rcases hr'.2.eq_or_lt with h|h
    · subst r
      have he₀ : γ 0 = γ t := (show γ 1 = γ 0 by simpa using hp 0).symm.trans he
      have ht₀ := hi (show (0 : ℝ) ∈ Ico 0 1 from ⟨le_rfl,one_pos⟩) ht he₀
      right
      change (1 : ℝ) - 1 ∈ W
      rwa [sub_self, ht₀]
    · left
      rwa [hi (show r ∈ Ico 0 1 from ⟨hr'.1,h⟩) ht he]
  have hclosed : IsClosed (γ '' (Icc 0 1 \ V)) :=
    ((isCompact_Icc.diff hvo).image hc).isClosed
  have hnot : γ t ∉ γ '' (Icc 0 1 \ V) := by
    rintro ⟨r,hr',he⟩
    exact hr'.2 (hsv r hr'.1 he)
  filter_upwards [hclosed.isOpen_compl.mem_nhds hnot] with y hy hy'
  rw [← hr] at hy'
  obtain ⟨r,hr',rfl⟩ := hy'
  have hrV : r ∈ V := by
    by_contra h
    exact hy ⟨r,⟨hr',h⟩,rfl⟩
  rcases hrV with h|h
  · exact ⟨r,hwu h,rfl⟩
  · exact ⟨r-1,hwu h,hp.sub_eq r⟩

lemma knot_compact (hk : IsSmoothKnot K) : IsCompact K := by
  obtain ⟨γ,hγ,hp,_,_,rfl⟩ := hk
  rw [← hp.image_Icc one_pos 0]
  exact isCompact_Icc.image hγ.continuous

/-- At every point of a smooth knot, a local parameter can be recovered by a
differentiable function of the ambient point. The regularity assumption on the
parametrization supplies a nondegenerate linear projection. -/
lemma knot_parameter (hk : IsSmoothKnot K) {y : E3} (hy : y ∈ K) :
    ∃ (γ : ℝ → E3) (g : E3 → ℝ), ContDiff ℝ ∞ γ ∧ DifferentiableAt ℝ g y ∧
      γ (g y) = y ∧ ∀ᶠ z in 𝓝 y, z ∈ K → γ (g z) = z := by
  obtain ⟨γ,hγ,hp,hi,hd,rfl⟩ := hk
  have hr : γ '' Icc 0 1 = range γ := by simpa using hp.image_Icc one_pos 0
  have ht : ∃ t ∈ Ico (0 : ℝ) 1, γ t = y := by
    rw [← hr] at hy
    obtain ⟨t,ht,he⟩ := hy
    rcases ht.2.eq_or_lt with h|h
    · subst t
      exact ⟨0,⟨le_rfl,one_pos⟩,(show γ 1 = γ 0 by simpa using hp 0).symm.trans he⟩
    · exact ⟨t,⟨ht.1,h⟩,he⟩
  obtain ⟨t,ht,rfl⟩ := ht
  obtain ⟨L,_,hL⟩ := exists_dual_vector ℝ (deriv γ t) (norm_ne_zero_iff.mpr (hd t))
  have hL₀ : L (deriv γ t) ≠ 0 := by rw [hL]; simpa using hd t
  have hf := L.hasStrictFDerivAt.comp_hasStrictDerivAt t
    (hγ.contDiffAt.hasStrictDerivAt_deriv (by simp))
  let u := hf.localInverse (L ∘ γ) _ t hL₀
  have hu : ∀ᶠ r in 𝓝 t, u (L (γ r)) = r := hf.eventually_left_inverse hL₀
  have hd' : DifferentiableAt ℝ u (L (γ t)) :=
    (hf.to_localInverse hL₀).hasDerivAt.differentiableAt
  refine ⟨γ,u ∘ L,hγ,hd'.comp (γ t) L.differentiableAt,congrArg γ hu.self_of_nhds,?_⟩
  filter_upwards [short_branch hγ.continuous hp hi ht
    (U := {r | u (L (γ r)) = r}) hu] with z hz hz'
  obtain ⟨r,hr',rfl⟩ := hz hz'
  exact congrArg γ hr'

/-- An ambient coordinate which parametrizes a closed subarc is a local
coordinate on the whole knot, including at either endpoint of that subarc. -/
lemma arc_coordinate (hk : IsSmoothKnot K) {c : ℝ → E3} (hc : ContDiff ℝ ∞ c)
    (hck : MapsTo c (Icc 0 1) K) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {x : E3 → ℝ}
    (hx : ContDiffAt ℝ ∞ x (c s)) (hxc : ∀ r ∈ Icc (0 : ℝ) 1, x (c r) = r) :
    ∃ W ∈ 𝓝 (c s), InjOn x (W ∩ K) := by
  obtain ⟨γ,g,hγ,hg,he,hl⟩ := knot_parameter hk (hck hs)
  let f := x ∘ γ
  let l := g ∘ c
  have hf : ContDiffAt ℝ ∞ f (l s) := by
    apply ContDiffAt.comp (l s) _ hγ.contDiffAt
    change ContDiffAt ℝ ∞ x (γ (g (c s)))
    rwa [he]
  have hd := hf.hasStrictDerivAt_deriv (by simp)
  have hdl : DifferentiableAt ℝ l s :=
    hg.comp s ((hc.differentiable (by simp)) s)
  have hd₀ : deriv f (l s) ≠ 0 := by
    have hder := hd.hasDerivAt.comp s hdl.hasDerivAt
    have hI : id =ᶠ[𝓝[Icc (0 : ℝ) 1] s] f ∘ l := by
      have he' := (hc.continuous.continuousAt (x := s)).eventually hl
      filter_upwards [he'.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r hr hr'
      change r = x (γ (g (c r)))
      rw [hr (hck hr'), hxc r hr']
    have hs' : id s = (f ∘ l) s := by
      change s = x (γ (g (c s)))
      rw [he,hxc s hs]
    have hu := uniqueDiffOn_Icc zero_lt_one s hs
    have hv := (hder.hasDerivWithinAt.congr_of_eventuallyEq hI hs').derivWithin hu
    rw [derivWithin_id s _ hu] at hv
    intro h
    rw [h,zero_mul] at hv
    exact one_ne_zero hv
  let u := hd.localInverse f _ (l s) hd₀
  have hi : ∀ᶠ r in 𝓝 (l s), u (f r) = r := hd.eventually_left_inverse hd₀
  have hW : ∀ᶠ z in 𝓝 (c s), z ∈ K → γ (u (x z)) = z := by
    filter_upwards [hl, hg.continuousAt.eventually hi] with z hz hz' hzk
    have he' := congrArg γ hz'
    change γ (u (x (γ (g z)))) = γ (g z) at he'
    rwa [hz hzk] at he'
  refine ⟨{z | z ∈ K → γ (u (x z)) = z}, hW, ?_⟩
  intro z hz w hw h
  exact (hz.1 hz.2).symm.trans ((congrArg (γ ∘ u) h).trans (hw.1 hw.2))

lemma edge_subset : attachingEdges ⊆ square := by
  rintro ⟨s,j⟩ ⟨hs,hj⟩
  refine ⟨hs,?_⟩
  change j ∈ ({0,1} : Set ℝ) at hj
  rcases hj with h|h
  · rw [h]
    exact ⟨le_rfl,zero_le_one⟩
  · change j = 1 at h
    rw [h]
    exact ⟨zero_le_one,le_rfl⟩

lemma edge_mem (hb : IsBand K b) {p : B} (hp : p ∈ attachingEdges) : b p ∈ K :=
  (show b p ∈ b '' square ∩ K from hb.2.2.2.symm ▸ mem_image_of_mem b hp).2

lemma band_mem_iff (hb : IsBand K b) {p : B} (hp : p ∈ square) :
    b p ∈ K ↔ p ∈ attachingEdges := by
  refine ⟨fun h => ?_,edge_mem hb⟩
  have h' : b p ∈ b '' square ∩ K := ⟨mem_image_of_mem _ hp,h⟩
  rw [hb.2.2.2] at h'
  obtain ⟨q,hq,he⟩ := h'
  rwa [← hb.2.1 (edge_subset hq) hp he]

lemma tube_inverse_smooth (hb : IsBand K b) {e : OpenPartialHomeomorph A E3}
    (he : (e : A → E3) = tube b) {p : B} (hp : p ∈ square) (hs : (p,0) ∈ e.source) :
    ContDiffAt ℝ ∞ (e.symm : E3 → A) (b p) := by
  obtain ⟨d,hd⟩ := tube_strict hb hp
  have hep : e (p,0) = b p := by rw [he,tube_zero]
  rw [← hep]
  apply e.contDiffAt_symm (f₀' := d) (e.map_source hs)
  · rw [e.left_inv hs,he]
    exact hd.hasFDerivAt
  · rw [he]
    exact (tube_smooth hb.1).contDiffAt

/-- In a neighborhood of an attaching edge, the original knot can only
continue past the two ends of the interval of first coordinates. -/
lemma tube_near_arc (hb : IsBand K b) (hk : IsSmoothKnot K)
    {e : OpenPartialHomeomorph A E3} (he : (e : A → E3) = tube b)
    (hs : square ×ˢ ({0} : Set ℝ) ⊆ e.source) {p : B} (hp : p ∈ attachingEdges)
    {u : A → ℝ} (hu' : ContDiff ℝ ∞ u)
    (hu₀ : ∀ q ∈ attachingEdges, u (q,0) = q.1) :
    ∀ᶠ z in 𝓝 ((p,0) : A), (u z) ∈ Icc (0 : ℝ) 1 → tube b z ∈ K →
      z = (((u z),p.2),0) := by
  let c := fun s : ℝ => b (s,p.2)
  let x := fun y : E3 => u (e.symm y)
  have hc : ContDiff ℝ ∞ c := hb.1.comp (contDiff_id.prodMk contDiff_const)
  have hck : MapsTo c (Icc 0 1) K := fun _ hr => edge_mem hb ⟨hr,hp.2⟩
  have hs' : (p,0) ∈ e.source := hs (mk_mem_prod (edge_subset hp) (mem_singleton 0))
  have hx : ContDiffAt ℝ ∞ x (c p.1) :=
    hu'.contDiffAt.comp (c p.1) (tube_inverse_smooth hb he (edge_subset hp) hs')
  have hc' (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : e.symm (c r) = ((r,p.2),0) := by
    have hr' : (r,p.2) ∈ attachingEdges := ⟨hr,hp.2⟩
    have hv := e.left_inv (hs (mk_mem_prod (edge_subset hr') (mem_singleton (0 : ℝ))))
    rw [he,tube_zero] at hv
    exact hv
  have hxc (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : x (c r) = r := by
    simp only [x,hc' r hr]
    exact hu₀ (r,p.2) ⟨hr,hp.2⟩
  obtain ⟨W,hW,hxW⟩ := arc_coordinate hk hc hck hp.1 hx hxc
  have ht : ContinuousAt (tube b) (p,0) := (tube_smooth hb.1).continuous.continuousAt
  have ht' : W ∈ 𝓝 (tube b (p,0)) := by rw [tube_zero]; exact hW
  have hu : ContinuousAt (fun z : A => c (u z)) (p,0) :=
    (hc.continuous.comp hu'.continuous).continuousAt
  have hW' : W ∈ 𝓝 (c (u (p,0))) := by rw [hu₀ _ hp]; exact hW
  filter_upwards [e.open_source.mem_nhds hs',ht ht',hu hW'] with z hz hz' hw hr hy
  have hem : e.symm (tube b z) = z := by rw [← he,e.left_inv hz]
  have hxy : x (tube b z) = x (c (u z)) := by
    rw [hxc _ hr]
    simp only [x,hem]
  have hEq := hxW ⟨hz',hy⟩ ⟨hw,hck hr⟩ hxy
  exact hem.symm.trans ((congrArg e.symm hEq).trans (hc' _ hr))

/-- A closed rectangular neighborhood with the four corners of the band on
the two end faces. Both attaching arcs have positive clearance in the two
directions transverse to their first coordinate. -/
def box (δ : ℝ) : Set A :=
  (Icc 0 1 ×ˢ Icc (-δ) (1+δ)) ×ˢ Icc (-δ) δ

lemma square_subset_box {δ : ℝ} (hδ : 0 < δ) : square ×ˢ ({0} : Set ℝ) ⊆ box δ := by
  rintro ⟨⟨s,j⟩,t⟩ ⟨⟨hs,hj⟩,ht⟩
  change t = 0 at ht
  subst t
  change j ∈ Icc (0 : ℝ) 1 at hj
  refine ⟨⟨hs,?_,?_⟩,?_,?_⟩ <;> dsimp <;> linarith [hj.1,hj.2]

lemma nearby {δ j : ℝ} (hδ : 0 < δ) (hj : j ∈ Icc (-δ) (1+δ)) :
    ∃ q ∈ Icc (0 : ℝ) 1, |j-q| ≤ δ := by
  rcases le_total j 0 with h|h
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,abs_le.mpr ⟨by linarith [hj.1],by linarith⟩⟩
  rcases le_total j 1 with h'|h'
  · exact ⟨j,⟨h,h'⟩,by simpa using hδ.le⟩
  · exact ⟨1,⟨zero_le_one,le_rfl⟩,abs_le.mpr ⟨by linarith,by linarith [hj.2]⟩⟩

lemma free_subset : freeEdges ⊆ square := by
  rintro ⟨s,j⟩ ⟨hs,hj⟩
  exact ⟨(edge_subset (show (j,s) ∈ attachingEdges from ⟨hj,hs⟩)).2,hj⟩

lemma clearance (hk : IsSmoothKnot K) (hb : IsBand K b)
    {u : A → ℝ} (hu : ContDiff ℝ ∞ u) (hu₀ : ∀ q ∈ attachingEdges, u (q,0) = q.1) :
    ∃ (δ : ℝ) (e : OpenPartialHomeomorph A E3), 0 < δ ∧ (e : A → E3) = tube b ∧
      ∀ z ∈ Metric.cthickening δ (square ×ˢ ({0} : Set ℝ)), z ∈ e.source ∧
      (u z ∈ Icc (0 : ℝ) 1 → tube b z ∈ K → z ∈ attachingEdges ×ˢ ({0} : Set ℝ)) := by
  obtain ⟨e,he,hs⟩ := tube_chart hb
  let D : Set A := {z | u z ∈ Icc (0 : ℝ) 1 → tube b z ∈ K →
    z ∈ attachingEdges ×ˢ ({0} : Set ℝ)}
  have hD : square ×ˢ ({0} : Set ℝ) ⊆ interior D := by
    rintro ⟨p,t⟩ ⟨hp,ht⟩
    change t = 0 at ht
    subst t
    apply mem_interior_iff_mem_nhds.mpr
    by_cases ha : p ∈ attachingEdges
    · filter_upwards [tube_near_arc hb hk he hs ha hu hu₀] with z hz
      intro hr hK
      rw [hz hr hK]
      exact ⟨⟨hr,ha.2⟩,rfl⟩
    · have hn : tube b (p,0) ∈ Kᶜ := by
        rw [tube_zero]
        exact fun h => ha ((band_mem_iff hb hp).mp h)
      have hn' := ((knot_compact hk).isClosed.isOpen_compl.preimage
        (tube_smooth hb.1).continuous).mem_nhds (x := (p,0)) hn
      filter_upwards [hn'] with z hz
      exact fun _ h => False.elim (hz h)
  have hcomp : IsCompact (square ×ˢ ({0} : Set ℝ)) := compact_square.prod isCompact_singleton
  obtain ⟨δ,hδ,hδ'⟩ := hcomp.exists_cthickening_subset_open
    (e.open_source.inter isOpen_interior) (subset_inter hs hD)
  exact ⟨δ,e,hδ,he,fun _ h => ⟨(hδ' h).1,show _ ∈ D from interior_subset (hδ' h).2⟩⟩

/-- A smooth nonnegative widening, vanishing exactly at the two attaching heights. -/
def bulge (j : ℝ) : ℝ := (j*(j-1))^2 / (1 + (j*(j-1))^2)

lemma bulge_nn (j : ℝ) : 0 ≤ bulge j := by unfold bulge; positivity

lemma bulge_lt (j : ℝ) : bulge j < 1 := by
  unfold bulge
  exact (div_lt_one (by positivity)).mpr (by linarith)

lemma bulge_zero (j : ℝ) : bulge j = 0 ↔ j ∈ ({0,1} : Set ℝ) := by
  have h : 1 + (j*(j-1))^2 ≠ 0 := by positivity
  simp [bulge,div_eq_zero_iff,h,sub_eq_zero]

lemma bulge_smooth : ContDiff ℝ ∞ bulge := by
  unfold bulge
  fun_prop (disch := intros; positivity)

def compress (a : ℝ) (z : A) : ℝ :=
  (z.1.1 + a * bulge z.1.2) / (1 + 2*a*bulge z.1.2)

lemma compress_smooth {a : ℝ} (ha : 0 ≤ a) : ContDiff ℝ ∞ (compress a) := by
  have hc : ContDiff ℝ ∞ (fun z : A => bulge z.1.2) :=
    bulge_smooth.comp (contDiff_snd.comp contDiff_fst)
  unfold compress
  fun_prop (disch := intro z; have := bulge_nn z.1.2; positivity)

lemma compress_edge (a : ℝ) (p : B) (hp : p ∈ attachingEdges) :
    compress a (p,0) = p.1 := by
  simp [compress, (bulge_zero p.2).mpr hp.2]

def widen {a : ℝ} (ha : 0 < a) : A ≃ₜ A where
  toFun z := (((1 + 2*a*bulge z.1.2)*z.1.1 - a*bulge z.1.2, z.1.2),z.2)
  invFun z := ((compress a z, z.1.2),z.2)
  left_inv := by
    intro z
    have := bulge_nn z.1.2
    have h : 1 + 2*a*bulge z.1.2 ≠ 0 := by positivity
    simp [compress,h]
  right_inv := by
    intro z
    have := bulge_nn z.1.2
    have h : 1 + 2*a*bulge z.1.2 ≠ 0 := by positivity
    simp only [compress]
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    dsimp
    field_simp
    ring
  continuous_toFun := by
    have hc : Continuous (fun z : A => bulge z.1.2) :=
      bulge_smooth.continuous.comp (continuous_snd.comp continuous_fst)
    fun_prop
  continuous_invFun := by
    have hc := (compress_smooth ha.le).continuous
    fun_prop

lemma widen_bound {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) {z : A} (hz : z ∈ box a) :
    widen ha z ∈ Metric.cthickening a (square ×ˢ ({0} : Set ℝ)) ∧
    compress 1 (widen ha z) ∈ Icc (0 : ℝ) 1 := by
  let v := bulge z.1.2
  have hv : 0 ≤ v := bulge_nn _
  have hav : a*v ≤ a := mul_le_of_le_one_right ha.le (bulge_lt _).le
  have hav' : a*v ≤ v := mul_le_of_le_one_left hv ha₁
  have hs : (widen ha z).1.1 ∈ Icc (- (a*v)) (1+a*v) := by
    change (1 + 2*a*v)*z.1.1 - a*v ∈ _
    have hnon : 0 ≤ 1 + 2*a*v := by positivity
    constructor
    · linarith [mul_nonneg hnon hz.1.1.1]
    · linarith [mul_le_of_le_one_right hnon hz.1.1.2]
  constructor
  · have hs' : (widen ha z).1.1 ∈ Icc (-a) (1+a) :=
      ⟨le_trans (neg_le_neg hav) hs.1, le_trans hs.2 (by gcongr)⟩
    obtain ⟨q,hq,hq'⟩ := nearby ha hs'
    obtain ⟨j,hj,hj'⟩ := nearby ha hz.1.2
    apply Metric.mem_cthickening_of_dist_le _ ((q,j),0) a
      (square ×ˢ ({0} : Set ℝ)) ⟨⟨hq,hj⟩,rfl⟩
    simp only [Prod.dist_eq, Real.dist_eq, sub_zero]
    exact max_le (max_le hq' hj') (abs_le.mpr hz.2)
  · change ((widen ha z).1.1 + 1*v)/(1 + 2*1*v) ∈ _
    constructor
    · exact div_nonneg (by linarith [hs.1]) (by positivity)
    · exact (div_le_one (by positivity)).mpr (by linarith [hs.2])

def corners : Set B := ({0,1} : Set ℝ) ×ˢ ({0,1} : Set ℝ)

lemma inward {a : ℝ} (ha : 0 < a) {p : B} (hp : p ∈ square) :
    (widen ha).symm (p,0) ∈ box a ∧
    (p ∉ corners → (widen ha).symm (p,0) ∈ interior (box a)) := by
  have hn := bulge_nn p.2
  have hd : 0 < 1 + 2*a*bulge p.2 := by positivity
  have h₀ := hp.1.1
  have h₁ := hp.1.2
  have hy : p.2 ∈ Ioo (-a) (1+a) := ⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩
  have ht : (0 : ℝ) ∈ Ioo (-a) a := ⟨neg_lt_zero.mpr ha,ha⟩
  have hv := mul_nonneg ha.le hn
  have hx : compress a (p,0) ∈ Icc (0 : ℝ) 1 := by
    exact ⟨div_nonneg (add_nonneg h₀ hv) hd.le,
      (div_le_one hd).mpr (by dsimp; linarith)⟩
  refine ⟨⟨⟨hx,Ioo_subset_Icc_self hy⟩,Ioo_subset_Icc_self ht⟩,fun h => ?_⟩
  simp only [box,interior_prod_eq,interior_Icc]
  refine ⟨⟨?_,hy⟩,ht⟩
  change (p.1+a*bulge p.2)/(1+2*a*bulge p.2) ∈ Ioo (0 : ℝ) 1
  by_cases hj : bulge p.2 = 0
  · have he : p.1 ∉ ({0,1} : Set ℝ) := fun hs => h ⟨hs,(bulge_zero _).mp hj⟩
    rw [hj,mul_zero,mul_zero,add_zero,add_zero,div_one]
    exact ⟨h₀.lt_of_ne (fun h' => he (Or.inl h'.symm)),h₁.lt_of_ne (fun h' => he (Or.inr h'))⟩
  · have hpos := mul_pos ha (hn.lt_of_ne (Ne.symm hj))
    exact ⟨div_pos (by linarith) hd,(div_lt_one hd).mpr (by linarith)⟩

lemma chart_interior {e : OpenPartialHomeomorph A E3} {S : Set A} (hs : S ⊆ e.source)
    {z : A} (hz : z ∈ S) : e z ∈ interior (e '' S) ↔ z ∈ interior S := by
  have h := hs hz
  constructor
  · intro hi
    have hm := mem_interior_iff_mem_nhds.mp hi
    rw [← e.map_nhds_eq h, Filter.mem_map] at hm
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [e.open_source.mem_nhds h, hm] with w hw hw'
    obtain ⟨v,hv,he⟩ := hw'
    exact (e.injOn (hs hv) hw he) ▸ hv
  · intro hi
    exact interior_maximal (image_mono interior_subset)
      (e.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans hs))
      (mem_image_of_mem _ hi)

lemma corner_frontier {a : ℝ} (ha : 0 < a) {e : OpenPartialHomeomorph A E3}
    (hs : box a ⊆ e.source)
    (he : ∀ p ∈ square, e ((widen ha).symm (p,0)) = b p) {p : B} (hp : p ∈ square) :
    b p ∈ frontier (e '' box a) ↔ p ∈ corners := by
  have hc : IsCompact (box a) := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have hclosed := (hc.image_of_continuousOn (e.continuousOn.mono hs)).isClosed
  have hv := (inward ha hp).1
  rw [hclosed.frontier_eq, ← he p hp, Set.mem_sdiff, chart_interior hs hv]
  constructor
  · intro h
    by_contra hn
    exact h.2 ((inward ha hp).2 hn)
  · intro h
    refine ⟨mem_image_of_mem _ hv,?_⟩
    simp only [box,interior_prod_eq,interior_Icc]
    intro hi
    have hx : compress a (p,0) ∈ Ioo (0 : ℝ) 1 := hi.1.1
    have he' : p ∈ attachingEdges := ⟨hp.1,h.2⟩
    rw [compress_edge a p he'] at hx
    rcases h.1 with h₀|h₁
    · exact hx.1.ne h₀.symm
    · exact hx.2.ne h₁

lemma trace_frontier {a : ℝ} (ha : 0 < a) {e : OpenPartialHomeomorph A E3}
    (hs : box a ⊆ e.source)
    (he : ∀ p ∈ square, e ((widen ha).symm (p,0)) = b p)
    {S : Set B} (hS : S ⊆ square) (hC : corners ⊆ S)
    {L : Set E3} (hL : e '' box a ∩ L = b '' S) :
    frontier (e '' box a) ∩ L = b '' corners := by
  have hc : IsCompact (box a) := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have hclosed := (hc.image_of_continuousOn (e.continuousOn.mono hs)).isClosed
  apply Subset.antisymm
  · rintro y ⟨hy,hyL⟩
    have hy' : y ∈ e '' box a ∩ L := ⟨hclosed.frontier_subset hy,hyL⟩
    rw [hL] at hy'
    obtain ⟨p,hp,rfl⟩ := hy'
    exact ⟨p,(corner_frontier ha hs he (hS hp)).mp hy,rfl⟩
  · rintro _ ⟨p,hp,rfl⟩
    have h : b p ∈ e '' box a ∩ L := by rw [hL]; exact mem_image_of_mem _ (hC hp)
    exact ⟨(corner_frontier ha hs he (hS (hC hp))).mpr hp,h.2⟩

lemma corners_edges : corners ⊆ attachingEdges ∩ freeEdges := by
  have h : ({0,1} : Set ℝ) ⊆ Icc 0 1 := by
    intro x hx
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl|rfl <;> simp
  exact fun _ hp => ⟨⟨h hp.1,hp.2⟩,⟨hp.1,h hp.2⟩⟩

/-- The isolated tangle box for the exact statement's band. Precomposing the
normal chart by a smooth widening puts both tangles strictly inside except
at the four corners, with the outside of the box unchanged. -/
theorem tangle_box (hk : IsSmoothKnot K) (hb : IsBand K b) :
    ∃ (a : ℝ) (ha : 0 < a) (e : OpenPartialHomeomorph A E3),
      (e : A → E3) = tube b ∘ widen ha ∧ box a ⊆ e.source ∧
      (∀ p ∈ square, e ((widen ha).symm (p,0)) = b p) ∧
      e '' box a ∩ K = b '' attachingEdges ∧
      e '' box a ∩ bandMove K b = b '' freeEdges ∧
      frontier (e '' box a) ∩ K = b '' corners ∧
      frontier (e '' box a) ∩ bandMove K b = b '' corners ∧
      K \ e '' box a = bandMove K b \ e '' box a := by
  obtain ⟨δ,e,hδ,he,hδ'⟩ := clearance hk hb (compress_smooth zero_le_one) (compress_edge 1)
  let a := min δ 1
  have ha : 0 < a := lt_min hδ one_pos
  let f := (widen ha).transOpenPartialHomeomorph e
  have hf : (f : A → E3) = tube b ∘ widen ha := by
    rw [← he]
    rfl
  have hsub (z : A) (hz : z ∈ box a) := hδ' (widen ha z)
    (Metric.cthickening_mono (min_le_left δ 1) _ (widen_bound ha (min_le_right _ _) hz).1)
  have hfs : box a ⊆ f.source := fun z hz => (hsub z hz).1
  have hfb (p : B) (_ : p ∈ square) : f ((widen ha).symm (p,0)) = b p := by
    rw [hf, Function.comp_apply,Homeomorph.apply_symm_apply,tube_zero]
  have hbi : b '' square ⊆ f '' box a := by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨_,(inward ha hp).1,hfb _ hp⟩
  have hK : f '' box a ∩ K = b '' attachingEdges := by
    apply Subset.antisymm
    · rintro _ ⟨⟨z,hz,rfl⟩,hzk⟩
      rw [hf,Function.comp_apply] at hzk ⊢
      have hz' := (hsub z hz).2 (widen_bound ha (min_le_right _ _) hz).2 hzk
      refine ⟨(widen ha z).1,hz'.1,?_⟩
      have ht : (widen ha z).2 = 0 := hz'.2
      simp [tube,ht]
    · rintro _ ⟨p,hp,rfl⟩
      exact ⟨hbi (mem_image_of_mem b (edge_subset hp)),edge_mem hb hp⟩
  have hA := (image_mono (f := b) edge_subset).trans hbi
  have hF := (image_mono (f := b) free_subset).trans hbi
  have hM : f '' box a ∩ bandMove K b = b '' freeEdges := by
    apply Subset.antisymm
    · rintro y ⟨hy,h|h⟩
      · exact False.elim (h.2 (hK ▸ (show y ∈ f '' box a ∩ K from ⟨hy,h.1⟩)))
      · exact h
    · exact fun _ h => ⟨hF h,Or.inr h⟩
  refine ⟨a,ha,f,hf,hfs,hfb,hK,hM,
    trace_frontier ha hfs hfb edge_subset (fun _ h => (corners_edges h).1) hK,
    trace_frontier ha hfs hfb free_subset (fun _ h => (corners_edges h).2) hM,?_⟩
  apply Subset.antisymm
  · exact fun _ h => ⟨Or.inl ⟨h.1,fun h' => h.2 (hA h')⟩,h.2⟩
  · rintro _ ⟨h|h,hn⟩
    · exact ⟨h.1,hn⟩
    · exact False.elim (hn (hF h))

end
end BandCharts
