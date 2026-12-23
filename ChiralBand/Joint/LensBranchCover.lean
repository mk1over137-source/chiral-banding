module

public import ChiralBand.Joint.LensBranchSphere

@[expose] public section

-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045

noncomputable section
open LensTower Metric Topology Set
open scoped ComplexConjugate
namespace LensBranch

theorem branch_degree (w : Base) (hw : w ∈ branch) : Nat.card (branchMap ⁻¹' {w}) = 1 := by
  obtain ⟨z,rfl⟩ := branchMap_surjective w
  obtain ⟨x,rfl⟩ := covering9.toIsQuotientMap.surjective z
  rw [branchMap_q9] at hw ⊢
  rw [branch_fiber, (branch_iff x).mp hw,Nat.card_coe_set_eq]
  simp

theorem regular_degree (w : Base) (hw : w ∉ branch) : Nat.card (branchMap ⁻¹' {w}) = 2 := by
  obtain ⟨z,rfl⟩ := branchMap_surjective w
  obtain ⟨x,rfl⟩ := covering9.toIsQuotientMap.surjective z
  rw [branchMap_q9] at hw ⊢
  rw [branch_fiber,Nat.card_coe_set_eq]
  exact ncard_pair (fun h => hw ((branch_iff x).mpr h))

lemma continuous_exchange : Continuous exchange := by
  apply Continuous.subtype_mk
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun x : S3 => conj (x.val 1))
    fun_prop
  · change Continuous (fun x : S3 => conj (x.val 0))
    fun_prop

theorem open_branch : IsOpenMap branchMap := by
  intro U hU
  apply branch_quotient.isCoinducing.isOpen_preimage.mp
  apply covering9.toIsQuotientMap.isCoinducing.isOpen_preimage.mp
  have he : q9 ⁻¹' (branchMap ⁻¹' (branchMap '' U)) =
      q9 ⁻¹' U ∪ exchange ⁻¹' (q9 ⁻¹' U) := by
    ext x
    change (∃ y ∈ U,branchMap y = onSphere x) ↔ q9 x ∈ U ∨ q9 (exchange x) ∈ U
    constructor
    · rintro ⟨y,hy,h⟩
      have hm : y ∈ branchMap ⁻¹' {onSphere x} := h
      rw [branch_fiber] at hm
      simp only [mem_insert_iff,mem_singleton_iff] at hm
      rcases hm with rfl|rfl
      · exact Or.inl hy
      · exact Or.inr hy
    · rintro (h|h)
      · exact ⟨_,h,rfl⟩
      · exact ⟨_,h,onSphere_exchange x⟩
  rw [he]
  have ho := hU.preimage covering9.toIsQuotientMap.continuous
  exact ho.union (ho.preimage continuous_exchange)

theorem regular_local : IsLocalHomeomorphOn branchMap (branchMap ⁻¹' branchᶜ) := by
  intro z hz
  obtain ⟨x,rfl⟩ := covering9.toIsQuotientMap.surjective z
  have hn : q9 x ≠ q9 (exchange x) := fun h => hz ((branch_iff x).mpr h)
  obtain ⟨U,V,hU,hV,hx,he,hdis⟩ := t2_separation hn
  let D := q9 ⁻¹' U ∩ exchange ⁻¹' (q9 ⁻¹' V)
  have hc := covering9.toIsQuotientMap.continuous
  have ho : IsOpen D := (hU.preimage hc).inter ((hV.preimage hc).preimage continuous_exchange)
  have hW : IsOpen (q9 '' D) := covering9.isCoveringMap.isOpenMap _ ho
  have hi : InjOn branchMap (q9 '' D) := by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ hab
    have h : q9 a ∈ branchMap ⁻¹' {onSphere b} := hab
    rw [branch_fiber] at h
    simp only [mem_insert_iff,mem_singleton_iff] at h
    rcases h with h|h
    · exact h
    · have h' : q9 a ∈ V := h.symm ▸ (show q9 (exchange b) ∈ V from hb.2)
      exact False.elim (disjoint_left.mp hdis ha.1 h')
  exact ⟨OpenPartialHomeomorph.ofContinuousOpen (hi.toPartialEquiv branchMap (q9 '' D))
    continuous_branchMap.continuousOn open_branch hW,⟨x,⟨hx,he⟩,rfl⟩,rfl⟩

theorem regular_cover : IsCoveringMapOn branchMap branchᶜ := by
  apply continuous_branchMap.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn _ regular_local
  intro w _
  obtain ⟨z,rfl⟩ := branchMap_surjective w
  obtain ⟨x,rfl⟩ := covering9.toIsQuotientMap.surjective z
  rw [branchMap_q9,branch_fiber]
  exact (finite_singleton _).insert _

/-- The double cover of the ordinary three-sphere branched over the parametrized
(2,9) torus knot, in coordinates adapted to the Heegaard torus. -/
def projection : L9 → S3 := sphereHomeo ∘ branchMap

lemma continuous_projection : Continuous projection :=
  sphereHomeo.continuous.comp continuous_branchMap

lemma projection_surjective : Function.Surjective projection :=
  sphereHomeo.surjective.comp branchMap_surjective

lemma open_projection : IsOpenMap projection :=
  sphereHomeo.isOpenMap.comp open_branch

theorem projection_cover : IsCoveringMapOn projection (range standard)ᶜ := by
  rw [← sphere_branch,Homeomorph.image_eq_preimage_symm,← preimage_compl]
  exact regular_cover.homeomorph_comp sphereHomeo

lemma projection_fiber (x : S3) :
    projection ⁻¹' {x} = branchMap ⁻¹' {sphereHomeo.symm x} := by
  ext y
  exact sphereHomeo.eq_symm_apply.symm

lemma projection_branch_iff (x : S3) : x ∈ range standard ↔ sphereHomeo.symm x ∈ branch := by
  rw [← sphere_branch,Homeomorph.image_eq_preimage_symm]
  exact Iff.rfl

theorem projection_branch_degree (x : S3) (hx : x ∈ range standard) :
    Nat.card (projection ⁻¹' {x}) = 1 := by
  rw [projection_fiber]
  exact branch_degree _ ((projection_branch_iff x).mp hx)

theorem projection_regular_degree (x : S3) (hx : x ∉ range standard) :
    Nat.card (projection ⁻¹' {x}) = 2 := by
  rw [projection_fiber]
  exact regular_degree _ (fun h => hx ((projection_branch_iff x).mpr h))

section Transport

variable {E : Type*} [TopologicalSpace E] (e : E ≃ₜ S3) {A : Set E}

def transport : L9 → E := e.symm ∘ projection

lemma continuous_transport : Continuous (transport e) :=
  e.symm.continuous.comp continuous_projection

lemma open_transport : IsOpenMap (transport e) :=
  e.symm.isOpenMap.comp open_projection

lemma transport_surjective : Function.Surjective (transport e) :=
  e.symm.surjective.comp projection_surjective

lemma quotient_transport : IsQuotientMap (transport e) :=
  (open_transport e).isQuotientMap (continuous_transport e) (transport_surjective e)

lemma transport_fiber (x : E) :
    transport e ⁻¹' {x} = projection ⁻¹' {e x} := by
  ext y
  exact e.symm_apply_eq

theorem transport_cover (h : e '' A = range standard) :
    IsCoveringMapOn (transport e) Aᶜ := by
  have hc := projection_cover.homeomorph_comp e.symm
  rw [← h,Homeomorph.symm_symm,preimage_compl,preimage_image_eq _ e.injective] at hc
  exact hc

theorem transport_branch_degree (h : e '' A = range standard) (x : E) (hx : x ∈ A) :
    Nat.card (transport e ⁻¹' {x}) = 1 := by
  rw [transport_fiber]
  exact projection_branch_degree (e x) (by rw [← h]; exact mem_image_of_mem _ hx)

theorem transport_regular_degree (h : e '' A = range standard) (x : E) (hx : x ∉ A) :
    Nat.card (transport e ⁻¹' {x}) = 2 := by
  rw [transport_fiber]
  apply projection_regular_degree
  rw [← h]
  rintro ⟨y,hy,he⟩
  exact hx (e.injective he ▸ hy)

end Transport

end LensBranch
