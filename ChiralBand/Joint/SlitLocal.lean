-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.BoxChart

@[expose] public section

/-!
# A punctured transverse disk cannot carry a section

A local square chart supplies a circle parametrized twice by the source
angle. A section would lift those values to an even function of the
angle, whereas its quotient by that angle must be a constant sign.
-/
noncomputable section
namespace Chiral.SmoothData.MarkedBox
open SphereBand LensTower LensBranch.Local Topology Set Filter

theorem noEvenRoot (r : ℂ) (hr : r ≠ 0) (f : Circle → ℂ) (hf : Continuous f)
    (hsq : ∀ z, (f z)^2 = (r * (z : ℂ))^2) (he : f (-1) = f 1) : False := by
  let g : Circle → ℂ := fun z => f z / ↑z
  have hg : Continuous g := hf.div (show Continuous (fun z : Circle => (z : ℂ)) by fun_prop) Circle.coe_ne_zero
  have sq (z : Circle) : (g z)^2 = r^2 := by
    unfold g
    rw [div_pow,hsq,mul_pow,mul_div_cancel_right₀ _ (pow_ne_zero _ (Circle.coe_ne_zero z))]
  have fin : (range g).Finite := by
    apply (show ({r,-r} : Set ℂ).Finite by simp).subset
    rintro _ ⟨z,rfl⟩
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (sq z)
  have hne : g (-1) ≠ g 1 := by
    intro h
    simp [g,he] at h
    have hz : f 1 = 0 := by linear_combination (-1/2 : ℂ) * h
    have hh := hsq 1
    simp [hz] at hh
    exact pow_ne_zero 2 hr hh.symm
  exact (isPreconnected_range hg).infinite_of_nontrivial
    ⟨_,mem_range_self (-1),_,mem_range_self 1,hne⟩ fin

variable {R : SmoothData} {K : Set Space}

theorem localObstruction (p : C(L9,Space)) (hp : IsDouble K p)
    {U : Set Space} {x : Space} (hu : U ∈ 𝓝 x) (hx : x ∈ K)
    (s : C(↥(U ∩ Kᶜ),L9)) (hs : ∀ v, p (s v) = v.val) : False := by
  obtain ⟨a,b,ha,hb,_,hmodel,hbranch⟩ := hp.2.2.2.2.2 x hx
  let d (z : ℂ) := ((a x).1,z^2)
  have hd : Continuous d := by unfold d; fun_prop
  have h0 : d 0 = a x := Prod.ext rfl ((zero_pow (by decide : (2:ℕ) ≠ 0)).trans
    ((hbranch x ha).mp hx).symm)
  have hnear : d ⁻¹' (a.target ∩ a.symm ⁻¹' U) ∈ 𝓝 (0 : ℂ) := by
    apply hd.continuousAt.preimage_mem_nhds
    rw [h0]
    apply inter_mem (a.open_target.mem_nhds (a.map_source ha))
    apply (a.continuousAt_symm (a.map_source ha)).preimage_mem_nhds
    rwa [a.left_inv ha]
  obtain ⟨ε,hε,hsmall⟩ := Metric.mem_nhds_iff.mp hnear
  let r : ℂ := ↑(ε/2)
  have hr : r ≠ 0 := by unfold r; exact_mod_cast (by positivity : (ε/2 : ℝ) ≠ 0)
  let v (z : Circle) := d (r * (z : ℂ))
  have hv : Continuous v := by unfold v; fun_prop
  have close (z : Circle) : v z ∈ a.target ∩ a.symm ⁻¹' U := by
    apply hsmall
    rw [Metric.mem_ball,dist_zero_right,norm_mul,Circle.norm_coe,mul_one]
    unfold r
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have reg (z : Circle) : a.symm (v z) ∈ U ∩ Kᶜ := by
    refine ⟨(close z).2,?_⟩
    intro h
    have hh := (hbranch _ (a.map_target (close z).1)).mp h
    rw [a.right_inv (close z).1] at hh
    exact pow_ne_zero 2 (mul_ne_zero hr (Circle.coe_ne_zero z)) hh
  let t : Circle → ↥(U ∩ Kᶜ) := fun z => ⟨a.symm (v z),reg z⟩
  have ht : Continuous t :=
    (a.symm.continuousOn.comp_continuous hv (fun z => (close z).1)).subtype_mk _
  have hmem (z : Circle) : s (t z) ∈ b.source := by
    rw [hb,mem_preimage,hs]
    exact a.map_target (close z).1
  let f : Circle → ℂ := fun z => (b (s (t z))).2
  have hf : Continuous f :=
    (b.continuousOn.comp_continuous (s.continuous.comp ht) hmem).snd
  apply noEvenRoot r hr f hf
  · intro z
    have hm := hmodel _ (hmem z)
    rw [hs] at hm
    change squareTransverse _ = a (a.symm (v z)) at hm
    rw [a.right_inv (close z).1] at hm
    exact congrArg Prod.snd hm
  · have h : t (-1) = t 1 := by
      apply Subtype.ext
      change a.symm (v (-1)) = a.symm (v 1)
      simp [v,d]
    unfold f
    rw [h]

theorem noSection (B : MarkedBox R K) (p : C(L9,Space)) (hp : IsDouble K p)
    {N : Set Pillow.Ball} (ho : IsOpen N) {w : Pillow.Ball} (hw : w ∈ N)
    (hb : w ∈ Pillow.branch) (hi : w ∉ Pillow.wall)
    (s : C(↥(N ∩ Pillow.branchᶜ),↥(p ⁻¹' R.ball))) (hs : ∀ v, B.q p (s v) = v.val) : False := by
  have hu : IsOpen (B.e.symm ⁻¹' N) := ho.preimage B.e.symm.continuous
  obtain ⟨V,hV,he⟩ := (isOpen_induced_iff (f := (Subtype.val : ↥R.ball → Space))).mp hu
  let U : Set Space := V ∩ R.exteriorᶜ
  have hh : U ∈ 𝓝 (B.e w).val := by
    apply (hV.inter R.closedExterior.isOpen_compl).mem_nhds
    refine ⟨?_,(not_congr (B.wall w)).mpr hi⟩
    change B.e w ∈ (Subtype.val : ↥R.ball → Space) ⁻¹' V
    rwa [he,mem_preimage,B.e.symm_apply_apply]
  have mb (x : ↥(U ∩ Kᶜ)) : x.val ∈ R.ball :=
    (show x.val ∈ R.ball ∪ R.exterior by rw [R.covers]; trivial).resolve_right x.property.1.2
  let u (x : ↥(U ∩ Kᶜ)) : ↥R.ball := ⟨x.val,mb x⟩
  have hmem (x : ↥(U ∩ Kᶜ)) : B.e.symm (u x) ∈ N ∩ Pillow.branchᶜ := by
    constructor
    · change u x ∈ B.e.symm ⁻¹' N
      rw [← he]
      exact x.property.1.1
    · intro h
      have hx := (B.branches _).mpr h
      rw [B.e.apply_symm_apply] at hx
      exact x.property.2 hx
  let t : ↥(U ∩ Kᶜ) → ↥(N ∩ Pillow.branchᶜ) :=
    fun x => ⟨B.e.symm (u x),hmem x⟩
  have ht : Continuous t :=
    (B.e.symm.continuous.comp (continuous_subtypeVal.subtype_mk mb)).subtype_mk _
  let ss : C(↥(U ∩ Kᶜ),L9) :=
    ⟨fun x => (s (t x)).val,continuous_subtypeVal.comp (s.continuous.comp ht)⟩
  apply localObstruction p hp hh ((B.branches w).mpr hb) ss
  intro x
  have h := (B.eq_iff p _ _).mp (hs (t x))
  change p (ss x) = (B.e (B.e.symm (u x))).val at h
  rw [B.e.apply_symm_apply] at h
  exact h

end Chiral.SmoothData.MarkedBox
