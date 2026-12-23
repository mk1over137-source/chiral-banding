-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import Mathlib
public import ChiralBand.Law.CutLaw

@[expose] public section

/-! Orientations of a product with the plane.

`turn_rev` : a reflection reverses the orientation, in any coordinates.
`bar_rev`, `slide_same`, `spin_same` : conjugation of the plane reverses the
orientation of a product `X × ℂ`, translation and rotation preserve it.
`hop_same` : so does `v ↦ ε + c * u / v` where `v ≠ 0`. -/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Chiral.Carrier

open CategoryTheory Module TopologicalSpace Topology TauCeti ComplexConjugate

section Way

/-- The direction of a complex number. -/
def way (v : ℂ) : Circle := Circle.exp (Complex.arg v)

theorem way_mul (v : ℂ) : (‖v‖ : ℂ) * way v = v := by
  rw [way, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]

theorem way_coe {v : ℂ} (h : v ≠ 0) : (way v : ℂ) = v / ‖v‖ := by
  rw [eq_div_iff (by simpa using h), mul_comm, way_mul]

theorem coe_ind : IsInducing ((↑) : Circle → ℂ) := ⟨rfl⟩

theorem way_cont : ContinuousOn way {v | v ≠ 0} := by
  refine coe_ind.continuousOn_iff.2 ?_
  refine ContinuousOn.congr (f := fun v : ℂ ↦ v / ‖v‖) ?_ fun v h ↦ way_coe h
  exact continuousOn_id.div (by fun_prop) fun v h ↦ by simpa using h

theorem way_eq {v : ℂ} {r : ℝ} {z : Circle} (hr : 0 < r) (h : v = r * z) : way v = z := by
  have hv : v ≠ 0 := by
    rw [h]
    simp [hr.ne']
  apply Circle.coe_injective
  rw [way_coe hv, h]
  simp [abs_of_pos hr, hr.ne']

theorem way_circle (z : Circle) : way z = z := way_eq one_pos (by simp)

theorem way_mul_way {v w : ℂ} (hv : v ≠ 0) (hw : w ≠ 0) : way (v * w) = way v * way w := by
  refine way_eq (r := ‖v‖ * ‖w‖) (by positivity) ?_
  conv_lhs => rw [← way_mul v, ← way_mul w]
  push_cast
  ring

theorem way_real {r : ℝ} (hr : 0 < r) : way r = 1 := way_eq hr (by simp)

end Way

section Flip

variable {Y P F E : Type} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace P] [T2Space P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E Y] {n : ℕ}

/-- A map that is a reflection in some product coordinates reverses every orientation. -/
theorem turn_rev (e : Y ≃ₜ P × ℝ) (hF : finrank ℝ F + 1 = n) (u : HomologicalOrientation Y E n)
    {r : Y → Y} (hr : ∀ y, e (r y) = flop P (e y)) (h : IsOpenEmbedding r) :
    u.comap h = -u := by
  subst hF
  let _ : ChartedSpace E (P × ℝ) := charts e.symm.isLocalHomeomorph
  let v := u.comap e.symm.isOpenEmbedding
  have back : v.comap e.isOpenEmbedding = u :=
    (u.comap_comap_of_comp_eq e.symm.isOpenEmbedding e.isOpenEmbedding IsOpenEmbedding.id
      (funext e.symm_apply_apply)).trans u.comap_id
  have key := flop_rev (F := F) rfl v
  have eq : u.comap h = (v.comap (flop P).isOpenEmbedding).comap e.isOpenEmbedding := by
    have k := (flop P).isOpenEmbedding.comp e.isOpenEmbedding
    rw [v.comap_comap_of_comp_eq _ _ k rfl]
    exact (u.comap_comap_of_comp_eq e.symm.isOpenEmbedding k h
      (funext fun y ↦ (congrArg e.symm (hr y)).symm.trans (e.symm_apply_apply _))).symm
  rw [eq, key, HomologicalOrientation.comap_neg, back]

end Flip

section Local

variable {X W E : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace W] [T2Space W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E X]
  [ChartedSpace E W] {n : ℕ}

/-- Orientations that agree on an open piece agree at its points. -/
theorem at_piece {u v : HomologicalOrientation X E n} {e : W → X} (h : IsOpenEmbedding e)
    (k : u.comap h = v.comap h) (w : W) : u (e w) = v (e w) := by
  have := DFunLike.congr_fun k w
  rw [HomologicalOrientation.comap_apply, HomologicalOrientation.comap_apply] at this
  exact (h.localOrientationEquiv w n).symm.injective this

/-- A self-embedding that is homotopic to the identity, rel a point that nothing
else meets, preserves the orientation at the point. -/
theorem calm (u : HomologicalOrientation X E n) {r : C(X, X)} (h : IsOpenEmbedding r) {x : X}
    (H : r.Homotopy (ContinuousMap.id X)) (hx : r x = x) (hH : ∀ t y, H (t, y) = x → y = x) :
    u.comap h x = u x := by
  apply (h.localOrientationEquiv x n).injective
  rw [HomologicalOrientation.localOrientationEquiv_comap_apply]
  apply Subtype.ext
  rw [IsOpenEmbedding.coe_localOrientationEquiv, localHomologyIsoOfIsOpenEmbedding_hom]
  have gen (y : X) (hy : r x = y) (hf : r ⁻¹' {y} ⊆ {x})
      (k : (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) r hf n).hom (u x).val = (u y).val)
      (hg : (⟨r, h.continuous⟩ : C(X, X)) ⁻¹' {r x} ⊆ {x}) :
      (u (r x)).val = (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        ⟨r, h.continuous⟩ hg n).hom (u x).val := by
    subst hy
    exact k.symm
  have hf : r ⁻¹' {x} ⊆ {x} := fun y hy ↦ hH 0 y (by simpa using hy)
  refine gen x hx hf ?_ _
  rw [localHomologyMap_eq_of_homotopy _ H (S := {x}) (T := {x})
    (fun t y hy ht ↦ hy (hH t y ht)) hf (fun _ hy ↦ hy)]
  exact ConcreteCategory.congr_hom (localHomologyMap_eq_id _ rfl _ n) (u x).val

end Local

section Plane

variable {X V E : Type} [TopologicalSpace X] [T2Space X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E (X × ℂ)] {n : ℕ}

/-- The plane factor split in its real and imaginary lines. -/
def halves (X : Type) [TopologicalSpace X] : X × ℂ ≃ₜ (X × ℝ) × ℝ :=
  ((Homeomorph.refl X).prodCongr Complex.equivRealProdCLM.toHomeomorph).trans
    (Homeomorph.prodAssoc X ℝ ℝ).symm

/-- The plane factor split in its imaginary and real lines. -/
def halves' (X : Type) [TopologicalSpace X] : X × ℂ ≃ₜ (X × ℝ) × ℝ :=
  (((Homeomorph.refl X).prodCongr Complex.equivRealProdCLM.toHomeomorph).trans
    ((Homeomorph.refl X).prodCongr (Homeomorph.prodComm ℝ ℝ))).trans
      (Homeomorph.prodAssoc X ℝ ℝ).symm

/-- Conjugation in the plane factor. -/
def bar (X : Type) [TopologicalSpace X] : X × ℂ ≃ₜ X × ℂ :=
  (Homeomorph.refl X).prodCongr Complex.conjCLE.toHomeomorph

omit [T2Space X] in
theorem bar_apply (x : X) (v : ℂ) : bar X (x, v) = (x, conj v) := rfl

theorem bar_rev [ChartedSpace V X] (hV : finrank ℝ V + 2 = n)
    (u : HomologicalOrientation (X × ℂ) E n) : u.comap (bar X).isOpenEmbedding = -u := by
  let _ : ChartedSpace (V × ℝ) (X × ℝ) := prodChartedSpace V X ℝ ℝ
  refine turn_rev (F := V × ℝ) (halves X) ?_ u (fun ⟨x, v⟩ ↦ ?_) _
  · rw [finrank_prod, finrank_self, ← hV]
  · refine Prod.ext (Prod.ext rfl ?_) ?_
    · exact Complex.conj_re v
    · exact Complex.conj_im v

/-- Reflection of the real line of the plane factor about `ε / 2`. -/
def mir (X : Type) [TopologicalSpace X] (ε : ℝ) : X × ℂ ≃ₜ X × ℂ :=
  (Homeomorph.refl X).prodCongr ((Complex.conjCLE.toHomeomorph.trans (Homeomorph.neg ℂ)).trans
    (Homeomorph.addLeft (ε : ℂ)))

omit [T2Space X] in
theorem mir_apply (ε : ℝ) (x : X) (v : ℂ) : mir X ε (x, v) = (x, ε + -conj v) := rfl

theorem mir_rev [ChartedSpace V X] (hV : finrank ℝ V + 2 = n) (ε : ℝ)
    (u : HomologicalOrientation (X × ℂ) E n) : u.comap (mir X ε).isOpenEmbedding = -u := by
  let _ : ChartedSpace (V × ℝ) (X × ℝ) := prodChartedSpace V X ℝ ℝ
  refine turn_rev (F := V × ℝ) ((halves' X).trans
    ((Homeomorph.refl _).prodCongr (Homeomorph.addRight (-(ε / 2))))) ?_ u (fun ⟨x, v⟩ ↦ ?_) _
  · rw [finrank_prod, finrank_self, ← hV]
  · refine Prod.ext (Prod.ext rfl ?_) ?_
    · change ((ε : ℂ) + -conj v).im = v.im
      simp
    · change ((ε : ℂ) + -conj v).re + -(ε / 2) = -(v.re + -(ε / 2))
      simp
      ring

/-- Translation of the plane factor by a real number. -/
def slide (X : Type) [TopologicalSpace X] (ε : ℝ) : X × ℂ ≃ₜ X × ℂ :=
  (Homeomorph.refl X).prodCongr (Homeomorph.addLeft (ε : ℂ))

omit [T2Space X] in
theorem slide_apply (ε : ℝ) (x : X) (v : ℂ) : slide X ε (x, v) = (x, ε + v) := rfl

theorem slide_same [ChartedSpace V X] (hV : finrank ℝ V + 2 = n) (ε : ℝ)
    (u : HomologicalOrientation (X × ℂ) E n) : u.comap (slide X ε).isOpenEmbedding = u := by
  have a := mir_rev (V := V) hV ε u
  have b := mir_rev (V := V) hV 0 (-u)
  rw [neg_neg] at b
  rw [← a] at b
  refine Eq.trans ?_ b
  refine (u.comap_comap_of_comp_eq _ _ _ (funext fun ⟨x, v⟩ ↦ ?_)).symm
  rw [Function.comp_apply, mir_apply, mir_apply, slide_apply]
  simp

/-- Rotation of the plane factor. -/
def spin (z : C(X, Circle)) : X × ℂ ≃ₜ X × ℂ where
  toFun p := (p.1, z p.1 * p.2)
  invFun p := (p.1, ((z p.1)⁻¹ : Circle) * p.2)
  left_inv p := Prod.ext rfl (by simp)
  right_inv p := Prod.ext rfl (by simp)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

omit [T2Space X] [ChartedSpace E (X × ℂ)] in
theorem spin_apply (z : C(X, Circle)) (x : X) (v : ℂ) : spin z (x, v) = (x, z x * v) := rfl

theorem spin_exp (α : C(X, ℝ)) (u : HomologicalOrientation (X × ℂ) E n) :
    u.comap (spin (Circle.exp.comp α)).isOpenEmbedding = u := by
  ext ⟨x, v⟩ : 1
  let r : C(X × ℂ, X × ℂ) := ⟨spin (Circle.exp.comp α), (spin _).continuous⟩
  let H : r.Homotopy (ContinuousMap.id _) :=
    { toFun p := (p.2.1, Circle.exp ((1 - (p.1 : ℝ)) * α p.2.1) * p.2.2)
      continuous_toFun := by fun_prop
      map_zero_left p := by
        refine Prod.ext rfl ?_
        change (Circle.exp ((1 - 0) * α p.1) : ℂ) * p.2 = Circle.exp (α p.1) * p.2
        rw [sub_zero, one_mul]
      map_one_left p := by
        refine Prod.ext rfl ?_
        change (Circle.exp ((1 - 1) * α p.1) : ℂ) * p.2 = p.2
        simp }
  have mid : u.comap (spin (Circle.exp.comp α)).isOpenEmbedding (x, 0) = u (x, 0) := by
    refine calm u (r := r) (spin _).isOpenEmbedding H ?_ ?_
    · exact Prod.ext rfl (mul_zero _)
    · intro t y hy
      refine Prod.ext (Prod.ext_iff.1 hy).1 ?_
      have : (Circle.exp ((1 - (t : ℝ)) * α y.1) : ℂ) * y.2 = 0 := (Prod.ext_iff.1 hy).2
      simpa using this
  let γ : Path (x, (0 : ℂ)) (x, v) :=
    { toFun r := (x, (r : ℝ) * v)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  exact spread _ _ γ mid

omit [T2Space X] [ChartedSpace E (X × ℂ)] in
/-- A map to the circle has a logarithm near every point. -/
theorem local_log (z : C(X, Circle)) (x : X) :
    ∃ (U : Opens X) (_ : x ∈ U) (α : C(U, ℝ)), ∀ y : U, Circle.exp (α y) = z y := by
  let f (y : X) : ℂ := ((z y / z x : Circle) : ℂ)
  have hf : Continuous f := coe_ind.continuous.comp (z.continuous.div_const _)
  refine ⟨⟨f ⁻¹' Complex.slitPlane, Complex.isOpen_slitPlane.preimage hf⟩, ?_,
    ⟨fun y ↦ Complex.arg (f y) + Complex.arg (z x : ℂ), ?_⟩, fun y ↦ ?_⟩
  · change f x ∈ Complex.slitPlane
    simp [f]
  · refine Continuous.add ?_ continuous_const
    exact continuous_iff_continuousAt.2 fun y ↦ ContinuousAt.comp (f := fun y ↦ f (Subtype.val y))
      (Complex.continuousAt_arg y.2) (hf.comp continuous_subtypeVal).continuousAt
  · change Circle.exp (Complex.arg (f y) + Complex.arg (z x : ℂ)) = z y
    rw [Circle.exp_add, Circle.exp_arg, Circle.exp_arg, div_mul_cancel]

theorem spin_same (z : C(X, Circle)) (u : HomologicalOrientation (X × ℂ) E n) :
    u.comap (spin z).isOpenEmbedding = u := by
  ext ⟨x, v⟩ : 1
  obtain ⟨U, hx, α, hα⟩ := local_log z x
  let j : U × ℂ → X × ℂ := Prod.map Subtype.val id
  have hj : IsOpenEmbedding j := U.isOpenEmbedding'.prodMap IsOpenEmbedding.id
  let _ : ChartedSpace E (U × ℂ) := charts hj.isLocalHomeomorph
  refine at_piece hj ?_ (⟨x, hx⟩, v)
  have hc := hj.comp (spin (Circle.exp.comp α)).isOpenEmbedding
  rw [u.comap_comap_of_comp_eq (spin z).isOpenEmbedding hj hc (funext fun ⟨y, w⟩ ↦ ?_),
    ← u.comap_comap hj (spin (Circle.exp.comp α)).isOpenEmbedding, spin_exp]
  change (((y : X), (z y : ℂ) * w) : X × ℂ) = (↑y, Circle.exp (α y) * w)
  rw [hα]

/-- The part of the product off the zero section. -/
def off (X : Type) [TopologicalSpace X] : Opens (X × ℂ) :=
  ⟨{p | p.2 ≠ 0}, isOpen_ne.preimage continuous_snd⟩

/-- Polar coordinates centred at radius `Real.exp s`. -/
def polar (X : Type) [TopologicalSpace X] (s : ℝ) : off X ≃ₜ (X × Circle) × ℝ where
  toFun p := ((p.1.1, way p.1.2), Real.log ‖p.1.2‖ - s)
  invFun q := ⟨(q.1.1, (Real.exp (q.2 + s) : ℂ) * q.1.2), by
    change _ ≠ (0 : ℂ)
    simp⟩
  left_inv p := by
    have hp : p.1.2 ≠ 0 := p.2
    refine Subtype.ext (Prod.ext rfl ?_)
    change ((Real.exp (Real.log ‖p.1.2‖ - s + s) : ℝ) : ℂ) * way p.1.2 = p.1.2
    rw [sub_add_cancel, Real.exp_log (norm_pos_iff.2 hp), way_mul]
  right_inv q := by
    refine Prod.ext (Prod.ext rfl (way_eq (Real.exp_pos _) rfl)) ?_
    change Real.log ‖(Real.exp (q.2 + s) : ℂ) * q.1.2‖ - s = q.2
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg
      (Real.exp_pos _).le, Real.log_exp, add_sub_cancel_right]
  continuous_toFun := by
    refine Continuous.prodMk (Continuous.prodMk (by fun_prop) ?_) ?_
    · exact way_cont.comp_continuous (by fun_prop) fun p ↦ p.2
    · exact (Continuous.log (by fun_prop) fun p ↦ norm_ne_zero_iff.2 p.2).sub continuous_const
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop

/-- Inversion in the circle of radius `Real.exp s`. -/
def inv (X : Type) [TopologicalSpace X] (s : ℝ) : off X ≃ₜ off X :=
  ((polar X s).trans (flop _)).trans (polar X s).symm

omit [T2Space X] in
theorem inv_apply (s : ℝ) (p : off X) :
    (inv X s p : X × ℂ) = (p.1.1, (Real.exp (2 * s) : ℂ) * (conj p.1.2)⁻¹) := by
  have hp : p.1.2 ≠ 0 := p.2
  refine Prod.ext rfl ?_
  change ((Real.exp (-(Real.log ‖p.1.2‖ - s) + s) : ℝ) : ℂ) * way p.1.2 = _
  have e : Real.exp (-(Real.log ‖p.1.2‖ - s) + s) = Real.exp (2 * s) * ‖p.1.2‖⁻¹ := by
    rw [show -(Real.log ‖p.1.2‖ - s) + s = 2 * s - Real.log ‖p.1.2‖ by ring, Real.exp_sub,
      Real.exp_log (norm_pos_iff.2 hp), div_eq_mul_inv]
  rw [e, way_coe hp]
  push_cast
  rw [mul_assoc]
  congr 1
  have k : (‖p.1.2‖ : ℂ) ≠ 0 := by simpa using hp
  have l : conj p.1.2 ≠ 0 := by simpa using hp
  field_simp
  rw [Complex.mul_conj']

theorem inv_rev [ChartedSpace V X] (hV : finrank ℝ V + 2 = n) (s : ℝ)
    (u : HomologicalOrientation (off X) E n) : u.comap (inv X s).isOpenEmbedding = -u := by
  let _ : ChartedSpace (V × EuclideanSpace ℝ (Fin 1)) (X × Circle) := prodChartedSpace V X _ Circle
  refine turn_rev (F := V × EuclideanSpace ℝ (Fin 1)) (polar X s) ?_ u (fun p ↦ ?_) _
  · rw [finrank_prod, finrank_euclideanSpace_fin, ← hV]
  · exact (polar X s).apply_symm_apply _

/-- The map `v ↦ ε + c * u / v` of the plane factor, off the zero section. -/
def hop (X : Type) [TopologicalSpace X] (c : ℝ) (u : X → Circle) (ε : ℝ) (p : off X) : X × ℂ :=
  (p.1.1, ε + c * u p.1.1 * (p.1.2)⁻¹)

omit [T2Space X] [ChartedSpace E (X × ℂ)] in
theorem hop_eq {c : ℝ} (hc : 0 < c) (z : C(X, Circle)) (ε : ℝ) :
    hop X c z ε = slide X ε ∘ spin z ∘ bar X ∘ Subtype.val ∘ inv X (Real.log c / 2) := by
  funext p
  have e := inv_apply (Real.log c / 2) p
  simp only [Function.comp_apply]
  rw [e, bar_apply, spin_apply, slide_apply, hop]
  refine Prod.ext rfl ?_
  rw [show 2 * (Real.log c / 2) = Real.log c by ring, Real.exp_log hc]
  simp only [map_mul, map_inv₀, Complex.conj_conj, Complex.conj_ofReal]
  ring

omit [T2Space X] [ChartedSpace E (X × ℂ)] in
theorem hop_open {c : ℝ} (hc : 0 < c) (z : C(X, Circle)) (ε : ℝ) :
    IsOpenEmbedding (hop X c z ε) := by
  rw [hop_eq hc]
  exact (slide X ε).isOpenEmbedding.comp ((spin z).isOpenEmbedding.comp
    ((bar X).isOpenEmbedding.comp ((off X).isOpenEmbedding'.comp (inv X _).isOpenEmbedding)))

/-- The inverted copy of the product lies in it with the same orientation. -/
theorem hop_same [ChartedSpace V X] (hV : finrank ℝ V + 2 = n) {c : ℝ} (hc : 0 < c)
    (z : C(X, Circle)) (ε : ℝ) (u : HomologicalOrientation (X × ℂ) E n) :
    u.comap (hop_open hc z ε) = u.comap (off X).isOpenEmbedding' := by
  have h₁ := (inv X (Real.log c / 2)).isOpenEmbedding
  have h₂ := (off X).isOpenEmbedding'.comp h₁
  have h₃ := (bar X).isOpenEmbedding.comp h₂
  have h₄ := (spin z).isOpenEmbedding.comp h₃
  have h₅ := (slide X ε).isOpenEmbedding.comp h₄
  calc u.comap (hop_open hc z ε)
      = u.comap h₅ := u.comap_congr _ _ (hop_eq hc z ε)
    _ = (u.comap (slide X ε).isOpenEmbedding).comap h₄ := (u.comap_comap _ h₄).symm
    _ = u.comap h₄ := by rw [slide_same (V := V) hV]
    _ = (u.comap (spin z).isOpenEmbedding).comap h₃ := (u.comap_comap _ h₃).symm
    _ = u.comap h₃ := by rw [spin_same]
    _ = (u.comap (bar X).isOpenEmbedding).comap h₂ := (u.comap_comap _ h₂).symm
    _ = (-u).comap h₂ := by rw [bar_rev (V := V) hV]
    _ = ((-u).comap (off X).isOpenEmbedding').comap h₁ := ((-u).comap_comap _ h₁).symm
    _ = u.comap (off X).isOpenEmbedding' := by
      rw [inv_rev (V := V) hV, HomologicalOrientation.comap_neg, neg_neg]

end Plane

end Chiral.Carrier
