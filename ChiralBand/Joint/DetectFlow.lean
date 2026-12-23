-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.DetectAngle

@[expose] public section

/-!
# Angular flow in the ambient space

Transport the explicit weighted rotations through the homeomorphism
of the initial knot. Slitting the angle at q gives a homotopy taking
the remaining knot points to p and preserving the knot complement.
-/
noncomputable section
namespace Chiral.SmoothData
open SphereBand LensTower LensBranch TorusChart Set Topology Orbit
open scoped unitInterval

def regionOf (e : Space ≃ₜ S3) (q : Space) : Set Space := e ⁻¹' domain (e q)

def pointFlow (e : Space ≃ₜ S3) (p q : Space) (w : I × ↥(regionOf e q)) :=
  e.symm (move (e p) (e q) w.1 (e w.2.val))

theorem ang_cont (e : Space ≃ₜ S3) (q : Space) :
    Continuous (fun x : ↥(regionOf e q) => angle (e q) (e x.val)) :=
  (angle_cont (e q)).comp_continuous (e.continuous.comp continuous_subtypeVal)
    (fun x => x.property)

theorem delta_cont (e : Space ≃ₜ S3) (p q : Space) :
    Continuous (fun w : I × ↥(regionOf e q) => delta (e p) (e q) w.1 (e w.2.val)) := by
  unfold delta
  have ht : Continuous (fun w : I × ↥(regionOf e q) => w.1.val) := by fun_prop
  have ha : Continuous (fun w : I × ↥(regionOf e q) => angle (e q) (e w.2.val)) :=
    (ang_cont e q).comp continuous_snd
  exact ht.mul (continuous_const.sub ha)

def runFlow (e : Space ≃ₜ S3) (p q : Space) : C(I × ↥(regionOf e q),Space) := by
  refine ⟨pointFlow e p q,?_⟩
  have hu : Continuous (fun w : I × ↥(regionOf e q) => e w.2.val) := by fun_prop
  have hd := (delta_cont e p q).prodMk hu
  have ht := turn_cont.comp hd
  have hh := e.symm.continuous.comp ht
  exact hh

theorem action (e : Space ≃ₜ S3) (p q : Space) (t : I) (x : ↥(regionOf e q)) :
    e (runFlow e p q (t,x)) = move (e p) (e q) t (e x.val) := by
  change e (e.symm (move (e p) (e q) t (e x.val))) = _
  rw [e.apply_symm_apply]

theorem viaHomeo (K : Set Space) (e : Space ≃ₜ S3)
    (he : ∀ x, e x ∈ range standard ↔ x ∈ K) (p q : Space) (hp : p ∈ K)
    (hq : q ∈ K) (hne : p ≠ q) :
    ∃ (A : Set Space), IsOpen A ∧ (∀ x ∈ K, x ≠ q → x ∈ A) ∧
      ∃ H : C(I × ↥A, Space), (∀ x, H (0,x) = x.val) ∧
        (∀ t x, H (t,x) ∈ K ↔ x.val ∈ K) ∧
        (∀ x : ↥A, x.val ∈ K → x.val ≠ p → x.val ≠ q →
          (∀ t : I, t < 1 → H (t,x) ≠ p ∧ H (t,x) ≠ q) ∧ H (1,x) = p) := by
  have hp' := (he p).mpr hp
  have hq' := (he q).mpr hq
  have hn : e p ≠ e q := e.injective.ne hne
  let A := regionOf e q
  refine ⟨A,(domain_open (e q)).preimage e.continuous,?_,?_⟩
  · intro x hx hx'
    exact in_domain hq' ((he x).mpr hx) (e.injective.ne hx')
  refine ⟨runFlow e p q,?_,?_,?_⟩
  · intro x
    apply e.injective
    rw [action,move]
    simp [delta,turn_zero]
  · intro t x
    rw [← he,← he x.val,action,move,turn_range]
  · intro x hx hx' _
    have hxK := (he x.val).mpr hx
    have hA : e x.val ∈ domain (e q) := x.property
    constructor
    · intro t ht
      obtain ⟨hp'',hq''⟩ := avoid hp' hq' hn hxK hA (e.injective.ne hx') ht
      rw [← action e p q t x] at hp'' hq''
      exact ⟨fun h => hp'' (congrArg e h),fun h => hq'' (congrArg e h)⟩
    · apply e.injective
      rw [action,reach hp' hq' hn hxK hA]

theorem flow (R : SmoothData) (p q : Space) (hp : p ∈ includeSet R.K)
    (hq : q ∈ includeSet R.K) (hne : p ≠ q) :
    ∃ (A : Set Space), IsOpen A ∧ (∀ x ∈ includeSet R.K, x ≠ q → x ∈ A) ∧
      ∃ H : C(I × ↥A, Space), (∀ x, H (0,x) = x.val) ∧
        (∀ t x, H (t,x) ∈ includeSet R.K ↔ x.val ∈ includeSet R.K) ∧
        (∀ x : ↥A, x.val ∈ includeSet R.K → x.val ≠ p → x.val ≠ q →
          (∀ t : I, t < 1 → H (t,x) ≠ p ∧ H (t,x) ≠ q) ∧ H (1,x) = p) := by
  let e := R.f.symm.trans (TorusChart.chart exactAdjust)
  have he (x : Space) : e x ∈ range standard ↔ x ∈ includeSet R.K := by
    rw [← chart_image,← R.initial]
    change (TorusChart.chart exactAdjust) (R.f.symm x) ∈ _ ↔ _
    rw [(TorusChart.chart exactAdjust).injective.mem_set_image]
    constructor
    · exact fun h => ⟨R.f.symm x,h,R.f.apply_symm_apply x⟩
    · rintro ⟨u,hu,rfl⟩
      rwa [R.f.symm_apply_apply]
  exact viaHomeo _ e he p q hp hq hne

end Chiral.SmoothData
