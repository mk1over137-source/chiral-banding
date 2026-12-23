-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.CylinderHaus

@[expose] public section

/-! Sliding along segments retracts each of the two open halves onto its end.
Using the compact-open adjunction allows a test for joint continuity on the quotient. -/
noncomputable section
namespace DoubleCyl
open Topology Set
open scoped unitInterval
variable {L W A : Type} [TopologicalSpace L] [TopologicalSpace W] [TopologicalSpace A]
    (f : C(L,W)) (g : C(L,A))

variable (θ : C(I × I,I))

def pathMap : C(L × I,C(I,D f g)) :=
  ContinuousMap.curry (⟨fun z => mid f g (z.1.1,θ (z.2,z.1.2)),
    (mid_cont f g).comp ((continuous_fst.comp continuous_fst).prodMk
      (θ.continuous.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))⟩ :
        C((L × I) × I,D f g))

def slide : D f g → C(I,D f g) := eval f g
  ⟨fun w => ContinuousMap.const I (left f g w),ContinuousMap.continuous_const'.comp (left_cont f g)⟩
  ⟨fun a => ContinuousMap.const I (right f g a),ContinuousMap.continuous_const'.comp (right_cont f g)⟩
  (pathMap f g θ)

@[simp] theorem slide_left (w : W) (s : I) : slide f g θ (left f g w) s = left f g w := rfl
@[simp] theorem slide_right (a : A) (s : I) : slide f g θ (right f g a) s = right f g a := rfl
theorem slide_center (l : L) (t : J) (s : I) :
    slide f g θ (center f g l t) s = mid f g (l,θ (s,t.val)) := rfl

theorem slide_cont {S : Set (D f g)} (hs : IsOpen S)
    (h₀ : ∀ l, left f g (f l) ∈ S → ∀ s, θ (s,0) = 0)
    (h₁ : ∀ l, right f g (g l) ∈ S → ∀ s, θ (s,1) = 1) :
    Continuous (fun x : ↥S => slide f g θ x.val) := by
  apply continuous_part f g hs
  · exact ContinuousMap.continuous_const'.comp ((left_cont f g).comp continuous_subtypeVal)
  · exact ContinuousMap.continuous_const'.comp ((right_cont f g).comp continuous_subtypeVal)
  · refine ((pathMap f g θ).continuous.comp continuous_subtypeVal).congr ?_
    rintro ⟨⟨l,t⟩,h⟩
    change mid f g (l,t) ∈ S at h
    apply ContinuousMap.ext
    intro s
    change mid f g (l,θ (s,t)) = slide f g θ (mid f g (l,t)) s
    by_cases ht : t = 0
    · subst t
      rw [mid_zero] at h
      rw [h₀ l h s, mid_zero, slide_left]
    by_cases ht' : t = 1
    · subst t
      rw [mid_one] at h
      rw [h₁ l h s, mid_one, slide_right]
    simp only [mid, dite_eq_right ht, dite_eq_right ht']
    rfl

theorem slide_id (hθ : ∀ t, θ (1,t) = t) (x : D f g) : slide f g θ x 1 = x := by
  apply cases f g x
  · intro w; rfl
  · intro a; rfl
  · intro l t; rw [slide_center,hθ,mid_center]

def deform {S : Set (D f g)} (r : C(↥S,↥S))
    (hc : Continuous (fun x : ↥S => slide f g θ x.val))
    (hm : ∀ (x : ↥S) (s : I), slide f g θ x.val s ∈ S)
    (hθ : ∀ t, θ (1,t) = t)
    (hr : ∀ x : ↥S, slide f g θ x.val 0 = (r x).val) :
    r.Homotopy (ContinuousMap.id ↥S) where
  toFun z := ⟨slide f g θ z.2.val z.1, hm z.2 z.1⟩
  continuous_toFun := ((hc.comp continuous_snd).eval continuous_fst).subtype_mk _
  map_zero_left x := Subtype.ext (hr x)
  map_one_left x := Subtype.ext (slide_id f g θ hθ x.val)

def towardU : C(I × I,I) := ⟨fun p => p.1 * p.2, continuous_fst.mul continuous_snd⟩
def towardV : C(I × I,I) := ⟨fun p => σ (p.1 * σ p.2), unitInterval.continuous_symm.comp
  (continuous_fst.mul (unitInterval.continuous_symm.comp continuous_snd))⟩

@[simp] theorem towardU_apply (s t : I) : towardU (s,t) = s * t := rfl
@[simp] theorem towardV_apply (s t : I) : towardV (s,t) = σ (s * σ t) := rfl

def homotopyU : ((sectionU f g).comp (rU f g)).Homotopy (ContinuousMap.id _) := by
  refine deform f g towardU _ (slide_cont f g _ (openU f g)
    (fun _ _ s => by simp) (fun l h => False.elim (right_not_mem f g (g l) h))) ?_
    (fun t => by simp) ?_
  · rintro ⟨x,h⟩ s
    revert h
    change x ∈ U f g → slide f g towardU x s ∈ U f g
    apply cases f g x
    · exact fun w _ => left_mem f g w
    · exact fun a h => False.elim (right_not_mem f g a h)
    · intro l t _
      rw [slide_center,mid_mem_U]
      exact (lt_of_le_of_lt unitInterval.mul_le_right t.prop.2).ne
  · rintro ⟨x,h⟩
    change W ⊕ A ⊕ (L × J) at x
    rcases x with w|a|⟨l,t⟩
    · rfl
    · exact False.elim (right_not_mem f g a h)
    · change slide f g towardU (center f g l t) 0 = left f g (f l)
      simp [slide_center]

def eU : ContinuousMap.HomotopyEquiv ↥(U f g) W where
  toFun := rU f g
  invFun := sectionU f g
  left_inv := ⟨homotopyU f g⟩
  right_inv := ContinuousMap.Homotopic.refl _

def homotopyV : ((sectionV f g).comp (rV f g)).Homotopy (ContinuousMap.id _) := by
  refine deform f g towardV _ (slide_cont f g _ (openV f g)
    (fun l h => False.elim (left_not_mem f g (f l) h)) (fun _ _ s => by simp)) ?_
    (fun t => by simp) ?_
  · rintro ⟨x,h⟩ s
    revert h
    change x ∈ V f g → slide f g towardV x s ∈ V f g
    apply cases f g x
    · exact fun w h => False.elim (left_not_mem f g w h)
    · exact fun a _ => right_mem f g a
    · intro l t _
      rw [slide_center,mid_mem_V]
      change σ (s * σ t.val) ≠ 0
      rw [Ne,unitInterval.symm_eq_zero]
      exact (lt_of_le_of_lt unitInterval.mul_le_right
        (show σ t.val < 1 by
          simpa only [unitInterval.symm_zero] using unitInterval.strictAnti_symm t.prop.1)).ne
  · rintro ⟨x,h⟩
    change W ⊕ A ⊕ (L × J) at x
    rcases x with w|a|⟨l,t⟩
    · exact False.elim (left_not_mem f g w h)
    · rfl
    · change slide f g towardV (center f g l t) 0 = right f g (g l)
      simp [slide_center]

def eV : ContinuousMap.HomotopyEquiv ↥(V f g) A where
  toFun := rV f g
  invFun := sectionV f g
  left_inv := ⟨homotopyV f g⟩
  right_inv := ContinuousMap.Homotopic.refl _

end DoubleCyl
